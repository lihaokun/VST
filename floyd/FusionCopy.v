(* Whole-object assignment (By_copy): Veric rules and the Floyd step. See doc/fusion.md. *)
Require Import VST.veric.SeparationLogic VST.veric.juicy_extspec.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas VST.veric.res_predicates VST.veric.extend_tc.
Require Import VST.veric.semax VST.veric.semax_lemmas VST.veric.semax_conseq VST.veric.semax_straight.
Require Import VST.veric.expr_lemmas VST.veric.Clight_assert_lemmas VST.floyd.FusionMemvals.
Import expr2 Clight_seplog LiftNotation compcert.lib.Maps compcert_rmaps.

Local Open Scope Z.
Local Open Scope logic.
Local Open Scope logic_derives.

Section Defs.
Context {CS:compspecs}.
Variables (Delta:tycontext) (t:type) (lhs rhs:expr).
Variables (sb db:block) (si di:ptrofs) (sr dw:share) (src:environ -> mpred).
Let n := @Ctypes.sizeof cenv_cs t.

Definition copy_conditions : environ -> mpred :=
  SeparationLogic.tc_lvalue Delta lhs && SeparationLogic.tc_lvalue Delta rhs &&
  SeparationLogic.local (`(eq (Vptr db di)) (eval_lvalue lhs)) &&
  SeparationLogic.local (`(eq (Vptr sb si)) (eval_lvalue rhs)).

(* Both objects own the copied bytes, including any padding. *)
Definition copy_result : environ -> mpred := EX xs:list memval,
  !! (Zlength xs = n) &&
  ((`(SeparationLogic.memory_block dw n (Vptr db di)) && `(memvals_at dw xs (Vptr db di))) *
   (src && `(memvals_at sr xs (Vptr sb si)))).
End Defs.

(* The Floyd step: a disjoint copy, or a copy onto the same address. *)
Inductive copy_step (CS:compspecs) (Delta:tycontext) (lhs rhs:expr) :
    (environ -> mpred) -> (environ -> mpred) -> Prop :=
| copy_separate : forall t sb db si di sr dw (src:environ -> mpred),
    let n := @Ctypes.sizeof (@cenv_cs CS) t in
    let a := alignof_blockcopy (@cenv_cs CS) t in
    typeof lhs = t -> typeof rhs = t -> access_mode t = By_copy ->
    complete_type (@cenv_cs CS) t = true ->
    (a | Ptrofs.unsigned si) -> (a | Ptrofs.unsigned di) ->
    sb <> db \/ Ptrofs.unsigned si + n <= Ptrofs.unsigned di \/ Ptrofs.unsigned di + n <= Ptrofs.unsigned si ->
    readable_share sr -> writable_share dw ->
    (forall rho, src rho |-- SeparationLogic.memory_block sr n (Vptr sb si)) ->
    copy_step CS Delta lhs rhs
      (@copy_conditions CS Delta lhs rhs sb db si di &&
        (`(SeparationLogic.memory_block dw n (Vptr db di)) * src))
      (@copy_result CS t sb db si di sr dw src)
| copy_same : forall t b i sh (P:environ -> mpred),
    typeof lhs = t -> typeof rhs = t -> access_mode t = By_copy ->
    complete_type (@cenv_cs CS) t = true ->
    (alignof_blockcopy (@cenv_cs CS) t | Ptrofs.unsigned i) -> writable_share sh ->
    (forall rho, P rho |-- SeparationLogic.memory_block sh (@Ctypes.sizeof (@cenv_cs CS) t) (Vptr b i)) ->
    copy_step CS Delta lhs rhs
      (@copy_conditions CS Delta lhs rhs b b i i && P) P.

Definition copy_valid CS Delta lhs rhs X Y :=
  exists CS0 D0, cspecs_sub CS0 CS /\ tycontext_sub D0 Delta /\ copy_step CS0 D0 lhs rhs X Y.

Definition copy_pre (CS:compspecs) Delta lhs rhs (P:environ -> mpred) : environ -> mpred :=
  EX X:environ -> mpred, EX Y:environ -> mpred,
    !! copy_valid CS Delta lhs rhs X Y && (X * (Y -* P)).

Lemma copy_sub CS CS' D D' l r P (H:cspecs_sub CS CS') (T:tycontext_sub D D') :
  copy_pre CS D l r P |-- copy_pre CS' D' l r P.
Proof.
  unfold copy_pre. do 2 (apply log_normalize.exp_derives; intro).
  apply log_normalize.andp_derives; [|apply seplog.derives_refl]. apply log_normalize.prop_derives.
  intros [C [E [U [V W]]]]. exists C,E.
  exact (conj (cspecs_sub_trans U H) (conj (tycontext_sub_trans E D D' V T) W)).
Qed.

Local Close Scope logic.
Local Open Scope pred.
Local Open Scope pred_derives.
Local Transparent Mem.loadbytes mpred.

Local Lemma block_range sh n b i (H: readable_share sh) (N: 0 <= n) :
  memory_block sh n (Vptr b i) =
  (!! (Ptrofs.unsigned i + n < Ptrofs.modulus) && VALspec_range n sh (b,Ptrofs.unsigned i)).
Proof.
  unfold memory_block. apply pred_ext; intros w [A B]; split; try exact A;
    change (Ptrofs.unsigned i + n < Ptrofs.modulus) in A.
  - rewrite memory_block'_eq in B by (pose proof (Ptrofs.unsigned_range i); rewrite ?Z2Nat.id; lia).
    unfold memory_block'_alt in B. rewrite if_true in B by auto. rewrite Z2Nat.id in B by auto. auto.
  - rewrite memory_block'_eq by (pose proof (Ptrofs.unsigned_range i); rewrite ?Z2Nat.id; lia).
    unfold memory_block'_alt. rewrite if_true by auto. rewrite Z2Nat.id by auto. auto.
Qed.

Local Lemma range_read jm w sh n b ofs
 (J: join_sub w (m_phi jm)) (B: VALspec_range n sh (b,ofs) w) :
  Mem.range_perm (m_dry jm) b ofs (ofs+n) Cur Readable.
Proof.
  intros i Hi. specialize (B (b,i)). hnf in B. rewrite if_true in B by (split; auto).
  destruct B as [v Hv]. destruct (yesat_join_sub _ _ _ _ _ _ J Hv) as [sh' [r E]].
  hnf in E. rewrite preds_fmap_NoneP in E.
  pose proof (juicy_mem_access jm (b,i)) as A. rewrite E in A.
  change (Mem.perm_order' (access_at (m_dry jm) (b,i) Cur) Readable).
  rewrite A. simpl. unfold perm_of_sh. if_tac; [if_tac; constructor|].
  rewrite if_true by auto. constructor.
Qed.

Local Lemma range_write jm w sh n b ofs (W:writable_share sh)
 (J:join_sub w (m_phi jm)) (B:VALspec_range n sh (b,ofs) w) :
 forall i, ofs <= i < ofs+n -> writable (b,i) (m_phi jm).
Proof.
  intros i Hi. eapply writable_join_sub; [exact J|].
  pose proof (VALspec_range_bytes_writable _ _ _ _ W B (i-ofs) ltac:(lia)) as H.
  unfold adr_add in H; simpl fst in H; simpl snd in H.
  replace (ofs+(i-ofs)) with i in H by lia. exact H.
Qed.

Local Lemma range_exact jm w sh n b ofs xs (N:0<=n)
 (J:join_sub w (m_phi jm)) (B:VALspec_range n sh (b,ofs) w)
 (L:Mem.loadbytes (m_dry jm) b ofs n = Some xs) :
 address_memvals_at sh xs (b,ofs) w.
Proof.
  assert (Len:Zlength xs=n) by (rewrite Zlength_correct, (Mem.loadbytes_length _ _ _ _ _ L), Z2Nat.id; lia).
  intros [b' i]. specialize (B (b',i)). hnf in B |- *. rewrite Len. if_tac; auto.
  destruct H as [E Hi]. subst b'. destruct B as [v Hv].
  destruct (yesat_join_sub _ _ _ _ _ _ J Hv) as [s [r E]].
  hnf in E. destruct (juicy_mem_contents _ _ _ _ _ _ E) as [C _].
  unfold Mem.loadbytes in L. destruct (Mem.range_perm_dec _ _ _ _ _ _); [injection L as Ebytes; subst xs|discriminate].
  simpl snd. rewrite <- (nth_getN (m_dry jm) b ofs i n Hi ltac:(lia)).
  rewrite C. exact Hv.
Qed.

Local Lemma exact_range sh b ofs xs :
  address_memvals_at sh xs (b,ofs) |-- VALspec_range (Zlength xs) sh (b,ofs).
Proof. intros w H l. specialize (H l). hnf in H |- *. if_tac; auto. eexists; eauto. Qed.

Section Store.
Variables (jm:juicy_mem) (m:mem) (b:block) (o:Z) (xs:list memval).
Hypothesis S : Mem.storebytes (m_dry jm) b o xs = Some m.
Let dst := storebytes_juicy_mem jm m b o xs S.

Local Lemma same_elsewhere l (A: ~ adr_range (b,o) (Zlength xs) l) :
  m_phi dst @ l = m_phi jm @ l.
Proof.
  unfold dst. simpl m_phi. unfold inflate_store. rewrite resource_at_make_rmap.
  rewrite resource_at_approx.
  destruct (m_phi jm @ l) eqn:E; auto. destruct k; try reflexivity.
  destruct (juicy_mem_contents _ _ _ _ _ _ E) as [_ H]; subst p.
  rewrite (storebytes_phi_elsewhere_eq _ _ _ _ _ S _ _ _ l A E). reflexivity.
Qed.

Local Lemma copy_nodecay (W:forall z, o <= z < o+Zlength xs -> writable (b,z) (m_phi jm)) :
  resource_nodecay (Mem.nextblock (m_dry jm)) (m_phi jm) (m_phi dst).
Proof.
  assert (L: level (m_phi dst) = level (m_phi jm)) by
    (unfold dst; rewrite <- !level_juice_level_phi, level_storebytes_juicy_mem; reflexivity).
  split; [rewrite L; lia|]. intro l. split; [apply juicy_mem_alloc_cohere|].
  rewrite L, resource_at_approx.
  destruct (adr_range_dec (b,o) (Zlength xs) l) as [A|A].
  - right. destruct l as [b' z]. destruct A as [E H]. subst b'.
    destruct (writable_inv _ _ (W z H)) as [sh [r [k [p [E [w V]]]]]].
    destruct k; try contradiction. destruct (juicy_mem_contents _ _ _ _ _ _ E) as [_ H0]; subst p.
    exists sh,w. do 2 eexists. split.
    + rewrite E. apply YES_ext; auto.
    + unfold dst. simpl m_phi. unfold inflate_store. rewrite resource_at_make_rmap, E.
      apply YES_ext; auto.
  - left. symmetry; apply same_elsewhere; auto.
Qed.

Local Lemma copy_core : core (m_phi dst) = core (m_phi jm).
Proof.
  unfold dst. apply rmap_ext.
  - rewrite !level_core, <- !level_juice_level_phi, level_storebytes_juicy_mem; reflexivity.
  - intro l. simpl m_phi. rewrite <- core_resource_at. unfold inflate_store.
    rewrite resource_at_make_rmap, <- core_resource_at, resource_at_approx.
    destruct (m_phi jm @ l); auto. destruct k; simpl resource_fmap; repeat rewrite core_YES; auto.
  - simpl m_phi. rewrite !ghost_of_core. unfold inflate_store; rewrite ghost_of_make_rmap; auto.
Qed.

Local Lemma copy_frame sh d frame (W:writable_share sh)
 (J:join d frame (m_phi jm)) (B:VALspec_range (Zlength xs) sh (b,o) d) :
 join (inflate_store m d) frame (m_phi dst) /\
 VALspec_range (Zlength xs) sh (b,o) (inflate_store m d).
Proof.
  pose proof (join_level _ _ _ J) as [LD LF].
  assert (L: level (m_phi dst) = level (m_phi jm)) by
    (unfold dst; rewrite <- !level_juice_level_phi, level_storebytes_juicy_mem; reflexivity).
  split.
  - apply resource_at_join2.
    + unfold inflate_store. rewrite level_make_rmap, L; auto.
    + rewrite L; auto.
    + intro loc. pose proof (resource_at_join _ _ _ loc J) as E.
      specialize (B loc). hnf in B. unfold inflate_store. rewrite resource_at_make_rmap, resource_at_approx.
      destruct (adr_range_dec (b,o) (Zlength xs) loc) as [A|A].
      * destruct B as [v [p Hl]]. hnf in Hl. rewrite preds_fmap_NoneP in Hl. rewrite Hl in *.
        destruct (YES_join_full _ _ _ _ _ _ E (writable_writable0 W)) as [s [r H]].
        rewrite H in *. unfold dst; simpl m_phi. unfold inflate_store. rewrite resource_at_make_rmap.
        inv E; constructor; auto.
      * rewrite same_elsewhere by exact A. destruct (empty_NO _ B) as [H|[k [q H]]]; rewrite H in *; exact E.
    + unfold dst. simpl m_phi. unfold inflate_store. rewrite !ghost_of_make_rmap. apply ghost_of_join; auto.
  - intro loc. specialize (B loc). hnf in B |- *. destruct (adr_range_dec (b,o) (Zlength xs) loc).
    + destruct B as [v [p Hl]]. exists (contents_at m loc),p. hnf in Hl |- *.
      rewrite preds_fmap_NoneP in Hl. rewrite preds_fmap_NoneP.
      unfold inflate_store. rewrite resource_at_make_rmap, Hl. reflexivity.
    + change (identity ((inflate_store m d) @ loc)). unfold inflate_store.
      rewrite resource_at_make_rmap, resource_at_approx. change (identity (d @ loc)) in B.
      destruct (empty_NO _ B) as [H|[k [q H]]]; rewrite H; rewrite H in B; exact B.
Qed.

Local Lemma self_store_phi n (N:0<=n) (L:Mem.loadbytes (m_dry jm) b o n=Some xs) :
 m_phi dst = m_phi jm.
Proof.
  assert (Len:Zlength xs=n) by (rewrite Zlength_correct, (Mem.loadbytes_length _ _ _ _ _ L), Z2Nat.id; lia).
  pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ S) as R.
  rewrite <- Zlength_correct, Len in R.
  apply rmap_ext.
  - unfold dst. rewrite <- !level_juice_level_phi, level_storebytes_juicy_mem. reflexivity.
  - intros [b' i]. destruct (adr_range_dec (b,o) (Zlength xs) (b',i)) as [A|A].
    + rewrite Len in A. destruct A as [E Hi]; subst b'.
      assert (C:contents_at m (b,i)=contents_at (m_dry jm) (b,i)).
      { rewrite (nth_getN m b o i n Hi ltac:(lia)),(nth_getN (m_dry jm) b o i n Hi ltac:(lia)).
        unfold Mem.loadbytes in L,R. if_tac in L; [|discriminate]. if_tac in R; [|discriminate].
        injection L as EL. injection R as ER. now rewrite EL,ER. }
      unfold dst. simpl m_phi. unfold inflate_store. rewrite resource_at_make_rmap,resource_at_approx.
      destruct (m_phi jm @ (b,i)) eqn:H; auto. destruct k; try reflexivity.
      destruct (juicy_mem_contents _ _ _ _ _ _ H) as [K P]. rewrite C,K,P. reflexivity.
    + apply same_elsewhere; auto.
  - unfold dst. simpl m_phi. unfold inflate_store. rewrite ghost_of_make_rmap. reflexivity.
Qed.
End Store.

Local Lemma copy_align_sub ce ce' (H:cenv_sub ce ce') t
  (A:access_mode t = By_copy) (C:complete_type ce t = true) :
  alignof_blockcopy ce' t = alignof_blockcopy ce t.
Proof.
  destruct t; simpl in A; try discriminate; try solve [destruct i, s; discriminate | destruct f; discriminate]; simpl in *;
    specialize (H i); destruct (ce ! i); try discriminate; rewrite H; reflexivity.
Qed.

Local Lemma copy_cast t (A:access_mode t = By_copy) b ofs m :
  Cop.sem_cast (Vptr b ofs) t t m = Some (Vptr b ofs).
Proof.
  destruct t; simpl in A; try discriminate; try solve [destruct i, s; discriminate | destruct f; discriminate]; unfold Cop.sem_cast, Cop.classify_cast;
    destruct (ident_eq i i); congruence.
Qed.

Section Rule.
Context {CS:compspecs} {Espec:OracleKind}.
Variables (Delta:tycontext) (t:type) (lhs rhs:expr).
Variables (sb db:block) (si di:ptrofs) (sr dw:share).
Let so := Ptrofs.unsigned si.
Let dofs := Ptrofs.unsigned di.
Let n := @Ctypes.sizeof cenv_cs t.
Let a := alignof_blockcopy cenv_cs t.
Variable src:assert.

Local Lemma copy_conditions_eq rho : copy_conditions Delta lhs rhs sb db si di rho =
 tc_lvalue Delta lhs rho && tc_lvalue Delta rhs rho &&
 !! (Vptr db di = eval_lvalue lhs rho) && !! (Vptr sb si = eval_lvalue rhs rho).
Proof. reflexivity. Qed.

Local Lemma copy_result_eq rho : copy_result t sb db si di sr dw src rho = EX xs:list memval,
 !! (Zlength xs = n) &&
 ((memory_block dw n (Vptr db di) && memvals_at dw xs (Vptr db di)) *
  (src rho && memvals_at sr xs (Vptr sb si))).
Proof. reflexivity. Qed.

Lemma semax_store_by_copy
 (TL:typeof lhs=t) (TR:typeof rhs=t) (MODE:access_mode t=By_copy)
 (CT:complete_type cenv_cs t=true)
 (AS:(a|so)) (AD:(a|dofs)) (D:sb <> db \/ so+n <= dofs \/ dofs+n <= so)
 (R:readable_share sr) (W:writable_share dw)
 (SRC:forall rho, src rho |-- memory_block sr n (Vptr sb si)) :
 semax Espec Delta (fun rho => copy_conditions Delta lhs rhs sb db si di rho &&
    (memory_block dw n (Vptr db di) * src rho))
    (Sassign lhs rhs) (normal_ret_assert (copy_result t sb db si di sr dw src)).
Proof.
  assert (N:0<=n) by (pose proof (@Ctypes.sizeof_pos cenv_cs t); unfold n; lia).
  eapply semax_pre; [|apply semax_straight_simple with (B:=copy_conditions Delta lhs rhs sb db si di)
     (P:=fun rho => memory_block dw n (Vptr db di) * src rho)].
  - intro rho. apply andp_left2. apply andp_derives; auto.
  - intro rho. rewrite copy_conditions_eq. repeat apply boxy_andp; auto using extend_prop.
  - intros jm jm1 Delta' ge ve te rho k F f TS CC G CL ENV AGE [H FUN] CE.
    rewrite copy_conditions_eq in CC. destruct CC as [[[TC1 TC2] DL] SL].
    assert (TC:typecheck_environ Delta rho) by (destruct G; eapply typecheck_environ_sub; eauto).
    pose proof (age_jm_phi AGE) as AG.
    apply (tc_lvalue_sub _ _ _ TS _ _ TC) in TC1,TC2.
    apply (pred_hereditary _ _ _ AG) in TC1,TC2.
    destruct (eval_lvalue_relate _ _ _ _ _ lhs jm1 CE ENV (guard_environ_e1 _ _ _ G) TC1)
      as [b [i [L E]]]. rewrite <- DL in E. injection E as Eb Ei. subst b i.
    destruct (eval_lvalue_relate _ _ _ _ _ rhs jm1 CE ENV (guard_environ_e1 _ _ _ G) TC2)
      as [b [i [S E]]]. rewrite <- SL in E. injection E as Eb Ei. subst b i.
    apply later_sepcon2 in H. specialize (H _ (age_laterR AG)).
    rewrite sepcon_comm, sepcon_assoc in H.
    destruct H as [d [rest [J [B [s [frame [J' [Src Fr]]]]]]]].
    pose proof (SRC _ _ Src) as A.
    rewrite block_range in A by auto. destruct A as [_ A].
    rewrite block_range in B by auto. destruct B as [Bound B].
    assert (Js:join_sub s (m_phi jm1)) by
      (eapply join_sub_trans; [exists frame; exact J'|exists d; apply join_comm; exact J]).
    destruct (Mem.range_perm_loadbytes _ _ _ _ (range_read jm1 s sr n sb so Js A)) as [xs LOAD].
    assert (Len:Zlength xs=n) by (rewrite Zlength_correct, (Mem.loadbytes_length _ _ _ _ _ LOAD), Z2Nat.id; lia).
    pose proof (range_write jm1 d dw n db dofs W (ex_intro _ rest J) B) as Write.
    destruct (Mem.range_perm_storebytes (m_dry jm1) db dofs xs) as [m' STORE].
    { rewrite <- Zlength_correct, Len. intros z Hz. apply writable_perm,Write; auto. }
    pose proof (range_exact jm1 s sr n sb so xs N Js A LOAD) as Image.
    assert (W':forall z,dofs<=z<dofs+Zlength xs -> writable (db,z) (m_phi jm1)) by (rewrite Len; auto).
    assert (B':VALspec_range (Zlength xs) dw (db,dofs) d) by (rewrite Len; auto).
    destruct (copy_frame _ _ _ _ _ STORE dw d rest W J B') as [Jnew Bnew].
    rewrite Len in Bnew.
    pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ STORE) as NewLoad.
    rewrite <- Zlength_correct, Len in NewLoad.
    pose proof (range_exact (storebytes_juicy_mem _ _ _ _ _ STORE) (inflate_store m' d) dw n db dofs xs N (ex_intro _ rest Jnew) Bnew NewLoad) as NewImage.
    exists (storebytes_juicy_mem _ _ _ _ _ STORE), te, rho. split3; auto.
    + subst rho; reflexivity.
    + rewrite level_storebytes_juicy_mem. apply age_level; auto.
    + split; [exact G|]. split.
      * split3.
        -- rewrite <- (age_jm_dry AGE) in L,S.
           eapply Clight_core.step_assign with (loc:=db) (ofs:=di) (bf:=Full)
             (v2:=Vptr sb si) (v:=Vptr sb si); [exact L| | |].
           ++ eapply Clight.eval_Elvalue; [exact S|]. apply Clight.deref_loc_copy. now rewrite TR.
           ++ rewrite TR,TL. apply copy_cast; auto.
           ++ rewrite TL. eapply Clight.assign_loc_copy with (bytes:=xs); [exact MODE| | | | |].
              ** intro. rewrite (copy_align_sub _ _ CE _ MODE CT). exact AS.
              ** intro. rewrite (copy_align_sub _ _ CE _ MODE CT). exact AD.
              ** rewrite (cenv_sub_sizeof CE t CT). unfold so, dofs, n in D. tauto.
              ** rewrite (age_jm_dry AGE), (cenv_sub_sizeof CE t CT); exact LOAD.
              ** rewrite (age_jm_dry AGE); exact STORE.
        -- apply (resource_decay_trans _ (Mem.nextblock (m_dry jm1)) _ (m_phi jm1)).
           ++ rewrite (age_jm_dry AGE); lia.
           ++ exact (age1_resource_decay _ _ AGE).
           ++ apply resource_nodecay_decay. apply copy_nodecay; exact W'.
        -- split; [rewrite level_storebytes_juicy_mem; apply age_level; auto|].
           rewrite level_storebytes_juicy_mem. simpl. unfold inflate_store. rewrite ghost_of_make_rmap.
           apply age1_ghost_of; exact AG.
      * split.
        -- rewrite sepcon_comm, copy_result_eq, exp_sepcon1. exists xs.
           rewrite prop_true_andp by auto. rewrite sepcon_assoc.
           exists (inflate_store m' d),rest. split; [exact Jnew|]. split.
           ++ split; [rewrite block_range by auto; split; auto|exact NewImage].
           ++ exists s,frame. split; [exact J'|]. split; [split; [exact Src|exact Image]|exact Fr].
        -- eapply (corable_core _ (m_phi jm1)); [auto|symmetry;apply copy_core|].
           eapply pred_hereditary; eauto.
Qed.
End Rule.

Lemma semax_self_copy {CS:compspecs} {Espec:OracleKind} Delta t lhs rhs b i sh (P:assert)
 (TL:typeof lhs=t) (TR:typeof rhs=t) (MODE:access_mode t=By_copy)
 (CT:complete_type cenv_cs t=true) (A:(alignof_blockcopy cenv_cs t | Ptrofs.unsigned i))
 (W:writable_share sh)
 (SRC:forall rho, P rho |-- memory_block sh (@Ctypes.sizeof cenv_cs t) (Vptr b i)) :
 semax Espec Delta (fun rho => copy_conditions Delta lhs rhs b b i i rho && P rho)
   (Sassign lhs rhs) (normal_ret_assert P).
Proof.
  assert (N:0 <= @Ctypes.sizeof cenv_cs t) by (pose proof (@Ctypes.sizeof_pos cenv_cs t); lia).
  eapply semax_pre; [|apply semax_straight_simple with (B:=copy_conditions Delta lhs rhs b b i i) (P:=P)].
  - intro rho. apply andp_left2. apply andp_derives; auto.
  - intro rho. rewrite copy_conditions_eq. repeat apply boxy_andp; auto using extend_prop.
  - intros jm jm1 Delta' ge ve te rho k F f TS CC G CL ENV AGE [H FUN] CE.
    rewrite copy_conditions_eq in CC. destruct CC as [[[TC1 TC2] DL] SL].
    assert (TC:typecheck_environ Delta rho) by (destruct G; eapply typecheck_environ_sub; eauto).
    pose proof (age_jm_phi AGE) as AG.
    apply (tc_lvalue_sub _ _ _ TS _ _ TC) in TC1,TC2.
    apply (pred_hereditary _ _ _ AG) in TC1,TC2.
    destruct (eval_lvalue_relate _ _ _ _ _ lhs jm1 CE ENV (guard_environ_e1 _ _ _ G) TC1)
      as [d [j [D E]]]. rewrite <- DL in E. injection E as Eb Ei. subst d j.
    destruct (eval_lvalue_relate _ _ _ _ _ rhs jm1 CE ENV (guard_environ_e1 _ _ _ G) TC2)
      as [d [j [S E]]]. rewrite <- SL in E. injection E as Eb Ei. subst d j.
    apply later_sepcon2 in H. specialize (H _ (age_laterR AG)).
    pose proof H as [fr [w [J [_ HP]]]].
    pose proof (SRC _ _ HP) as B. rewrite block_range in B by (auto;lia). destruct B as [_ B].
    assert (Js:join_sub w (m_phi jm1)) by (exists fr;apply join_comm;exact J).
    destruct (Mem.range_perm_loadbytes _ _ _ _ (range_read jm1 w sh _ _ _ Js B)) as [xs L].
    pose proof (range_write jm1 w sh _ _ _ W Js B) as Write.
    destruct (Mem.range_perm_storebytes (m_dry jm1) b (Ptrofs.unsigned i) xs) as [m' ST].
    { rewrite (Mem.loadbytes_length _ _ _ _ _ L), Z2Nat.id by lia. intros z Hz. apply writable_perm,Write;auto. }
    pose proof (self_store_phi _ _ _ _ _ ST _ N L) as PHI.
    exists (storebytes_juicy_mem _ _ _ _ _ ST), te, rho. split3; auto.
    + subst rho; reflexivity.
    + rewrite level_storebytes_juicy_mem. apply age_level; auto.
    + split; [exact G|]. split.
      * split3.
        -- rewrite <- (age_jm_dry AGE) in D,S.
           eapply Clight_core.step_assign with (loc:=b) (ofs:=i) (bf:=Full)
             (v2:=Vptr b i) (v:=Vptr b i); [exact D| | |].
           ++ eapply Clight.eval_Elvalue; [exact S|]. apply Clight.deref_loc_copy. now rewrite TR.
           ++ rewrite TR,TL. apply copy_cast; auto.
           ++ rewrite TL. eapply Clight.assign_loc_copy with (bytes:=xs); [exact MODE| | | | |].
              ** intro. rewrite (copy_align_sub _ _ CE _ MODE CT). exact A.
              ** intro. rewrite (copy_align_sub _ _ CE _ MODE CT). exact A.
              ** right; left; reflexivity.
              ** rewrite (age_jm_dry AGE), (cenv_sub_sizeof CE t CT); exact L.
              ** rewrite (age_jm_dry AGE); exact ST.
        -- rewrite PHI. exact (age1_resource_decay _ _ AGE).
        -- split; [rewrite level_storebytes_juicy_mem;apply age_level;auto|].
           rewrite level_storebytes_juicy_mem, PHI. apply age1_ghost_of;exact AG.
      * rewrite PHI. split; [exact H|]. eapply pred_hereditary; eauto.
Qed.

Local Lemma exact_unique sh b ofs xs ys w (X: Zlength xs = Zlength ys)
 (A:address_memvals_at sh xs (b,ofs) w) (B:address_memvals_at sh ys (b,ofs) w) : xs=ys.
Proof.
  pose proof X as X'. rewrite !Zlength_correct in X'.
  apply nth_ext with (d:=Undef) (d':=Undef); [lia|].
  intros i Hi. specialize (A (b,ofs+Z.of_nat i)). specialize (B (b,ofs+Z.of_nat i)).
  hnf in A,B. rewrite Zlength_correct in A,B.
  rewrite if_true in A,B by (split; auto; lia).
  destruct A as [ra HA], B as [rb HB]. hnf in HA,HB. rewrite HA in HB.
  simpl snd in HB. replace (ofs + Z.of_nat i - ofs) with (Z.of_nat i) in HB by lia.
  rewrite Nat2Z.id in HB. inversion HB; auto.
Qed.

Local Lemma bytes_load jm w sh b ofs xs (J:join_sub w (m_phi jm))
 (A:address_memvals_at sh xs (b,ofs) w) :
 Mem.loadbytes (m_dry jm) b ofs (Zlength xs) = Some xs.
Proof.
  assert (N:0 <= Zlength xs) by (rewrite Zlength_correct; lia).
  pose proof (exact_range sh b ofs xs w A) as B.
  destruct (Mem.range_perm_loadbytes _ _ _ _ (range_read jm w sh _ b ofs J B)) as [ys Y].
  pose proof (range_exact jm w sh _ b ofs ys N J B Y) as E.
  assert (LY: Zlength ys=Zlength xs) by (rewrite Zlength_correct,(Mem.loadbytes_length _ _ _ _ _ Y),Z2Nat.id;lia).
  rewrite <- (exact_unique sh b ofs xs ys w (eq_sym LY) A E) in Y; exact Y.
Qed.

Local Lemma byte_window m b start n bytes off width :
  Mem.loadbytes m b start n = Some bytes -> 0 <= off -> 0 <= width -> off + width <= n ->
  Mem.loadbytes m b (start + off) width = Some (firstn (Z.to_nat width) (skipn (Z.to_nat off) bytes)).
Proof.
  intros L A B C.
  replace n with (off + (n - off)) in L by lia.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ L ltac:(lia) ltac:(lia)) as (pre & rest & P & R & ->).
  replace (n - off) with (width + (n - off - width)) in R by lia.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ R ltac:(lia) ltac:(lia)) as (mid & tail & M & _ & ->).
  rewrite <- (Mem.loadbytes_length _ _ _ _ _ P), List.skipn_app, skipn_all, Nat.sub_diag.
  change (Mem.loadbytes m b (start + off) width = Some (firstn (Z.to_nat width) (mid ++ tail))).
  rewrite <- (Mem.loadbytes_length _ _ _ _ _ M), List.firstn_app, firstn_all, Nat.sub_diag.
  now rewrite firstn_O, app_nil_r.
Qed.

(* After a copy, aligned in-bounds loads at the same offset agree. *)
Theorem copy_result_load {CS:compspecs} t sb db si di sr dw src rho jm w ch off
  (J:join_sub w (m_phi jm))
  (P:copy_result t sb db si di sr dw src rho w)
  (O:0<=off) (B:off+size_chunk ch<= @Ctypes.sizeof cenv_cs t)
  (AS:(align_chunk ch | Ptrofs.unsigned si+off))
  (AD:(align_chunk ch | Ptrofs.unsigned di+off)) :
  exists v, Mem.load ch (m_dry jm) sb (Ptrofs.unsigned si+off)=Some v /\
            Mem.load ch (m_dry jm) db (Ptrofs.unsigned di+off)=Some v.
Proof.
  rewrite copy_result_eq in P. destruct P as [xs [L [d [s [H [[_ D] [_ S]]]]]]]. rewrite <- L in B.
  assert (Js:join_sub s (m_phi jm)) by (eapply join_sub_trans; [exists d;apply join_comm;exact H|exact J]).
  assert (Jd:join_sub d (m_phi jm)) by (eapply join_sub_trans; [exists s;exact H|exact J]).
  pose proof (bytes_load jm s sr sb (Ptrofs.unsigned si) xs Js S) as R.
  pose proof (bytes_load jm d dw db (Ptrofs.unsigned di) xs Jd D) as W.
  pose proof (size_chunk_pos ch) as N.
  pose proof (byte_window _ _ _ _ _ off (size_chunk ch) R O ltac:(lia) B) as X.
  pose proof (byte_window _ _ _ _ _ off (size_chunk ch) W O ltac:(lia) B) as Y.
  eexists; split; eapply Mem.loadbytes_load; eauto.
Qed.
