From compcert Require Export Clightdefs.
Require Import VST.sepcomp.semantics.

Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas VST.veric.juicy_mem_ops.
Require Import VST.veric.res_predicates.
Require Import VST.veric.extend_tc.
Require Import VST.veric.Clight_seplog.
Require Import VST.veric.Clight_assert_lemmas.
Require Import VST.sepcomp.extspec.
Require Import VST.sepcomp.step_lemmas.
Require Import VST.veric.juicy_extspec.
Require Import VST.veric.tycontext.
Require Import VST.veric.expr2.
Require Import VST.veric.semax.
Require Import VST.veric.semax_lemmas.
Require Import VST.veric.semax_conseq.
Require Import VST.veric.Clight_lemmas.
Require Import VST.veric.Clight_initial_world.
Require Import VST.veric.semax_call.
Require Import VST.veric.semax_straight.
Require Import VST.veric.semax_loop.
Require Import VST.veric.semax_switch.
Require Import VST.veric.semax_prog.
Require Import VST.veric.semax_ext.
Require Import VST.veric.SeparationLogic.
Require Import VST.floyd.SeparationLogicFacts.
Require Import VST.floyd.SeparationLogicAsLogic.
Require Import VST.veric.SeparationLogicSoundness.
Require Import VST.floyd.FusionExact VST.floyd.FusionExactSem.
Local Open Scope logic.
Require Import VST.veric.ghost_PCM.

Import Clight expr2 LiftNotation.
Import VST.msl.seplog.
Local Open Scope logic.

Require Import VST.veric.Clight_core.

Module Type EXACT_STORE_BACKWARD.
  Declare Module CSHL_Def : CLIGHT_SEPARATION_HOARE_LOGIC_DEF.
  Definition semax_body_widen
     (w: ident -> bool)
     (V: varspecs) (G: funspecs) {C: compspecs} (f: function) (spec: ident * funspec): Prop :=
  match spec with (_, mk_funspec fsig cc A P Q _ _) =>
    fst fsig = map snd (fst (fn_funsig f)) /\
    snd fsig = snd (fn_funsig f) /\
  forall Espec ts x,
    @CSHL_Def.semax C Espec (func_tycontext_widen w f V G nil)
        (fun rho => Clight_seplog.close_precondition (map fst f.(fn_params)) (P ts x) rho * stackframe_of f rho)
         f.(fn_body)
        (frame_ret_assert (function_body_ret_assert (fn_return f) (Q ts x)) (stackframe_of f))
  end.
  Parameter semax_store_exact_backward :
    forall {CS : compspecs} {Espec : OracleKind} Delta e1 e2 P,
    @CSHL_Def.semax CS Espec Delta (exact_store_pre Delta e1 e2 P)
      (Sassign e1 e2) (normal_ret_assert P).
  Parameter semax_store_exact_sem_backward :
    forall {CS : compspecs} {Espec : OracleKind} Delta e1 e2 P,
    @CSHL_Def.semax CS Espec Delta (exact_store_sem_pre Delta e1 e2 P)
      (Sassign e1 e2) (normal_ret_assert P).
  Parameter semax_load_exact_sem_backward :
    forall {CS : compspecs} {Espec : OracleKind} Delta id e P,
    @CSHL_Def.semax CS Espec Delta (exact_load_sem_pre Delta id e P)
      (Sset id e) (normal_ret_assert P).
  Parameter semax_func_cons_widen :
    forall {Espec: OracleKind}
       w fs id f fsig cc A P Q NEP NEQ (V: varspecs) (G G': funspecs) {C: compspecs} (ge: Genv.t Clight.fundef type) b,
    andb (id_in_list id (map (@fst _ _) G))
    (andb (negb (id_in_list id (map (@fst ident Clight.fundef) fs)))
      (semax_body_params_ok f)) = true ->
    Forall
       (fun it : ident * type =>
        complete_type cenv_cs (snd it) =
        true) (fn_vars f) ->
     var_sizes_ok (f.(fn_vars)) ->
     f.(fn_callconv) = cc ->
     Genv.find_symbol ge id = Some b ->
     Genv.find_funct_ptr ge b = Some (Ctypes.Internal f) ->
    semax_body_widen w V G f (id, mk_funspec fsig cc A P Q NEP NEQ) ->
    @CSHL_Def.semax_func Espec V G C ge fs G' ->
    @CSHL_Def.semax_func Espec V G C ge ((id, Ctypes.Internal f)::fs)
               ((id, mk_funspec fsig cc A P Q NEP NEQ) :: G').
End EXACT_STORE_BACKWARD.

Module VericExactStore <: EXACT_STORE_BACKWARD with Module CSHL_Def := VericDef.
Module CSHL_Def := VericDef.
Definition semax_body_widen
   (w: ident -> bool)
   (V: varspecs) (G: funspecs) {C: compspecs} (f: function) (spec: ident * funspec): Prop :=
match spec with (_, mk_funspec fsig cc A P Q _ _) =>
  fst fsig = map snd (fst (fn_funsig f)) /\
  snd fsig = snd (fn_funsig f) /\
forall Espec ts x,
  @CSHL_Def.semax C Espec (func_tycontext_widen w f V G nil)
      (fun rho => Clight_seplog.close_precondition (map fst f.(fn_params)) (P ts x) rho * stackframe_of f rho)
       f.(fn_body)
      (frame_ret_assert (function_body_ret_assert (fn_return f) (Q ts x)) (stackframe_of f))
end.
Module Conseq := GenConseq (VericDef) (VericMinimumSeparationLogic).
Module ConseqFacts := GenConseqFacts (VericDef) (Conseq).
Module ExtrFacts := GenExtrFacts (VericDef) (Conseq) (VericMinimumSeparationLogic).
Import Conseq ConseqFacts ExtrFacts.
Local Transparent mpred Nveric Sveric Cveric Iveric Rveric SIveric SRveric Bveric.

Lemma semax_store_exact_backward :
  forall {CS : compspecs} {Espec : OracleKind} Delta e1 e2 P,
  @CSHL_Def.semax CS Espec Delta (exact_store_pre Delta e1 e2 P)
    (Sassign e1 e2) (normal_ret_assert P).
Proof.
  intros. unfold exact_store_pre.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro sh.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro ch.
  apply semax_extract_prop; intros [WS HM].
  rewrite tc_expr_eq.
  eapply semax_post' with (R' := (
    (fun rho => exact_mapsto sh ch
      (force_val (sem_cast (typeof e2) (typeof e1) (eval_expr e2 rho)))
      (eval_lvalue e1 rho)) *
    ((fun rho => exact_mapsto sh ch
      (force_val (sem_cast (typeof e2) (typeof e1) (eval_expr e2 rho)))
      (eval_lvalue e1 rho)) -* P))%logic);
    [| exact (FusionExactSem.semax_store_exact Delta e1 e2 sh
    ((fun rho => exact_mapsto sh ch
      (force_val (sem_cast (typeof e2) (typeof e1) (eval_expr e2 rho)))
      (eval_lvalue e1 rho)) -* P) ch (writable_writable0 WS) HM)].
  apply andp_left2. apply modus_ponens_wand.
Qed.

Lemma semax_store_exact_sem_backward :
  forall {CS : compspecs} {Espec : OracleKind} Delta e1 e2 P,
  @CSHL_Def.semax CS Espec Delta (exact_store_sem_pre Delta e1 e2 P)
    (Sassign e1 e2) (normal_ret_assert P).
Proof.
  intros. unfold exact_store_sem_pre.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro sh.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro ch.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro B.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro v.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro p.
  apply semax_extract_prop; intros [WS [HM [HV Heval]]].
  eapply semax_post' with (R' :=
    (fun rho => !! B rho &&
      (exact_mapsto sh ch (v rho) (p rho) *
       ((fun rho' => !! B rho' && exact_mapsto sh ch (v rho') (p rho')) -* P) rho))%logic);
    [| exact (FusionExactSem.semax_store_exact_sem Delta e1 e2 sh ch B v p
        ((fun rho' => !! B rho' && exact_mapsto sh ch (v rho') (p rho')) -* P)
        WS HM HV Heval)].
  apply andp_left2.
  intro rho; constructor; intros w [HB [w1 [w2 [HJ [Hex Hw]]]]].
  eapply Hw; [apply necR_refl | apply join_comm; exact HJ | split; [exact HB | exact Hex]].
Qed.

Lemma semax_load_exact_sem_backward :
  forall {CS : compspecs} {Espec : OracleKind} Delta id e P,
  @CSHL_Def.semax CS Espec Delta (exact_load_sem_pre Delta id e P)
    (Sset id e) (normal_ret_assert P).
Proof.
  intros. unfold exact_load_sem_pre.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro sh.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro ch.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro e1.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro tcast.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro B.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro p.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro v.
  apply VericMinimumSeparationLogic.semax_extract_exists; intro vres.
  apply semax_extract_prop; intros [He [Hid [HR [HM [HV [Hdec [Hvres Heval]]]]]]].
  subst e.
  set (P0 := ((fun rho => exact_mapsto sh ch v (p rho) * TT) && subst id (`vres) P)%logic).
  eapply semax_post' with (R' :=
    (fun rho => EX old : val, !! (eval_id id rho = vres) && subst id (`old) P0 rho)%logic).
  - apply andp_left2. intro rho; constructor.
    intros w [old [Hevid [_ HP]]].
    unfold subst, liftx, lift, env_set in HP; simpl in HP.
    rewrite Map.override in HP.
    assert (Hget : Map.get (te_of rho) id = Some vres).
    { hnf in Hevid. unfold eval_id, force_val in Hevid.
      destruct (Map.get (te_of rho) id) as [v0 |] eqn:E; [subst; reflexivity |].
      destruct vres; simpl in Hvres; try contradiction; discriminate. }
    assert (Hrho : mkEnviron (ge_of rho) (ve_of rho) (Map.set id vres (te_of rho)) = rho).
    { destruct rho; simpl in *. f_equal. apply Map.override_same; exact Hget. }
    rewrite Hrho in HP. exact HP.
  - exact (FusionExactSem.semax_load_exact_sem Delta sh ch id e1 tcast B p v vres P0
      Hid HR HM HV Hdec Hvres Heval
      (fun rho w Hw => proj1 (proj2 Hw))).
Qed.

Lemma semax_func_cons_widen :
  forall {Espec: OracleKind}
     w fs id f fsig cc A P Q NEP NEQ (V: varspecs) (G G': funspecs) {C: compspecs} (ge: Genv.t Clight.fundef type) b,
  andb (id_in_list id (map (@fst _ _) G))
  (andb (negb (id_in_list id (map (@fst ident Clight.fundef) fs)))
    (semax_body_params_ok f)) = true ->
  Forall
     (fun it : ident * type =>
      complete_type cenv_cs (snd it) =
      true) (fn_vars f) ->
   var_sizes_ok (f.(fn_vars)) ->
   f.(fn_callconv) = cc ->
   Genv.find_symbol ge id = Some b ->
   Genv.find_funct_ptr ge b = Some (Ctypes.Internal f) ->
  semax_body_widen w V G f (id, mk_funspec fsig cc A P Q NEP NEQ) ->
  @CSHL_Def.semax_func Espec V G C ge fs G' ->
  @CSHL_Def.semax_func Espec V G C ge ((id, Ctypes.Internal f)::fs)
             ((id, mk_funspec fsig cc A P Q NEP NEQ) :: G').
Proof.
  intros. eapply semax_prog.semax_func_cons_widen; eauto.
Qed.
End VericExactStore.

Module DeepEmbeddedSoundness
       (Def: CLIGHT_SEPARATION_HOARE_LOGIC_DEF)
       (MinimumLogic: MINIMUM_CLIGHT_SEPARATION_HOARE_LOGIC with Module CSHL_Def := Def)
        (Sound: SEPARATION_HOARE_LOGIC_SOUNDNESS with Module CSHL_Def := Def)
        (ExactStore: EXACT_STORE_BACKWARD with Module CSHL_Def := Def)
       <: SEPARATION_HOARE_LOGIC_SOUNDNESS.

Module DeepEmbedded := DeepEmbedded (Def) (MinimumLogic).

Module CSHL_Def := DeepEmbedded.DeepEmbeddedDef.

Module CSHL_Defs := DeepEmbedded.DeepEmbeddedDefs.

Arguments CSHL_Def.semax {_} {_} _ _ _ _.

Module Conseq := GenConseq (Def) (MinimumLogic).

Module ExtrFacts := GenExtrFacts (Def) (Conseq) (MinimumLogic).

Import Conseq ExtrFacts.

Module CallF: CLIGHT_SEPARATION_HOARE_LOGIC_CALL_FORWARD with Module CSHL_Def := Def.

Module CSHL_Def := Def.
  
Definition semax_call_forward := @MinimumLogic.semax_call.

End CallF.

Module CallB := CallF2B (Def) (Conseq) (MinimumLogic) (CallF).

Module SetF: CLIGHT_SEPARATION_HOARE_LOGIC_SET_FORWARD with Module CSHL_Def := Def.

Module CSHL_Def := Def.
  
Definition semax_set_forward := @MinimumLogic.semax_set_forward.

End SetF.

Module SetB := SetF2B (Def) (Conseq) (MinimumLogic) (SetF).

Module PtrCmpF: CLIGHT_SEPARATION_HOARE_LOGIC_PTR_CMP_FORWARD with Module CSHL_Def := Def.

Module CSHL_Def := Def.
  
Definition semax_ptr_compare_forward := @MinimumLogic.semax_ptr_compare.

End PtrCmpF.

Module PtrCmpB := PtrCmpF2B (Def) (Conseq) (MinimumLogic) (PtrCmpF).

Module LoadF: CLIGHT_SEPARATION_HOARE_LOGIC_LOAD_FORWARD with Module CSHL_Def := Def.

Module CSHL_Def := Def.
  
Definition semax_load_forward := @MinimumLogic.semax_load.

End LoadF.

Module LoadB := LoadF2B (Def) (Conseq) (MinimumLogic) (LoadF).

Module CastLoadF: CLIGHT_SEPARATION_HOARE_LOGIC_CAST_LOAD_FORWARD with Module CSHL_Def := Def.

Module CSHL_Def := Def.
  
Definition semax_cast_load_forward := @MinimumLogic.semax_cast_load.

End CastLoadF.

Module CastLoadB := CastLoadF2B (Def) (Conseq) (MinimumLogic) (CastLoadF).

Module StoreF: CLIGHT_SEPARATION_HOARE_LOGIC_STORE_FORWARD with Module CSHL_Def := Def.

Module CSHL_Def := Def.
  
Definition semax_store_forward := @MinimumLogic.semax_store.

End StoreF.

Module StoreB := StoreF2B (Def) (Conseq) (MinimumLogic) (StoreF).

Module StoreUnionHackF: CLIGHT_SEPARATION_HOARE_LOGIC_STORE_UNION_HACK_FORWARD with Module CSHL_Def := Def.

Module CSHL_Def := Def.
  
Definition semax_store_union_hack_forward := @MinimumLogic.semax_store_union_hack.

End StoreUnionHackF.

Module StoreUnionHackB := StoreUnionHackF2B (Def) (Conseq) (MinimumLogic) (StoreUnionHackF).

Module Extr : CLIGHT_SEPARATION_HOARE_LOGIC_EXTRACTION with Module CSHL_Def := Def := MinimumLogic.

Module Sset := ToSset (Def) (Conseq) (Extr) (SetB) (PtrCmpB) (LoadB) (CastLoadB).

Module Sassign := ToSassign (Def) (Conseq) (Extr) (StoreB) (StoreUnionHackB).

Theorem semax_sound: forall Espec CS Delta P c Q,
  @DeepEmbedded.DeepEmbeddedDef.semax Espec CS Delta P c Q ->
  @Def.semax Espec CS Delta P c Q.
Proof.
  intros.
  induction H.
  + apply semax_extract_prop.
    intros.
    apply MinimumLogic.semax_ifthenelse; auto.
  + eapply MinimumLogic.semax_seq; eauto.
  + apply MinimumLogic.semax_break.
  + apply MinimumLogic.semax_continue.
  + eapply MinimumLogic.semax_loop; eauto.
  + apply semax_extract_prop.
    intros.
    apply MinimumLogic.semax_switch; auto.
  + apply CallB.semax_call_backward.
  + apply MinimumLogic.semax_return.
  + apply semax_orp.
    - apply Sset.semax_set_ptr_compare_load_cast_load_backward.
    - apply ExactStore.semax_load_exact_sem_backward.
  + apply semax_orp.
    - apply Sassign.semax_store_store_union_hack_backward.
    - apply semax_orp.
      * apply ExactStore.semax_store_exact_backward.
      * apply ExactStore.semax_store_exact_sem_backward.
  + apply MinimumLogic.semax_skip.
  + rewrite <- (log_normalize.andp_dup seplog.FF).
    unfold seplog.FF at 1.
    apply semax_extract_prop.
    tauto.
  + apply MinimumLogic.semax_Slabel; auto.
  + rewrite <- (log_normalize.andp_dup seplog.FF).
    unfold seplog.FF at 1.
    apply semax_extract_prop.
    tauto.
  + eapply MinimumLogic.semax_conseq; eauto.
Qed.

Theorem semax_body_sound: forall Vspec Gspec CS f id,
  @DeepEmbedded.DeepEmbeddedDefs.semax_body Vspec Gspec CS f id ->
  @MinimumLogic.CSHL_Defs.semax_body Vspec Gspec CS f id.
Proof.
  intros.
  unfold MinimumLogic.CSHL_Defs.semax_body, CSHL_Defs.semax_body in H |- *.
  destruct id.
  destruct f0.
  destruct H as [H' [H'' H]]; split3; auto. clear H' H''; intros.
  apply semax_sound.
  apply H.
Qed.

Theorem semax_body_widen_sound: forall w Vspec Gspec CS f id,
  @DeepEmbedded.semax_body_widen w Vspec Gspec CS f id ->
  @ExactStore.semax_body_widen w Vspec Gspec CS f id.
Proof.
  intros.
  unfold ExactStore.semax_body_widen, DeepEmbedded.semax_body_widen, AuxDefs.semax_body_widen in H |- *.
  destruct id.
  destruct f0.
  destruct H as [H' [H'' H]]; split3; auto. clear H' H''; intros.
  apply semax_sound.
  apply H.
Qed.

Theorem semax_func_sound: forall Espec Vspec Gspec CS ge ids fs,
  @DeepEmbedded.DeepEmbeddedDef.semax_func Espec Vspec Gspec CS ge ids fs ->
  @Def.semax_func Espec Vspec Gspec CS ge ids fs.
Proof.
  intros.
  induction H.
  + apply MinimumLogic.semax_func_nil.
  + eapply MinimumLogic.semax_func_cons; eauto.
    apply semax_body_sound; auto.
  + eapply ExactStore.semax_func_cons_widen with (w := w); eauto.
    apply semax_body_widen_sound; auto.
  + eapply MinimumLogic.semax_func_cons_ext; eauto.
  + apply (@MinimumLogic.semax_func_mono Espec _ _ CSUB ge ge' Gfs Gffp); auto.
  + apply MinimumLogic.semax_func_app; auto.
  + eapply MinimumLogic.semax_func_subsumption; eauto.
  + eapply MinimumLogic.semax_func_join; eauto.
  + eapply MinimumLogic.semax_func_firstn; eauto.
  + eapply MinimumLogic.semax_func_skipn; eauto.
Qed.

Theorem semax_prog_sound': forall Espec CS prog z Vspec Gspec,
  @DeepEmbedded.DeepEmbeddedDefs.semax_prog Espec CS prog z Vspec Gspec ->
  @MinimumLogic.CSHL_Defs.semax_prog Espec CS prog z Vspec Gspec.
Proof.
  intros.
  hnf in H |- *.
  pose proof semax_func_sound Espec Vspec Gspec CS (Genv.globalenv prog) (prog_funct prog) Gspec.
  tauto.
Qed.

Theorem semax_prog_sound: forall Espec CS prog z Vspec Gspec,
  @DeepEmbedded.DeepEmbeddedDefs.semax_prog Espec CS prog z Vspec Gspec ->
  @semax_prog.semax_prog Espec CS prog z Vspec Gspec.
Proof.
  intros.
  apply Sound.semax_prog_sound, semax_prog_sound'; auto.
Qed.

Theorem semax_prog_rule :
  forall {Espec: OracleKind}{CS: compspecs},
  forall V G prog m h z,
  postcondition_allows_exit Espec tint ->
     @DeepEmbedded.DeepEmbeddedDefs.semax_prog Espec CS prog z V G ->
     Genv.init_mem prog = Some m ->
     { b : block & { q : Clight_core.state &
       (Genv.find_symbol (globalenv prog) (prog_main prog) = Some b) *
       (forall jm, m_dry jm = m -> exists jm', semantics.initial_core (juicy_core_sem (cl_core_sem (globalenv prog))) h
                    jm q jm' (Vptr b Ptrofs.zero) nil) *
       forall n,
         { jm |
           m_dry jm = m /\ level jm = n /\
           nth_error (ghost_of (m_phi jm)) 0 = Some (Some (ext_ghost z, NoneP)) /\
           (exists z, join (m_phi jm) (wsat_rmap (m_phi jm)) (m_phi z) /\ ext_order jm z) /\
           jsafeN (@OK_spec Espec) (globalenv prog) z q jm /\
           no_locks (m_phi jm) /\
           matchfunspecs (globalenv prog) G (m_phi jm) /\
           app_pred (funassert (nofunc_tycontext V G) (empty_environ (globalenv prog))) (m_phi jm)
     } } }%type.
Proof.
  intros.
  apply Sound.semax_prog_rule; eauto.
  eapply semax_prog_sound'; eauto.
Qed.

End DeepEmbeddedSoundness.

(********************************************************)
(*                                                      *)
(*            Main Theorem of Verifiable C              *)
(*                                                      *)
(********************************************************)

Module Type FUSION_MAIN_THEOREM_STATEMENT.
Include MAIN_THEOREM_STATEMENT.

Definition semax_body_widen
   (w: ident -> bool)
   (V: varspecs) (G: funspecs) {C: compspecs} (f: function) (spec: ident * funspec): Prop :=
match spec with (_, mk_funspec fsig cc A P Q _ _) =>
  fst fsig = map snd (fst (fn_funsig f)) /\
  snd fsig = snd (fn_funsig f) /\
forall Espec ts x,
  @CSHL_Def.semax C Espec (func_tycontext_widen w f V G nil)
      (fun rho => Clight_seplog.close_precondition (map fst f.(fn_params)) (P ts x) rho * stackframe_of f rho)
       f.(fn_body)
      (frame_ret_assert (function_body_ret_assert (fn_return f) (Q ts x)) (stackframe_of f))
end.

Parameter semax_store_exact :
  forall {CS : compspecs} {Espec : OracleKind} Delta e1 e2 sh ch P,
  writable_share sh -> access_mode (typeof e1) = By_value ch ->
  @CSHL_Def.semax CS Espec Delta
    (|> (tc_lvalue Delta e1 && tc_expr Delta (Ecast e2 (typeof e1)) &&
      ((fun rho => mapsto_ sh (typeof e1) (eval_lvalue e1 rho)) * P)))
    (Sassign e1 e2)
    (normal_ret_assert ((fun rho => exact_mapsto sh ch
      (force_val (sem_cast (typeof e2) (typeof e1) (eval_expr e2 rho)))
      (eval_lvalue e1 rho)) * P)).

Parameter semax_store_exact_sem :
  forall {CS : compspecs} {Espec : OracleKind} Delta e1 e2 sh ch
    (B : environ -> Prop) (v p : environ -> val) (P : environ -> mpred),
  writable0_share sh ->
  access_mode (typeof e1) = By_value ch ->
  type_is_volatile (typeof e1) = false ->
  exact_store_sem_eval Delta e1 e2 B v p ->
  @CSHL_Def.semax CS Espec Delta
    (fun rho => !! B rho && |> (mapsto_ sh (typeof e1) (p rho) * P rho))
    (Sassign e1 e2)
    (normal_ret_assert
      (fun rho => !! B rho && (exact_mapsto sh ch (v rho) (p rho) * P rho))).

Parameter semax_load_exact_sem :
  forall {CS : compspecs} {Espec : OracleKind} Delta sh ch id e1 tcast
    (B : environ -> Prop) (p : environ -> val) (v vres : val) (P : environ -> mpred),
  typeof_temp Delta id = Some int_or_ptr_type ->
  readable_share sh ->
  access_mode (typeof e1) = By_value ch ->
  type_is_volatile (typeof e1) = false ->
  decode_val ch (encode_val ch v) = v ->
  is_pointer_or_integer vres ->
  exact_load_sem_eval Delta e1 tcast B p v vres ->
  (forall rho, !! B rho && P rho |-- exact_mapsto sh ch v (p rho) * TT) ->
  @CSHL_Def.semax CS Espec Delta
    (fun rho => !! B rho && |> P rho)
    (Sset id (match tcast with None => e1 | Some t => Ecast e1 t end))
    (normal_ret_assert
      (fun rho => EX old : val, !! (eval_id id rho = vres) && subst id (`old) P rho)).

Parameter semax_func_cons_widen :
  forall {Espec: OracleKind}
     w fs id f fsig cc A P Q NEP NEQ (V: varspecs) (G G': funspecs) {C: compspecs} (ge: Genv.t Clight.fundef type) b,
  andb (id_in_list id (map (@fst _ _) G))
  (andb (negb (id_in_list id (map (@fst ident Clight.fundef) fs)))
    (semax_body_params_ok f)) = true ->
  Forall
     (fun it : ident * type =>
      complete_type cenv_cs (snd it) =
      true) (fn_vars f) ->
   var_sizes_ok (f.(fn_vars)) ->
   f.(fn_callconv) = cc ->
   Genv.find_symbol ge id = Some b ->
   Genv.find_funct_ptr ge b = Some (Ctypes.Internal f) ->
  semax_body_widen w V G f (id, mk_funspec fsig cc A P Q NEP NEQ) ->
  @CSHL_Def.semax_func Espec V G C ge fs G' ->
  @CSHL_Def.semax_func Espec V G C ge ((id, Ctypes.Internal f)::fs)
             ((id, mk_funspec fsig cc A P Q NEP NEQ) :: G').
End FUSION_MAIN_THEOREM_STATEMENT.

Module MainTheorem: FUSION_MAIN_THEOREM_STATEMENT.

Module DeepEmbedded := DeepEmbedded (VericDef) (VericMinimumSeparationLogic).

Import DeepEmbedded.

Module CSHL_Def := DeepEmbeddedDef.

Module CSHL_Defs := DeepEmbeddedDefs.

Module CSHL_MinimumLogic := DeepEmbeddedMinimumSeparationLogic.

Module CSHL_PracticalLogic := DeepEmbeddedPracticalLogic.

Module CSHL_Sound := DeepEmbeddedSoundness (VericDef) (VericMinimumSeparationLogic) (VericSound) (VericExactStore).

Definition semax_body_widen := @DeepEmbedded.semax_body_widen.
Definition semax_store_exact := @DeepEmbedded.semax_store_exact.
Definition semax_store_exact_sem := @DeepEmbedded.semax_store_exact_sem.
Definition semax_load_exact_sem := @DeepEmbedded.semax_load_exact_sem.
Definition semax_func_cons_widen := @DeepEmbedded.semax_func_cons_widen.

End MainTheorem.
