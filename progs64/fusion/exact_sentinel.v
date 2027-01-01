(* End-to-end regression client for exact sentinel load/store and opt-in
   per-function fn_temps widening (zero new axioms, zero Events.* leakage). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.FusionStore.
Require Import compcert.common.Memdata.
Import Clightdefs.ClightNotations.
Import compcert.lib.Maps.
Local Open Scope Z_scope.
Local Open Scope logic.

Section ExactSentinelAST.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Definition _Error_s : ident := $"Error_s".
Definition _Eurydice_dst_ref_mut_5b_s : ident := $"Eurydice_dst_ref_mut_5b_s".
Definition _Eurydice_vec_empty2 : ident := $"Eurydice_vec_empty2".
Definition _Eurydice_vec_move_empty2 : ident := $"Eurydice_vec_move_empty2".
Definition _alloc_vec_drop_slice_cast : ident := $"alloc_vec_drop_slice_cast".
Definition __186 : ident := $"_186".
Definition _capacity : ident := $"capacity".
Definition _code : ident := $"code".
Definition _element_alignment : ident := $"element_alignment".
Definition _element_size : ident := $"element_size".
Definition _len : ident := $"len".
Definition _meta : ident := $"meta".
Definition _out : ident := $"out".
Definition _out_slice : ident := $"out_slice".
Definition _ptr : ident := $"ptr".
Definition _s0 : ident := $"s0".
Definition _value : ident := $"value".
Definition _vector : ident := $"vector".
Definition _t'1 : ident := 128%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'4 : ident := 131%positive.

Definition f_Eurydice_vec_empty2 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_element_size, tulong) :: (_element_alignment, tulong) ::
                (_out, (tptr (Tstruct __186 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sassign
    (Efield
      (Ederef (Etempvar _out (tptr (Tstruct __186 noattr)))
        (Tstruct __186 noattr)) _ptr (tptr tschar))
    (Ecast (Ecast (Etempvar _element_alignment tulong) tulong) (tptr tschar)))
  (Ssequence
    (Sassign
      (Efield
        (Ederef (Etempvar _out (tptr (Tstruct __186 noattr)))
          (Tstruct __186 noattr)) _len tulong)
      (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Sifthenelse (Ebinop Oeq (Etempvar _element_size tulong)
                     (Econst_int (Int.repr 0) tint) tint)
        (Sset _t'1 (Ecast (Econst_long (Int64.repr (-1)) tulong) tulong))
        (Sset _t'1 (Ecast (Econst_int (Int.repr 0) tint) tulong)))
      (Sassign
        (Efield
          (Ederef (Etempvar _out (tptr (Tstruct __186 noattr)))
            (Tstruct __186 noattr)) _capacity tulong) (Etempvar _t'1 tulong)))))
|}.

Definition f_Eurydice_vec_move_empty2 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_capacity, tulong) :: (_element_size, tulong) ::
                (_element_alignment, tulong) ::
                (_out, (tptr (Tstruct __186 noattr))) :: nil);
  fn_vars := ((_value, (Tstruct __186 noattr)) :: nil);
  fn_temps := ((_t'1, tint) :: (_t'4, (tptr tschar)) :: (_t'3, tulong) ::
               (_t'2, tulong) :: nil);
  fn_body :=
(Ssequence
  (Scall None
    (Evar _Eurydice_vec_empty2 (Tfunction
                                 (tulong :: tulong ::
                                  (tptr (Tstruct __186 noattr)) :: nil) tvoid
                                 cc_default))
    ((Etempvar _element_size tulong) ::
     (Etempvar _element_alignment tulong) ::
     (Eaddrof (Evar _value (Tstruct __186 noattr))
       (tptr (Tstruct __186 noattr))) :: nil))
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _element_size tulong)
                   (Econst_int (Int.repr 0) tint) tint)
      (Sset _t'1 (Econst_int (Int.repr 1) tint))
      (Sset _t'1
        (Ecast
          (Ebinop Oeq (Etempvar _capacity tulong)
            (Econst_int (Int.repr 0) tint) tint) tbool)))
    (Sifthenelse (Etempvar _t'1 tint)
      (Ssequence
        (Ssequence
          (Sset _t'4
            (Efield (Evar _value (Tstruct __186 noattr)) _ptr (tptr tschar)))
          (Sassign
            (Efield
              (Ederef (Etempvar _out (tptr (Tstruct __186 noattr)))
                (Tstruct __186 noattr)) _ptr (tptr tschar))
            (Etempvar _t'4 (tptr tschar))))
        (Ssequence
          (Ssequence
            (Sset _t'3
              (Efield (Evar _value (Tstruct __186 noattr)) _len tulong))
            (Sassign
              (Efield
                (Ederef (Etempvar _out (tptr (Tstruct __186 noattr)))
                  (Tstruct __186 noattr)) _len tulong)
              (Etempvar _t'3 tulong)))
          (Ssequence
            (Ssequence
              (Sset _t'2
                (Efield (Evar _value (Tstruct __186 noattr)) _capacity
                  tulong))
              (Sassign
                (Efield
                  (Ederef (Etempvar _out (tptr (Tstruct __186 noattr)))
                    (Tstruct __186 noattr)) _capacity tulong)
                (Etempvar _t'2 tulong)))
            (Sreturn None))))
      Sskip)))
|}.

Definition f_alloc_vec_drop_slice_cast := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_vector, (tptr (Tstruct __186 noattr))) ::
                (_out_slice,
                 (tptr (Tstruct _Eurydice_dst_ref_mut_5b_s noattr))) :: nil);
  fn_vars := ((_s0, (Tstruct _Eurydice_dst_ref_mut_5b_s noattr)) :: nil);
  fn_temps := ((_t'4, (tptr tschar)) :: (_t'3, tulong) ::
               (_t'2, (tptr (Tstruct _Error_s noattr))) :: (_t'1, tulong) ::
               nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'4
      (Efield
        (Ederef (Etempvar _vector (tptr (Tstruct __186 noattr)))
          (Tstruct __186 noattr)) _ptr (tptr tschar)))
    (Sassign
      (Efield (Evar _s0 (Tstruct _Eurydice_dst_ref_mut_5b_s noattr)) _ptr
        (tptr (Tstruct _Error_s noattr)))
      (Ecast (Etempvar _t'4 (tptr tschar)) (tptr (Tstruct _Error_s noattr)))))
  (Ssequence
    (Ssequence
      (Sset _t'3
        (Efield
          (Ederef (Etempvar _vector (tptr (Tstruct __186 noattr)))
            (Tstruct __186 noattr)) _len tulong))
      (Sassign
        (Efield (Evar _s0 (Tstruct _Eurydice_dst_ref_mut_5b_s noattr)) _meta
          tulong) (Etempvar _t'3 tulong)))
    (Ssequence
      (Ssequence
        (Sset _t'2
          (Efield (Evar _s0 (Tstruct _Eurydice_dst_ref_mut_5b_s noattr)) _ptr
            (tptr (Tstruct _Error_s noattr))))
        (Sassign
          (Efield
            (Ederef
              (Etempvar _out_slice (tptr (Tstruct _Eurydice_dst_ref_mut_5b_s noattr)))
              (Tstruct _Eurydice_dst_ref_mut_5b_s noattr)) _ptr
            (tptr (Tstruct _Error_s noattr)))
          (Etempvar _t'2 (tptr (Tstruct _Error_s noattr)))))
      (Ssequence
        (Sset _t'1
          (Efield (Evar _s0 (Tstruct _Eurydice_dst_ref_mut_5b_s noattr))
            _meta tulong))
        (Sassign
          (Efield
            (Ederef
              (Etempvar _out_slice (tptr (Tstruct _Eurydice_dst_ref_mut_5b_s noattr)))
              (Tstruct _Eurydice_dst_ref_mut_5b_s noattr)) _meta tulong)
          (Etempvar _t'1 tulong))))))
|}.

Definition composites : list composite_definition :=
(Composite __186 Struct
   (Member_plain _ptr (tptr tschar) :: Member_plain _len tulong ::
    Member_plain _capacity tulong :: nil)
   noattr ::
 Composite _Error_s Struct (Member_plain _code tulong :: nil) noattr ::
 Composite _Eurydice_dst_ref_mut_5b_s Struct
   (Member_plain _ptr (tptr (Tstruct _Error_s noattr)) ::
    Member_plain _meta tulong :: nil)
   noattr :: nil).

Definition global_definitions : list (ident * globdef Clight.fundef type) :=
((_Eurydice_vec_empty2, Gfun (Ctypes.Internal f_Eurydice_vec_empty2)) ::
 (_Eurydice_vec_move_empty2, Gfun (Ctypes.Internal f_Eurydice_vec_move_empty2)) ::
 (_alloc_vec_drop_slice_cast, Gfun (Ctypes.Internal f_alloc_vec_drop_slice_cast)) ::
 nil).

Definition public_idents : list ident :=
(_alloc_vec_drop_slice_cast :: _Eurydice_vec_move_empty2 ::
 _Eurydice_vec_empty2 :: nil).

Definition prog : Clight.program :=
  Clightdefs.mkprogram composites global_definitions public_idents _Eurydice_vec_empty2 Logic.I.

End ExactSentinelAST.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Local Notation t_vec := (Tstruct __186 noattr).
Local Notation t_Error := (Tstruct _Error_s noattr).
Local Notation t_slice := (Tstruct _Eurydice_dst_ref_mut_5b_s noattr).

(* Representation predicates: exact_mapsto for .ptr, standard Floyd field_at for
   len / capacity / meta. *)
Definition vec_rep (sh : share) (p v_ptr : val) (len cap : int64) : mpred :=
  !! field_compatible t_vec [] p &&
  (exact_mapsto sh Mptr v_ptr p *
   field_at sh t_vec [StructField _len] (Vlong len) p *
   field_at sh t_vec [StructField _capacity] (Vlong cap) p).

Definition slice_rep (sh : share) (p v_ptr : val) (meta : int64) : mpred :=
  !! field_compatible t_slice [] p &&
  (exact_mapsto sh Mptr v_ptr p *
   field_at sh t_slice [StructField _meta] (Vlong meta) p).

Lemma vec_ptr_field_at_mapsto_ : forall sh p,
  field_at sh t_vec [StructField _ptr] Vundef p =
  !! field_compatible t_vec [StructField _ptr] p && mapsto_ sh (tptr tschar) p.
Proof.
  intros sh p. apply pred_ext.
  - assert_PROP (field_compatible t_vec [StructField _ptr] p) by entailer!.
    unfold mapsto_. erewrite <- (mapsto_field_at sh t_vec [StructField _ptr] Vundef);
      try apply JMeq_refl; try reflexivity; eauto.
    rewrite field_compatible_field_address by auto. simpl.
    rewrite isptr_offset_val_zero by (destruct H; auto). entailer!.
  - Intros. unfold mapsto_. erewrite <- (mapsto_field_at sh t_vec [StructField _ptr] Vundef);
      try apply JMeq_refl; try reflexivity; eauto.
    rewrite field_compatible_field_address by auto. simpl.
    rewrite isptr_offset_val_zero by (destruct H; auto). entailer!.
Qed.

Lemma slice_ptr_field_at_mapsto_ : forall sh p,
  field_at sh t_slice [StructField _ptr] Vundef p =
  !! field_compatible t_slice [StructField _ptr] p && mapsto_ sh (tptr t_Error) p.
Proof.
  intros sh p. apply pred_ext.
  - assert_PROP (field_compatible t_slice [StructField _ptr] p) by entailer!.
    unfold mapsto_. erewrite <- (mapsto_field_at sh t_slice [StructField _ptr] Vundef);
      try apply JMeq_refl; try reflexivity; eauto.
    rewrite field_compatible_field_address by auto. simpl.
    rewrite isptr_offset_val_zero by (destruct H; auto). entailer!.
  - Intros. unfold mapsto_. erewrite <- (mapsto_field_at sh t_slice [StructField _ptr] Vundef);
      try apply JMeq_refl; try reflexivity; eauto.
    rewrite field_compatible_field_address by auto. simpl.
    rewrite isptr_offset_val_zero by (destruct H; auto). entailer!.
Qed.

Lemma vec_rep_to_data_at_ : forall sh p v_ptr len cap,
  readable_share sh ->
  vec_rep sh p v_ptr len cap |-- data_at_ sh t_vec p.
Proof.
  intros sh p v_ptr len cap RSH.
  unfold vec_rep. Intros.
  unfold_data_at (data_at_ sh t_vec p).
  rewrite vec_ptr_field_at_mapsto_.
  entailer!.
  eapply exact_mapsto_derives_mapsto_; eauto.
Qed.

Lemma slice_rep_vptr_to_typed : forall sh p b ofs meta,
  readable_share sh ->
  slice_rep sh p (Vptr b ofs) meta |--
  mapsto sh (tptr t_Error) p (Vptr b ofs) *
  field_at sh t_slice [StructField _meta] (Vlong meta) p.
Proof.
  intros sh p b ofs meta RSH.
  unfold slice_rep. Intros.
  apply sepcon_derives; [| apply derives_refl].
  eapply exact_mapsto_to_mapsto; eauto.
  - apply decode_encode_Mptr; exact I.
  - exact I.
Qed.

(* Helpers for direct CompCert Clight evaluation premises. *)
Lemma cenv_vec_lookup : forall ge,
  cenv_sub cenv_cs (genv_cenv ge) ->
  exists co, (genv_cenv ge) ! __186 = Some co /\
    Ctypes.field_offset (genv_cenv ge) _ptr (co_members co) = Errors.OK (0, Full) /\
    co_su co = Struct.
Proof.
  intros ge Hsub. specialize (Hsub __186).
  destruct (cenv_cs ! __186) as [co |] eqn:E; [| vm_compute in E; discriminate].
  exists co. rewrite Hsub. vm_compute in E. inv E. repeat split; reflexivity.
Qed.

Lemma cenv_slice_lookup : forall ge,
  cenv_sub cenv_cs (genv_cenv ge) ->
  exists co, (genv_cenv ge) ! _Eurydice_dst_ref_mut_5b_s = Some co /\
    Ctypes.field_offset (genv_cenv ge) _ptr (co_members co) = Errors.OK (0, Full) /\
    co_su co = Struct.
Proof.
  intros ge Hsub. specialize (Hsub _Eurydice_dst_ref_mut_5b_s).
  destruct (cenv_cs ! _Eurydice_dst_ref_mut_5b_s) as [co |] eqn:E; [| vm_compute in E; discriminate].
  exists co. rewrite Hsub. vm_compute in E. inv E. repeat split; reflexivity.
Qed.

Lemma eval_id_some : forall ge ve te id v,
  v <> Vundef ->
  eval_id id (construct_rho (filter_genv ge) ve te) = v ->
  PTree.get id te = Some v.
Proof.
  intros ge ve te id v Hne Hev.
  change (match PTree.get id te with Some v0 => v0 | None => Vundef end = v) in Hev.
  destruct (PTree.get id te) as [v0 |] eqn:E; [subst; reflexivity | symmetry in Hev; contradiction].
Qed.

Lemma lvar_denote_some : forall ge ve te id ty b ofs,
  lvar_denote id ty (Vptr b ofs) (construct_rho (filter_genv ge) ve te) ->
  PTree.get id ve = Some (b, ty) /\ ofs = Ptrofs.zero.
Proof.
  intros ge ve te id ty b ofs Hl.
  unfold lvar_denote in Hl.
  change (Map.get (ve_of (construct_rho (filter_genv ge) ve te)) id) with (PTree.get id ve) in Hl.
  destruct (PTree.get id ve) as [[b0 t0] |] eqn:E; [| contradiction].
  destruct Hl as [-> Heq]. inv Heq. split; reflexivity.
Qed.

Lemma eval_lvalue_deref_field : forall ge ve te m id t_st fid ft b ofs fofs co,
  PTree.get id te = Some (Vptr b ofs) ->
  (genv_cenv ge) ! t_st = Some co ->
  co_su co = Struct ->
  Ctypes.field_offset (genv_cenv ge) fid (co_members co) = Errors.OK (fofs, Full) ->
  Clight.eval_lvalue ge ve te m
    (Efield (Ederef (Etempvar id (tptr (Tstruct t_st noattr))) (Tstruct t_st noattr)) fid ft)
    b (Ptrofs.add ofs (Ptrofs.repr fofs)) Full.
Proof.
  intros ge ve te m id t_st fid ft b ofs fofs co Hte Hco Hsu Hfo.
  eapply Clight.eval_Efield_struct; [| reflexivity | exact Hco | exact Hfo].
  eapply Clight.eval_Elvalue.
  - eapply Clight.eval_Ederef. apply Clight.eval_Etempvar. exact Hte.
  - apply Clight.deref_loc_copy. reflexivity.
Qed.

Lemma eval_lvalue_var_field : forall ge ve te m id t_st fid ft b fofs co,
  PTree.get id ve = Some (b, Tstruct t_st noattr) ->
  (genv_cenv ge) ! t_st = Some co ->
  co_su co = Struct ->
  Ctypes.field_offset (genv_cenv ge) fid (co_members co) = Errors.OK (fofs, Full) ->
  Clight.eval_lvalue ge ve te m
    (Efield (Evar id (Tstruct t_st noattr)) fid ft)
    b (Ptrofs.add Ptrofs.zero (Ptrofs.repr fofs)) Full.
Proof.
  intros ge ve te m id t_st fid ft b fofs co Hve Hco Hsu Hfo.
  eapply Clight.eval_Efield_struct; [| reflexivity | exact Hco | exact Hfo].
  eapply Clight.eval_Elvalue.
  - apply Clight.eval_Evar_local. exact Hve.
  - apply Clight.deref_loc_copy. reflexivity.
Qed.

(* Specifications for all 3 functions *)
Definition expected_empty_cap (elem_sz : int64) : int64 :=
  if Int64.eq elem_sz Int64.zero then Int64.repr (-1) else Int64.zero.

Definition Eurydice_vec_empty2_spec : ident * funspec :=
  DECLARE _Eurydice_vec_empty2
  WITH sh : share, elem_sz : int64, elem_align : int64, out : val
  PRE [tulong, tulong, tptr t_vec]
    PROP (writable_share sh)
    PARAMS (Vlong elem_sz; Vlong elem_align; out)
    SEP (data_at_ sh t_vec out)
  POST [tvoid]
    PROP ()
    RETURN ()
    SEP (vec_rep sh out (Vlong elem_align) Int64.zero (expected_empty_cap elem_sz)).

Definition Eurydice_vec_move_empty2_spec : ident * funspec :=
  DECLARE _Eurydice_vec_move_empty2
  WITH sh : share, cap : int64, elem_sz : int64, elem_align : int64, out : val
  PRE [tulong, tulong, tulong, tptr t_vec]
    PROP (writable_share sh; Int64.eq elem_sz Int64.zero = true \/ Int64.eq cap Int64.zero = true)
    PARAMS (Vlong cap; Vlong elem_sz; Vlong elem_align; out)
    SEP (data_at_ sh t_vec out)
  POST [tvoid]
    PROP ()
    RETURN ()
    SEP (vec_rep sh out (Vlong elem_align) Int64.zero (expected_empty_cap elem_sz)).

Definition alloc_vec_drop_slice_cast_spec : ident * funspec :=
  DECLARE _alloc_vec_drop_slice_cast
  WITH sh_v : share, sh_o : share, vec_p : val, out_p : val, v_ptr : val, len : int64, cap : int64
  PRE [tptr t_vec, tptr t_slice]
    PROP (readable_share sh_v; writable_share sh_o; is_pointer_or_integer v_ptr)
    PARAMS (vec_p; out_p)
    SEP (vec_rep sh_v vec_p v_ptr len cap; data_at_ sh_o t_slice out_p)
  POST [tvoid]
    PROP ()
    RETURN ()
    SEP (vec_rep sh_v vec_p v_ptr len cap; slice_rep sh_o out_p v_ptr len).

Definition Gprog : funspecs :=
  [Eurydice_vec_empty2_spec; Eurydice_vec_move_empty2_spec; alloc_vec_drop_slice_cast_spec].

Local Ltac exact_pre_tac :=
  unfold PROPx, LOCALx, SEPx, local, lift1; intro rho; simpl;
  unfold locald_denote in *; unfold_lift; simpl;
  normalize; repeat match goal with H : _ /\ _ |- _ => destruct H end;
  apply andp_right;
  [apply prop_right; repeat split; try congruence; auto
  | eapply derives_trans; [| apply now_later]; unfold field_at_; cancel].

Local Ltac exact_store_post_tac :=
  unfold PROPx, LOCALx, SEPx, local, lift1; intro rho; simpl;
  unfold locald_denote in *; unfold_lift; simpl;
  normalize; repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat (apply andp_right; [apply prop_right; repeat split; try congruence; try discriminate; auto |]);
  unfold field_at_; cancel.

Local Ltac exact_load_pre_tac :=
  unfold PROPx, LOCALx, SEPx, local, lift1; intro rho; simpl;
  unfold locald_denote in *; unfold_lift; simpl;
  normalize; repeat match goal with H : _ /\ _ |- _ => destruct H end;
  apply andp_right;
  [apply prop_right; repeat split; try congruence; auto
  | eapply derives_trans; [| apply now_later]; apply andp_right;
    [apply prop_right; repeat split; try congruence; auto | unfold field_at_; cancel]].

Local Ltac exact_load_post_tac :=
  unfold PROPx, LOCALx, SEPx, local, lift1, subst; intro rho; simpl;
  unfold locald_denote in *; unfold_lift; simpl;
  Intros old; simpl in *;
  repeat rewrite eval_id_other in * by discriminate;
  normalize; repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat (apply andp_right; [apply prop_right; repeat split; try congruence; try discriminate; auto |]);
  unfold field_at_; cancel.

(* (a) Eurydice_vec_empty2: verified under UNMODIFIED semax_body / func_tycontext! *)
Lemma body_Eurydice_vec_empty2 :
  semax_body Vprog Gprog f_Eurydice_vec_empty2 Eurydice_vec_empty2_spec.
Proof.
  start_function.
  assert_PROP (field_compatible t_vec [] out) as Hfc by entailer!.
  assert (Hptr : isptr out) by (destruct Hfc; auto).
  destruct out as [| | | | | b ofs]; try contradiction.
  unfold_data_at (data_at_ sh t_vec (Vptr b ofs)).
  rewrite vec_ptr_field_at_mapsto_. Intros.
  (* Step 1: out->ptr = (char-ptr)(uintptr_t)element_alignment; *)
  eapply (@semax_seq' Espec CompSpecs) with (P' :=
    PROP ()
    LOCAL (temp _element_size (Vlong elem_sz);
           temp _element_alignment (Vlong elem_align);
           temp _out (Vptr b ofs))
    SEP (exact_mapsto sh Mptr (Vlong elem_align) (Vptr b ofs);
         field_at_ sh t_vec [StructField _len] (Vptr b ofs);
         field_at_ sh t_vec [StructField _capacity] (Vptr b ofs))).
  - eapply semax_pre_post';
      [| | eapply semax_store_exact_sem with
             (sh := sh) (ch := Mptr)
             (B := fun rho =>
                eval_id _element_size rho = Vlong elem_sz /\
                eval_id _element_alignment rho = Vlong elem_align /\
                eval_id _out rho = Vptr b ofs)
             (v := fun _ => Vlong elem_align)
             (p := fun _ => Vptr b ofs)
             (P := fun _ =>
                field_at_ sh t_vec [StructField _len] (Vptr b ofs) *
                field_at_ sh t_vec [StructField _capacity] (Vptr b ofs))].
    + exact_pre_tac.
    + exact_store_post_tac.
    + apply writable_writable0; exact SH.
    + reflexivity.
    + reflexivity.
    + intros ge ve te m rho Hsub Hrho TC [Hsz [Hal Hout]].
      subst rho.
      destruct (cenv_vec_lookup ge Hsub) as [co [Hco [Hptr_o Hsu]]].
      apply eval_id_some in Hout; [| discriminate].
      apply eval_id_some in Hal; [| discriminate].
      exists b, ofs, (Vlong elem_align).
      split; [reflexivity | split; [| split; [| reflexivity]]].
      * rewrite <- (Ptrofs.add_zero ofs).
        eapply eval_lvalue_deref_field; eauto.
      * eapply Clight.eval_Ecast with (v1 := Vlong elem_align); [| reflexivity].
        eapply Clight.eval_Ecast with (v1 := Vlong elem_align);
          [apply Clight.eval_Etempvar; exact Hal | reflexivity].
  - (* Steps 2-4: ordinary Floyd forward for len, if, capacity! *)
    abbreviate_semax.
    forward.
    forward_if (PROP ()
      LOCAL (temp _out (Vptr b ofs);
             temp _t'1 (Vlong (expected_empty_cap elem_sz)))
      SEP (exact_mapsto sh Mptr (Vlong elem_align) (Vptr b ofs);
           field_at sh t_vec [StructField _len] (Vlong Int64.zero) (Vptr b ofs);
           field_at_ sh t_vec [StructField _capacity] (Vptr b ofs))).
    + forward. unfold expected_empty_cap.
      destruct (Int64.eq elem_sz Int64.zero) eqn:E;
        [entailer! | pose proof (Int64.eq_spec elem_sz Int64.zero); rewrite E in *;
         change (Int64.repr 0) with Int64.zero in *; exfalso; congruence].
    + forward. unfold expected_empty_cap.
      destruct (Int64.eq elem_sz Int64.zero) eqn:E;
        [apply Int64.same_if_eq in E; change (Int64.repr 0) with Int64.zero in *; exfalso; congruence
        | entailer!].
    + forward. unfold vec_rep. entailer!.
Qed.

(* Explicit instantiation corollaries for Vlong 8 (Vec<Error>) and Vlong 1 (Vec<u8>). *)
Corollary empty2_Vlong8_and_Vlong1 :
  forall sh elem_sz out,
    writable_share sh ->
    (vec_rep sh out (Vlong (Int64.repr 8)) Int64.zero (expected_empty_cap elem_sz) |--
     data_at_ sh t_vec out) /\
    (vec_rep sh out (Vlong (Int64.repr 1)) Int64.zero (expected_empty_cap elem_sz) |--
     data_at_ sh t_vec out).
Proof.
  intros sh elem_sz out WS.
  split; apply vec_rep_to_data_at_; apply writable_readable_share; exact WS.
Qed.

(* (b) Eurydice_vec_move_empty2: opt-in fn_temps widening on _t'4 only! *)
Definition w_move (id : ident) : bool := eqb_ident id _t'4.

Lemma body_Eurydice_vec_move_empty2 :
  semax_body_widen w_move Vprog Gprog f_Eurydice_vec_move_empty2 Eurydice_vec_move_empty2_spec.
Proof.
  apply semax_body_widen_intro.
  start_function.
  rename v_value into val_p.
  assert_PROP (field_compatible t_vec [] out /\ field_compatible t_vec [] val_p)
    as Hfc by entailer!.
  destruct Hfc as [Hfc_out Hfc_val].
  assert (Hptr_out : isptr out) by (destruct Hfc_out; auto).
  assert (Hptr_val : isptr val_p) by (destruct Hfc_val; auto).
  destruct out as [| | | | | bo ofso]; try contradiction.
  destruct val_p as [| | | | | bv ofsv]; try contradiction.
  (* Step 1: real Scall Eurydice_vec_empty2(element_size, element_alignment, &value) *)
  forward_call (Tsh, elem_sz, elem_align, Vptr bv ofsv).
  (* Step 2: if (element_size == 0) _t'1 = 1 else _t'1 = (capacity == 0) *)
  forward_if (PROP ()
    LOCAL (lvar _value t_vec (Vptr bv ofsv);
           temp _out (Vptr bo ofso);
           temp _t'1 (Vint Int.one))
    SEP (vec_rep Tsh (Vptr bv ofsv) (Vlong elem_align) Int64.zero (expected_empty_cap elem_sz);
         data_at_ sh t_vec (Vptr bo ofso))).
  - forward. entailer!.
  - forward.
    destruct H as [Hsz | Hcap];
      [apply Int64.same_if_eq in Hsz; change (Int64.repr 0) with Int64.zero in *; exfalso; congruence |].
    apply Int64.same_if_eq in Hcap; subst cap.
    entailer!.
  - (* Step 3: if (_t'1) { out->ptr = value.ptr; out->len = value.len; out->capacity = value.capacity; return; } *)
    forward_if (PROP (False) LOCAL () SEP ()).
    + (* Taken branch *)
      unfold vec_rep. Intros.
      unfold_data_at (data_at_ sh t_vec (Vptr bo ofso)).
      rewrite vec_ptr_field_at_mapsto_. Intros.
      (* 3a-3b: _t'4 = value.ptr; out->ptr = _t'4; *)
      eapply semax_seq' with (P' :=
        PROP ()
        LOCAL (lvar _value t_vec (Vptr bv ofsv);
               temp _out (Vptr bo ofso))
        SEP (exact_mapsto Tsh Mptr (Vlong elem_align) (Vptr bv ofsv);
             @field_at CompSpecs Tsh t_vec [StructField _len] (Vlong Int64.zero) (Vptr bv ofsv);
             @field_at CompSpecs Tsh t_vec [StructField _capacity] (Vlong (expected_empty_cap elem_sz)) (Vptr bv ofsv);
             exact_mapsto sh Mptr (Vlong elem_align) (Vptr bo ofso);
             field_at_ sh t_vec [StructField _len] (Vptr bo ofso);
             field_at_ sh t_vec [StructField _capacity] (Vptr bo ofso))).
      { eapply semax_seq' with (P' :=
          PROP ()
          LOCAL (lvar _value t_vec (Vptr bv ofsv);
                 temp _out (Vptr bo ofso);
                 temp _t'4 (Vlong elem_align))
          SEP (exact_mapsto Tsh Mptr (Vlong elem_align) (Vptr bv ofsv);
               @field_at CompSpecs Tsh t_vec [StructField _len] (Vlong Int64.zero) (Vptr bv ofsv);
               @field_at CompSpecs Tsh t_vec [StructField _capacity] (Vlong (expected_empty_cap elem_sz)) (Vptr bv ofsv);
               mapsto_ sh (tptr tschar) (Vptr bo ofso);
               field_at_ sh t_vec [StructField _len] (Vptr bo ofso);
               field_at_ sh t_vec [StructField _capacity] (Vptr bo ofso))).
        - eapply semax_pre_post';
            [| | eapply semax_load_exact_sem with
                   (sh := Tsh) (ch := Mptr) (tcast := None)
                   (B := fun rho =>
                      lvar_denote _value t_vec (Vptr bv ofsv) rho /\
                      eval_id _out rho = Vptr bo ofso)
                   (p := fun _ => Vptr bv ofsv)
                   (v := Vlong elem_align) (vres := Vlong elem_align)
                   (P := fun rho =>
                      !! (lvar_denote _value t_vec (Vptr bv ofsv) rho /\
                          eval_id _out rho = Vptr bo ofso) &&
                      (exact_mapsto Tsh Mptr (Vlong elem_align) (Vptr bv ofsv) *
                       @field_at CompSpecs Tsh t_vec [StructField _len] (Vlong Int64.zero) (Vptr bv ofsv) *
                       @field_at CompSpecs Tsh t_vec [StructField _capacity] (Vlong (expected_empty_cap elem_sz)) (Vptr bv ofsv) *
                       mapsto_ sh (tptr tschar) (Vptr bo ofso) *
                       field_at_ sh t_vec [StructField _len] (Vptr bo ofso) *
                       field_at_ sh t_vec [StructField _capacity] (Vptr bo ofso)))].
          + exact_load_pre_tac.
          + exact_load_post_tac.
          + reflexivity.
          + apply readable_share_top.
          + reflexivity.
          + reflexivity.
          + apply decode_encode_Mptr; simpl; auto.
          + simpl; auto.
          + intros ge ve te m rho Hsub Hrho TC [Hval _].
            subst rho.
            destruct (cenv_vec_lookup ge Hsub) as [co [Hco [Hptr_o Hsu]]].
            destruct (lvar_denote_some _ _ _ _ _ _ _ Hval) as [Hve ->].
            exists bv, Ptrofs.zero.
            split; [reflexivity | split; [| reflexivity]].
            rewrite <- (Ptrofs.add_zero Ptrofs.zero).
            eapply eval_lvalue_var_field; eauto.
          + intro rho. entailer!.
        - (* 3b: out->ptr = _t'4; via semax_store_exact_sem *)
          eapply semax_pre_post';
            [| | eapply semax_store_exact_sem with
                   (sh := sh) (ch := Mptr)
                   (B := fun rho =>
                      lvar_denote _value t_vec (Vptr bv ofsv) rho /\
                      eval_id _out rho = Vptr bo ofso /\
                      eval_id _t'4 rho = Vlong elem_align)
                   (v := fun _ => Vlong elem_align)
                   (p := fun _ => Vptr bo ofso)
                   (P := fun _ =>
                      exact_mapsto Tsh Mptr (Vlong elem_align) (Vptr bv ofsv) *
                      @field_at CompSpecs Tsh t_vec [StructField _len] (Vlong Int64.zero) (Vptr bv ofsv) *
                      @field_at CompSpecs Tsh t_vec [StructField _capacity] (Vlong (expected_empty_cap elem_sz)) (Vptr bv ofsv) *
                      field_at_ sh t_vec [StructField _len] (Vptr bo ofso) *
                      field_at_ sh t_vec [StructField _capacity] (Vptr bo ofso))].
          + exact_pre_tac.
          + exact_store_post_tac.
          + apply writable_writable0; exact SH.
          + reflexivity.
          + reflexivity.
          + intros ge ve te m rho Hsub Hrho TC [_ [Hout Ht4]].
            subst rho.
            destruct (cenv_vec_lookup ge Hsub) as [co [Hco [Hptr_o Hsu]]].
            apply eval_id_some in Hout; [| discriminate].
            apply eval_id_some in Ht4; [| discriminate].
            exists bo, ofso, (Vlong elem_align).
            split; [reflexivity | split; [| split; [apply Clight.eval_Etempvar; exact Ht4 | reflexivity]]].
            rewrite <- (Ptrofs.add_zero ofso).
            eapply eval_lvalue_deref_field; eauto. }
      (* 3c: out->len = value.len; out->capacity = value.capacity; return; *)
      abbreviate_semax.
      forward. forward. forward. forward. forward.
      unfold vec_rep. entailer!.
      unfold_data_at (data_at_ Tsh t_vec (Vptr bv ofsv)).
      rewrite vec_ptr_field_at_mapsto_.
      entailer!.
      eapply exact_mapsto_derives_mapsto_; eauto.
    + exfalso; apply Int.one_not_zero; exact H0.
    + (* Unreachable after taken branch *)
      Intros. contradiction.
Qed.

(* (c) alloc_vec_drop_slice_cast: polymorphic over Vlong 8, Vlong 1, and Vptr! *)
Definition w_cast (id : ident) : bool :=
  orb (eqb_ident id _t'4) (eqb_ident id _t'2).

Lemma body_alloc_vec_drop_slice_cast :
  semax_body_widen w_cast Vprog Gprog f_alloc_vec_drop_slice_cast alloc_vec_drop_slice_cast_spec.
Proof.
  apply semax_body_widen_intro.
  start_function.
  rename v_s0 into s0_p.
  unfold vec_rep. Intros.
  assert_PROP (field_compatible t_slice [] out_p /\ field_compatible t_slice [] s0_p)
    as Hfc by entailer!.
  destruct Hfc as [Hfc_o Hfc_s0].
  assert (Hpv : isptr vec_p) by (destruct H0; auto).
  assert (Hpo : isptr out_p) by (destruct Hfc_o; auto).
  assert (Hps : isptr s0_p) by (destruct Hfc_s0; auto).
  destruct vec_p as [| | | | | bv ofsv]; try contradiction.
  destruct out_p as [| | | | | bo ofso]; try contradiction.
  destruct s0_p as [| | | | | bs ofss]; try contradiction.
  unfold_data_at (data_at_ Tsh t_slice (Vptr bs ofss)).
  unfold_data_at (data_at_ sh_o t_slice (Vptr bo ofso)).
  rewrite !slice_ptr_field_at_mapsto_. Intros.
  assert (Hv_ne : v_ptr <> Vundef)
    by (destruct v_ptr; simpl in H; try contradiction; discriminate).
  (* Block 1: _t'4 = vector->ptr; s0.ptr = (Error-ptr)_t'4; *)
  eapply semax_seq' with (P' :=
    PROP ()
    LOCAL (lvar _s0 t_slice (Vptr bs ofss);
           temp _vector (Vptr bv ofsv);
           temp _out_slice (Vptr bo ofso))
    SEP (exact_mapsto Tsh Mptr v_ptr (Vptr bs ofss);
         field_at_ Tsh t_slice [StructField _meta] (Vptr bs ofss);
         exact_mapsto sh_v Mptr v_ptr (Vptr bv ofsv);
         @field_at CompSpecs sh_v t_vec [StructField _len] (Vlong len) (Vptr bv ofsv);
         @field_at CompSpecs sh_v t_vec [StructField _capacity] (Vlong cap) (Vptr bv ofsv);
         mapsto_ sh_o (tptr t_Error) (Vptr bo ofso);
         field_at_ sh_o t_slice [StructField _meta] (Vptr bo ofso))).
  { eapply semax_seq' with (P' :=
      PROP ()
      LOCAL (lvar _s0 t_slice (Vptr bs ofss);
             temp _vector (Vptr bv ofsv);
             temp _out_slice (Vptr bo ofso);
             temp _t'4 v_ptr)
      SEP (mapsto_ Tsh (tptr t_Error) (Vptr bs ofss);
           field_at_ Tsh t_slice [StructField _meta] (Vptr bs ofss);
           exact_mapsto sh_v Mptr v_ptr (Vptr bv ofsv);
           @field_at CompSpecs sh_v t_vec [StructField _len] (Vlong len) (Vptr bv ofsv);
           @field_at CompSpecs sh_v t_vec [StructField _capacity] (Vlong cap) (Vptr bv ofsv);
           mapsto_ sh_o (tptr t_Error) (Vptr bo ofso);
           field_at_ sh_o t_slice [StructField _meta] (Vptr bo ofso))).
    - eapply semax_pre_post';
        [| | eapply semax_load_exact_sem with
               (sh := sh_v) (ch := Mptr) (tcast := None)
               (B := fun rho =>
                  lvar_denote _s0 t_slice (Vptr bs ofss) rho /\
                  eval_id _vector rho = Vptr bv ofsv /\
                  eval_id _out_slice rho = Vptr bo ofso)
               (p := fun _ => Vptr bv ofsv) (v := v_ptr) (vres := v_ptr)
               (P := fun rho =>
                  !! (lvar_denote _s0 t_slice (Vptr bs ofss) rho /\
                      eval_id _vector rho = Vptr bv ofsv /\
                      eval_id _out_slice rho = Vptr bo ofso) &&
                  (mapsto_ Tsh (tptr t_Error) (Vptr bs ofss) *
                   field_at_ Tsh t_slice [StructField _meta] (Vptr bs ofss) *
                   exact_mapsto sh_v Mptr v_ptr (Vptr bv ofsv) *
                   @field_at CompSpecs sh_v t_vec [StructField _len] (Vlong len) (Vptr bv ofsv) *
                   @field_at CompSpecs sh_v t_vec [StructField _capacity] (Vlong cap) (Vptr bv ofsv) *
                   mapsto_ sh_o (tptr t_Error) (Vptr bo ofso) *
                   field_at_ sh_o t_slice [StructField _meta] (Vptr bo ofso)))].
      + exact_load_pre_tac.
      + exact_load_post_tac.
      + reflexivity.
      + exact SH.
      + reflexivity.
      + reflexivity.
      + apply decode_encode_Mptr; exact H.
      + exact H.
      + intros ge ve te m rho Hsub Hrho TC [_ [Hvec _]].
        subst rho.
        destruct (cenv_vec_lookup ge Hsub) as [co [Hco [Hptr_o Hsu]]].
        apply eval_id_some in Hvec; [| discriminate].
        exists bv, ofsv. split; [reflexivity | split; [| reflexivity]].
        rewrite <- (Ptrofs.add_zero ofsv).
        eapply eval_lvalue_deref_field; eauto.
      + intro rho. entailer!.
    - eapply semax_pre_post';
        [| | eapply semax_store_exact_sem with
               (sh := Tsh) (ch := Mptr)
               (B := fun rho =>
                  lvar_denote _s0 t_slice (Vptr bs ofss) rho /\
                  eval_id _vector rho = Vptr bv ofsv /\
                  eval_id _out_slice rho = Vptr bo ofso /\
                  eval_id _t'4 rho = v_ptr)
               (v := fun _ => v_ptr) (p := fun _ => Vptr bs ofss)
               (P := fun _ =>
                  field_at_ Tsh t_slice [StructField _meta] (Vptr bs ofss) *
                  exact_mapsto sh_v Mptr v_ptr (Vptr bv ofsv) *
                  @field_at CompSpecs sh_v t_vec [StructField _len] (Vlong len) (Vptr bv ofsv) *
                  @field_at CompSpecs sh_v t_vec [StructField _capacity] (Vlong cap) (Vptr bv ofsv) *
                  mapsto_ sh_o (tptr t_Error) (Vptr bo ofso) *
                  field_at_ sh_o t_slice [StructField _meta] (Vptr bo ofso))].
      + exact_pre_tac.
      + exact_store_post_tac.
      + apply writable_writable0, writable_share_top.
      + reflexivity.
      + reflexivity.
      + intros ge ve te m rho Hsub Hrho TC [Hs0 [_ [_ Ht4]]].
        subst rho.
        destruct (cenv_slice_lookup ge Hsub) as [co [Hco [Hptr_o Hsu]]].
        destruct (lvar_denote_some _ _ _ _ _ _ _ Hs0) as [Hve ->].
        apply eval_id_some in Ht4; [| exact Hv_ne].
        exists bs, Ptrofs.zero, v_ptr.
        split; [reflexivity | split; [| split]].
        * rewrite <- (Ptrofs.add_zero Ptrofs.zero).
          eapply eval_lvalue_var_field; eauto.
        * eapply Clight.eval_Ecast with (v1 := v_ptr);
            [apply Clight.eval_Etempvar; exact Ht4 |].
          destruct v_ptr; simpl in H; try contradiction; reflexivity.
        * destruct v_ptr; simpl in H; try contradiction; reflexivity. }
  (* Block 2: _t'3 = vector->len; s0.meta = _t'3; (ordinary Floyd forward!) *)
  abbreviate_semax.
  forward. forward.
  (* Block 3: _t'2 = s0.ptr; out_slice->ptr = _t'2; *)
  eapply semax_seq' with (P' :=
    PROP ()
    LOCAL (lvar _s0 t_slice (Vptr bs ofss);
           temp _vector (Vptr bv ofsv);
           temp _out_slice (Vptr bo ofso))
    SEP (exact_mapsto sh_o Mptr v_ptr (Vptr bo ofso);
         field_at_ sh_o t_slice [StructField _meta] (Vptr bo ofso);
         exact_mapsto Tsh Mptr v_ptr (Vptr bs ofss);
         @field_at CompSpecs Tsh t_slice [StructField _meta] (Vlong len) (Vptr bs ofss);
         exact_mapsto sh_v Mptr v_ptr (Vptr bv ofsv);
         @field_at CompSpecs sh_v t_vec [StructField _len] (Vlong len) (Vptr bv ofsv);
         @field_at CompSpecs sh_v t_vec [StructField _capacity] (Vlong cap) (Vptr bv ofsv))).
  { eapply semax_seq' with (P' :=
      PROP ()
      LOCAL (lvar _s0 t_slice (Vptr bs ofss);
             temp _vector (Vptr bv ofsv);
             temp _out_slice (Vptr bo ofso);
             temp _t'2 v_ptr)
      SEP (mapsto_ sh_o (tptr t_Error) (Vptr bo ofso);
           field_at_ sh_o t_slice [StructField _meta] (Vptr bo ofso);
           exact_mapsto Tsh Mptr v_ptr (Vptr bs ofss);
           @field_at CompSpecs Tsh t_slice [StructField _meta] (Vlong len) (Vptr bs ofss);
           exact_mapsto sh_v Mptr v_ptr (Vptr bv ofsv);
           @field_at CompSpecs sh_v t_vec [StructField _len] (Vlong len) (Vptr bv ofsv);
           @field_at CompSpecs sh_v t_vec [StructField _capacity] (Vlong cap) (Vptr bv ofsv))).
    - eapply semax_pre_post';
        [| | eapply semax_load_exact_sem with
               (sh := Tsh) (ch := Mptr) (tcast := None)
               (B := fun rho =>
                  lvar_denote _s0 t_slice (Vptr bs ofss) rho /\
                  eval_id _vector rho = Vptr bv ofsv /\
                  eval_id _out_slice rho = Vptr bo ofso)
               (p := fun _ => Vptr bs ofss) (v := v_ptr) (vres := v_ptr)
               (P := fun rho =>
                  !! (lvar_denote _s0 t_slice (Vptr bs ofss) rho /\
                      eval_id _vector rho = Vptr bv ofsv /\
                      eval_id _out_slice rho = Vptr bo ofso) &&
                  (mapsto_ sh_o (tptr t_Error) (Vptr bo ofso) *
                   field_at_ sh_o t_slice [StructField _meta] (Vptr bo ofso) *
                   exact_mapsto Tsh Mptr v_ptr (Vptr bs ofss) *
                   @field_at CompSpecs Tsh t_slice [StructField _meta] (Vlong len) (Vptr bs ofss) *
                   exact_mapsto sh_v Mptr v_ptr (Vptr bv ofsv) *
                   @field_at CompSpecs sh_v t_vec [StructField _len] (Vlong len) (Vptr bv ofsv) *
                   @field_at CompSpecs sh_v t_vec [StructField _capacity] (Vlong cap) (Vptr bv ofsv)))].
      + exact_load_pre_tac.
      + exact_load_post_tac.
      + reflexivity.
      + apply readable_share_top.
      + reflexivity.
      + reflexivity.
      + apply decode_encode_Mptr; exact H.
      + exact H.
      + intros ge ve te m rho Hsub Hrho TC [Hs0 _].
        subst rho.
        destruct (cenv_slice_lookup ge Hsub) as [co [Hco [Hptr_o Hsu]]].
        destruct (lvar_denote_some _ _ _ _ _ _ _ Hs0) as [Hve ->].
        exists bs, Ptrofs.zero. split; [reflexivity | split; [| reflexivity]].
        rewrite <- (Ptrofs.add_zero Ptrofs.zero).
        eapply eval_lvalue_var_field; eauto.
      + intro rho. entailer!.
    - eapply semax_pre_post';
        [| | eapply semax_store_exact_sem with
               (sh := sh_o) (ch := Mptr)
               (B := fun rho =>
                  lvar_denote _s0 t_slice (Vptr bs ofss) rho /\
                  eval_id _vector rho = Vptr bv ofsv /\
                  eval_id _out_slice rho = Vptr bo ofso /\
                  eval_id _t'2 rho = v_ptr)
               (v := fun _ => v_ptr) (p := fun _ => Vptr bo ofso)
               (P := fun _ =>
                  field_at_ sh_o t_slice [StructField _meta] (Vptr bo ofso) *
                  exact_mapsto Tsh Mptr v_ptr (Vptr bs ofss) *
                  @field_at CompSpecs Tsh t_slice [StructField _meta] (Vlong len) (Vptr bs ofss) *
                  exact_mapsto sh_v Mptr v_ptr (Vptr bv ofsv) *
                  @field_at CompSpecs sh_v t_vec [StructField _len] (Vlong len) (Vptr bv ofsv) *
                  @field_at CompSpecs sh_v t_vec [StructField _capacity] (Vlong cap) (Vptr bv ofsv))].
      + exact_pre_tac.
      + exact_store_post_tac.
      + apply writable_writable0; exact SH0.
      + reflexivity.
      + reflexivity.
      + intros ge ve te m rho Hsub Hrho TC [_ [_ [Hout Ht2]]].
        subst rho.
        destruct (cenv_slice_lookup ge Hsub) as [co [Hco [Hptr_o Hsu]]].
        apply eval_id_some in Hout; [| discriminate].
        apply eval_id_some in Ht2; [| exact Hv_ne].
        exists bo, ofso, v_ptr.
        split; [reflexivity | split; [| split; [apply Clight.eval_Etempvar; exact Ht2 |]]].
        * rewrite <- (Ptrofs.add_zero ofso).
          eapply eval_lvalue_deref_field; eauto.
        * destruct v_ptr; simpl in H; try contradiction; reflexivity. }
  (* Block 4: _t'1 = s0.meta; out_slice->meta = _t'1; and restore s0 stackframe *)
  abbreviate_semax.
  forward. forward.
  entailer!.
  unfold vec_rep, slice_rep. entailer!.
  unfold_data_at (data_at_ Tsh t_slice (Vptr bs ofss)).
  rewrite slice_ptr_field_at_mapsto_.
  entailer!.
  eapply exact_mapsto_derives_mapsto_; eauto.
Qed.

(* Polymorphic corollaries for Vlong 8, Vlong 1, and Vptr recovering typed mapsto. *)
Corollary drop_slice_cast_Vlong8_ok :
  is_pointer_or_integer (Vlong (Int64.repr 8)).
Proof. exact I. Qed.

Corollary drop_slice_cast_Vlong1_ok :
  is_pointer_or_integer (Vlong (Int64.repr 1)).
Proof. exact I. Qed.

Corollary drop_slice_cast_Vptr_typed : forall sh p b ofs meta,
  readable_share sh ->
  slice_rep sh p (Vptr b ofs) meta |--
  mapsto sh (tptr t_Error) p (Vptr b ofs) *
  field_at sh t_slice [StructField _meta] (Vlong meta) p.
Proof. exact slice_rep_vptr_to_typed. Qed.

(* (d) Full semax_func chaining all 3 functions via semax_func_cons + semax_func_cons_widen! *)
Lemma prog_semax_func :
  @semax_func NullExtension.Espec Vprog Gprog CompSpecs
    (Genv.globalenv prog) (prog_funct prog) Gprog.
Proof.
  unfold prog_funct, Gprog. simpl.
  (* 1. Eurydice_vec_empty2 via standard semax_func_cons *)
  eapply semax_func_cons.
  - reflexivity.
  - repeat constructor.
  - repeat constructor; simpl; computable.
  - reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - exact body_Eurydice_vec_empty2.
  - (* 2. Eurydice_vec_move_empty2 via semax_func_cons_widen *)
    eapply semax_func_cons_widen with (w := w_move).
    + reflexivity.
    + repeat constructor.
    + repeat constructor; simpl; computable.
    + reflexivity.
    + vm_compute; reflexivity.
    + vm_compute; reflexivity.
    + exact body_Eurydice_vec_move_empty2.
    + (* 3. alloc_vec_drop_slice_cast via semax_func_cons_widen *)
      eapply semax_func_cons_widen with (w := w_cast).
      * reflexivity.
      * repeat constructor.
      * repeat constructor; simpl; computable.
      * reflexivity.
      * vm_compute; reflexivity.
      * vm_compute; reflexivity.
      * exact body_alloc_vec_drop_slice_cast.
      * apply semax_func_nil.
Qed.
