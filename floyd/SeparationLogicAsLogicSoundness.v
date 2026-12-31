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
Require Import VST.floyd.FusionExact VST.floyd.FusionExactSem VST.floyd.FusionCopy.
Local Open Scope logic.
Require Import VST.veric.ghost_PCM.

Import Clight expr2 LiftNotation.
Import VST.msl.seplog.
Local Open Scope logic.

Require Import VST.veric.Clight_core.

Module Type FUSION_BACKWARD.
  Declare Module CSHL_Def : CLIGHT_SEPARATION_HOARE_LOGIC_DEF.
  Parameter semax_store_exact_backward :
    forall {CS : compspecs} {Espec : OracleKind} Delta e1 e2 P,
    @CSHL_Def.semax CS Espec Delta (exact_store_pre Delta e1 e2 P)
      (Sassign e1 e2) (normal_ret_assert P).
  Parameter semax_copy_backward :
    forall {CS : compspecs} {Espec : OracleKind} Delta e1 e2 P,
    @CSHL_Def.semax CS Espec Delta (copy_pre CS Delta e1 e2 P)
      (Sassign e1 e2) (normal_ret_assert P).
  Parameter semax_switch_arg :
    forall {CS : compspecs} {Espec : OracleKind} Delta (Q : environ -> mpred) a sl R,
    is_int_type (typeof a) = true \/ is_long_type (typeof a) = true ->
    (forall rho, Q rho |-- tc_expr Delta a rho) ->
    (forall v n, Cop.sem_switch_arg v (typeof a) = Some n ->
      @CSHL_Def.semax CS Espec Delta (local (`eq (eval_expr a) `(v)) && Q)
        (seq_of_labeled_statement (select_switch n sl)) (switch_ret_assert R)) ->
    @CSHL_Def.semax CS Espec Delta Q (Sswitch a sl) R.
End FUSION_BACKWARD.

Module VericFusionBackward <: FUSION_BACKWARD with Module CSHL_Def := VericDef.
Module CSHL_Def := VericDef.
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

Lemma semax_copy_backward :
  forall {CS : compspecs} {Espec : OracleKind} Delta e1 e2 P,
  @CSHL_Def.semax CS Espec Delta (copy_pre CS Delta e1 e2 P)
    (Sassign e1 e2) (normal_ret_assert P).
Proof.
  intros. unfold copy_pre.
  do 2 (apply VericMinimumSeparationLogic.semax_extract_exists; intro).
  apply semax_extract_prop; intros [CS0 [D0 [U [V W]]]].
  eapply semax_post' with (R' := (x0 * (x0 -* P))%logic);
    [apply andp_left2, modus_ponens_wand |].
  pose proof (@semax_lemmas.semax_frame CS Espec Delta x (Sassign e1 e2)
    (normal_ret_assert x0) (x0 -* P)) as F.
  rewrite Clight_seplog.frame_normal in F. apply F.
  - intros [ge ve te] te' A. assert (te = te') as <-; [|reflexivity].
    apply Map.ext; intro i. destruct (A i); [contradiction | assumption].
  - eapply semax.semax_cssub; [exact U |].
    eapply semax_lemmas.semax_Delta_subsumption; [exact V |].
    destruct W; eapply semax_conseq.semax_pre;
      [| eapply semax_store_by_copy | | eapply semax_self_copy]; eauto; intro rho;
      first [apply predicates_hered.andp_left2; exact (predicates_hered.derives_refl _)
            | match goal with H : forall _, seplog.derives _ _ |- _ => destruct (H rho) as [D]; exact D end].
Qed.

Definition semax_switch_arg := @semax_switch.semax_switch_arg.
End VericFusionBackward.

Module DeepEmbeddedSoundness
       (Def: CLIGHT_SEPARATION_HOARE_LOGIC_DEF)
       (MinimumLogic: MINIMUM_CLIGHT_SEPARATION_HOARE_LOGIC with Module CSHL_Def := Def)
        (Sound: SEPARATION_HOARE_LOGIC_SOUNDNESS with Module CSHL_Def := Def)
        (Fusion: FUSION_BACKWARD with Module CSHL_Def := Def)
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
    apply Fusion.semax_switch_arg; auto.
  + apply CallB.semax_call_backward.
  + apply MinimumLogic.semax_return.
  + apply Sset.semax_set_ptr_compare_load_cast_load_backward.
  + apply semax_orp; [apply semax_orp |].
    - apply Sassign.semax_store_store_union_hack_backward.
    - apply Fusion.semax_store_exact_backward.
    - apply Fusion.semax_copy_backward.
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

Theorem semax_func_sound: forall Espec Vspec Gspec CS ge ids fs,
  @DeepEmbedded.DeepEmbeddedDef.semax_func Espec Vspec Gspec CS ge ids fs ->
  @Def.semax_func Espec Vspec Gspec CS ge ids fs.
Proof.
  intros.
  induction H.
  + apply MinimumLogic.semax_func_nil.
  + eapply MinimumLogic.semax_func_cons; eauto.
    apply semax_body_sound; auto.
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

Parameter semax_copy_step :
  forall {CS : compspecs} {Espec : OracleKind} Delta e1 e2 X Y,
  copy_step CS Delta e1 e2 X Y ->
  @CSHL_Def.semax CS Espec Delta X (Sassign e1 e2) (normal_ret_assert Y).

Parameter semax_switch_long :
  forall {CS : compspecs} {Espec : OracleKind} Delta (Q : environ -> mpred) a sl R,
  is_long_type (typeof a) = true ->
  (forall rho, Q rho |-- tc_expr Delta a rho) ->
  (forall n, @CSHL_Def.semax CS Espec Delta (local (`eq (eval_expr a) `(Vlong n)) && Q)
     (seq_of_labeled_statement (select_switch (Int64.unsigned n) sl)) (switch_ret_assert R)) ->
  @CSHL_Def.semax CS Espec Delta Q (Sswitch a sl) R.
End FUSION_MAIN_THEOREM_STATEMENT.

Module MainTheorem: FUSION_MAIN_THEOREM_STATEMENT.

Module DeepEmbedded := DeepEmbedded (VericDef) (VericMinimumSeparationLogic).

Import DeepEmbedded.

Module CSHL_Def := DeepEmbeddedDef.

Module CSHL_Defs := DeepEmbeddedDefs.

Module CSHL_MinimumLogic := DeepEmbeddedMinimumSeparationLogic.

Module CSHL_PracticalLogic := DeepEmbeddedPracticalLogic.

Module CSHL_Sound := DeepEmbeddedSoundness (VericDef) (VericMinimumSeparationLogic) (VericSound) (VericFusionBackward).

Definition semax_store_exact := @DeepEmbedded.semax_store_exact.
Definition semax_copy_step := @DeepEmbedded.semax_copy_step.
Definition semax_switch_long := @DeepEmbedded.semax_switch_long.

End MainTheorem.
