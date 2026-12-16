(* The Floyd -> Veric boundary.  veric/tcb.v checks the next step, from
   Veric's semax_prog to Clight safety.  Check the instantiated theorem,
   so this includes the proofs of all cases of the embedded logic. *)
Require VST.floyd.SeparationLogicAsLogicSoundness.

(* State the bridge independently of the implementation's inferred type.
   The premise is the public Floyd judgment exported by floyd/base.v. *)
Theorem Floyd_sound :
  forall (Espec : VST.veric.juicy_extspec.OracleKind)
         (CS : VST.veric.compspecs.compspecs)
         (prog : compcert.cfrontend.Clight.program)
         (z : @VST.veric.juicy_extspec.OK_ty Espec)
         (V : VST.veric.mpred.varspecs) (G : VST.veric.mpred.funspecs),
    @VST.floyd.SeparationLogicAsLogicSoundness.MainTheorem.CSHL_MinimumLogic.CSHL_Defs.semax_prog
      Espec CS prog z V G ->
    @VST.veric.semax_prog.semax_prog Espec CS prog z V G.
Proof.
  exact (@VST.floyd.SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound).
Qed.

Print Assumptions Floyd_sound.
