(* The Floyd -> Veric boundary.  veric/tcb.v checks the next step, from
   Veric's semax_prog to Clight safety.  Check the instantiated theorem,
   so this includes the proofs of all cases of the embedded logic. *)
Require VST.floyd.SeparationLogicAsLogicSoundness.

Set Printing Width 1000000.
Set Printing Depth 1000000.
Print Assumptions VST.floyd.SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound.
