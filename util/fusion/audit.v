Require VST.floyd.FusionStore.
Set Printing Width 1000000.

(* Exact stores and the existing soundness checks. *)
Print Assumptions VST.floyd.SeparationLogicAsLogicSoundness.MainTheorem.semax_store_exact.
Print Assumptions VST.floyd.FusionStore.semax_store_exact_nth_ram.
Print Assumptions VST.floyd.FusionExactSem.semax_store_exact.
Print Assumptions VST.floyd.SeparationLogicAsLogicSoundness.VericExactStore.semax_store_exact_backward.
Print Assumptions VST.floyd.SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound.

(* Public views and memval lemmas from doc/fusion.md, including those not
   used by the regression examples. *)
Print Assumptions VST.floyd.FusionViews64.exact_Mint64_has_low32_mapsto_le.
Print Assumptions VST.floyd.FusionViews64.exact_Mint64_has_high32_mapsto_le.
Print Assumptions VST.floyd.FusionViews64.exact_Mint64_has_mapsto.
Print Assumptions VST.floyd.FusionViews64.exact_Mint64_has_full_mapsto_frame.
Print Assumptions VST.floyd.FusionViews64.exact_Mint64_split32_le.
Print Assumptions VST.floyd.FusionViews64.exact_Mint32_has_mapsto.
Print Assumptions VST.floyd.FusionViews64.encode_val_Mint64_Vlong_split_le.
Print Assumptions VST.floyd.FusionMemvals.memvals_at_app.
Print Assumptions VST.floyd.FusionMemvals.memvals_at_prefix.
Print Assumptions VST.floyd.FusionMemvals.exact_mapsto_memvals.
