(* Regression clients for whole-object assignment and 64-bit switch.
   The Clight functions are written directly, as clightgen would emit them. *)
Require Import VST.floyd.proofauto VST.floyd.FusionStore.
Local Open Scope Z_scope.

Definition _S : ident := 1%positive.
Definition _U : ident := 2%positive.
Definition _TU : ident := 9%positive.
Definition _x : ident := 3%positive.
Definition _y : ident := 4%positive.
Definition _d : ident := 5%positive.
Definition _s : ident := 6%positive.
Definition _n : ident := 7%positive.
Definition _f : ident := 8%positive.

Definition tS := Tstruct _S noattr.
Definition tU := Tunion _U noattr.
Definition tTU := Tstruct _TU noattr.

Definition composites : list composite_definition :=
  Composite _S Struct (Member_plain _x tint :: Member_plain _y tlong :: nil) noattr ::
  Composite _U Union (Member_plain _x tint :: Member_plain _y tlong :: nil) noattr ::
  Composite _TU Struct (Member_plain _x tuchar :: Member_plain _y tU :: nil) noattr :: nil.

Definition prog : Clight.program := Clightdefs.mkprogram composites nil nil _f Logic.I.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.

(* void f(T *d, T *s) { *d = *s; return; } *)
Definition copy_fn t := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (_d, tptr t) :: (_s, tptr t) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := Ssequence
    (Sassign (Ederef (Etempvar _d (tptr t)) t) (Ederef (Etempvar _s (tptr t)) t))
    (Sreturn None) |}.

(* int f(unsigned long n) { switch (n) { case 0: return 2; case 0x100000000: return 1;
                                         default: return 0; } } *)
Definition ret i := Sreturn (Some (Econst_int (Int.repr i) tint)).
Definition switch_fn := {|
  fn_return := tint; fn_callconv := cc_default;
  fn_params := (_n, tulong) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := Sswitch (Etempvar _n tulong)
    (LScons (Some 0) (ret 2) (LScons (Some 4294967296) (ret 1) (LScons None (ret 0) LSnil))) |}.

Notation ptr b := (Vptr b Ptrofs.zero).

Definition copy_spec t : ident * funspec :=
 DECLARE _f
 WITH sb : block, db : block, v : reptype t
 PRE [tptr t, tptr t]
   PROP (sb <> db) PARAMS (ptr db; ptr sb)
   SEP (data_at_ Tsh t (ptr db); data_at Tsh t v (ptr sb))
 POST [tvoid]
   EX xs : list memval,
   PROP (Zlength xs = sizeof t) RETURN ()
   SEP (memory_block Tsh (sizeof t) (ptr db) && memvals_at Tsh xs (ptr db);
        data_at Tsh t v (ptr sb) && memvals_at Tsh xs (ptr sb)).

Definition self_spec : ident * funspec :=
 DECLARE _f
 WITH b : block, v : reptype tS
 PRE [tptr tS, tptr tS]
   PROP () PARAMS (ptr b; ptr b) SEP (data_at Tsh tS v (ptr b))
 POST [tvoid]
   PROP () RETURN () SEP (data_at Tsh tS v (ptr b)).

Definition switch_spec : ident * funspec :=
 DECLARE _f
 WITH x : int64
 PRE [tulong] PROP () PARAMS (Vlong x) SEP ()
 POST [tint] PROP ()
   RETURN (Vint (Int.repr (if zeq (Int64.unsigned x) 4294967296 then 1
                           else if zeq (Int64.unsigned x) 0 then 2 else 0)))
   SEP ().

Ltac copy_body :=
  start_function;
  lazymatch goal with |- context [data_at_ Tsh ?t ?d] =>
  lazymatch goal with |- context [data_at Tsh t ?v ?s] =>
  apply semax_seq' with (EX xs : list memval, PROP (Zlength xs = sizeof t) LOCAL ()
    SEP (memory_block Tsh (sizeof t) d && memvals_at Tsh xs d;
         data_at Tsh t v s && memvals_at Tsh xs s));
  [ eapply semax_pre; [| eapply semax_post_flipped'; [apply semax_copy_step;
      apply copy_separate with (src := liftx (data_at Tsh t v s)) (sr := Tsh) (dw := Tsh) |]]
  | lazymatch goal with |- semax _ _ ?M _ => unfold M, abbreviate end;
    let xs := fresh in Intros xs; forward; Exists xs; entailer! ]
  end end;
  try reflexivity; try (rewrite Ptrofs.unsigned_zero; apply Z.divide_0_r);
  [ apply andp_right; [unfold copy_conditions; entailer! |
      apply andp_left2; go_lowerx; unfold_lift; sep_apply data_at__memory_block_cancel; cancel; apply derives_refl]
  | left; assumption | apply readable_share_top | apply writable_share_top
  | intro; apply data_at_memory_block
  | apply andp_left2; unfold copy_result; go_lowerx; let xs := fresh in Intros xs; Exists xs; entailer! ].

Lemma body_struct : semax_body nil nil (copy_fn tS) (copy_spec tS).
Proof. copy_body. Qed.

Lemma body_union : semax_body nil nil (copy_fn tU) (copy_spec tU).
Proof. copy_body. Qed.

Lemma body_tagged_union : semax_body nil nil (copy_fn tTU) (copy_spec tTU).
Proof. copy_body. Qed.

Lemma body_self : semax_body nil nil (copy_fn tS) self_spec.
Proof.
  start_function.
  apply semax_seq' with (PROP () LOCAL () SEP (data_at Tsh tS v (ptr b)));
    [| unfold MORE_COMMANDS, abbreviate; forward].
  eapply semax_pre; [| apply semax_copy_step;
    apply copy_same with (t := tS) (b := b) (i := Ptrofs.zero) (sh := Tsh)
      (P := PROP () LOCAL () SEP (data_at Tsh tS v (ptr b)))];
    try reflexivity; try (rewrite Ptrofs.unsigned_zero; apply Z.divide_0_r).
  - apply andp_right; [unfold copy_conditions |]; entailer!.
  - apply writable_share_top.
  - intro rho; eapply derives_trans; [| apply (data_at_memory_block Tsh tS v)].
    unfold PROPx, LOCALx, SEPx, local, lift1; simpl; normalize.
Qed.

Lemma body_switch : semax_body nil nil switch_fn switch_spec.
Proof.
  start_function.
  assert (TC : ENTAIL Delta, PROP () LOCAL (temp _n (Vlong x)) SEP () |--
               tc_expr Delta (Etempvar _n tulong)) by entailer!.
  eapply semax_pre; [apply derives_refl |].
  apply semax_switch_long; [reflexivity | exact TC |].
  intro n. eapply semax_pre with (PROP (n = x) LOCAL () SEP ()).
  { go_lowerx. unfold_lift in *. entailer!. intuition congruence. }
  Intros. subst n.
  unfold select_switch; cbn [select_switch_case select_switch_default].
  destruct (zeq 0 (Int64.unsigned x));
    [| destruct (zeq 4294967296 (Int64.unsigned x))];
    cbv iota beta; cbn [seq_of_labeled_statement]; unfold ret;
    forward; entailer!; repeat if_tac; first [reflexivity | lia].
Qed.
