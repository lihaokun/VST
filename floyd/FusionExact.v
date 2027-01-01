Require Import VST.veric.SeparationLogic.
Require Import compcert.common.Memdata.
Require Import compcert.cfrontend.Cop.

Import Clight expr2 LiftNotation.
Local Open Scope Z.
Local Open Scope logic.

Definition exact_address_mapsto
    (sh : share) (ch : memory_chunk) (v : val) (a : address) : mpred :=
  !! (align_chunk ch | snd a) &&
  res_predicates.address_mapsto_old ch v sh a.

Definition exact_mapsto
    (sh : share) (ch : memory_chunk) (v p : val) : mpred :=
  match p with
  | Vptr b ofs => exact_address_mapsto sh ch v (b, Ptrofs.unsigned ofs)
  | _ => FF
  end.

Definition exact_store_pre {CS : compspecs} (Delta : tycontext)
    (e1 e2 : expr) (P : environ -> mpred) : environ -> mpred :=
  EX sh : share, EX ch : memory_chunk,
  !! (writable_share sh /\ access_mode (typeof e1) = By_value ch) &&
  |> (tc_lvalue Delta e1 && tc_expr Delta (Ecast e2 (typeof e1)) &&
    ((fun rho => mapsto_ sh (typeof e1) (eval_lvalue e1 rho)) *
     ((fun rho => exact_mapsto sh ch
       (force_val (sem_cast (typeof e2) (typeof e1) (eval_expr e2 rho)))
       (eval_lvalue e1 rho)) -* P))).

Definition exact_store_sem_eval {CS : compspecs} (Delta : tycontext)
    (e1 e2 : expr) (B : environ -> Prop) (v p : environ -> val) : Prop :=
  forall ge ve te m rho,
    cenv_sub cenv_cs (genv_cenv ge) ->
    rho = construct_rho (filter_genv ge) ve te ->
    typecheck_environ Delta rho ->
    B rho ->
    exists b ofs v2,
      p rho = Vptr b ofs /\
      Clight.eval_lvalue ge ve te m e1 b ofs Full /\
      Clight.eval_expr ge ve te m e2 v2 /\
      Cop.sem_cast v2 (typeof e2) (typeof e1) m = Some (v rho).

Definition exact_store_sem_pre {CS : compspecs} (Delta : tycontext)
    (e1 e2 : expr) (P : environ -> mpred) : environ -> mpred :=
  EX sh : share, EX ch : memory_chunk,
  EX B : environ -> Prop, EX v : environ -> val, EX p : environ -> val,
  !! (writable0_share sh /\
      access_mode (typeof e1) = By_value ch /\
      type_is_volatile (typeof e1) = false /\
      exact_store_sem_eval Delta e1 e2 B v p) &&
  (local B &&
    |> ((fun rho => mapsto_ sh (typeof e1) (p rho)) *
        ((fun rho => !! B rho && exact_mapsto sh ch (v rho) (p rho)) -* P))).

Definition exact_load_sem_eval {CS : compspecs} (Delta : tycontext)
    (e1 : expr) (tcast : option type) (B : environ -> Prop)
    (p : environ -> val) (v vres : val) : Prop :=
  forall ge ve te m rho,
    cenv_sub cenv_cs (genv_cenv ge) ->
    rho = construct_rho (filter_genv ge) ve te ->
    typecheck_environ Delta rho ->
    B rho ->
    exists b ofs,
      p rho = Vptr b ofs /\
      Clight.eval_lvalue ge ve te m e1 b ofs Full /\
      match tcast with
      | None => vres = v
      | Some t => Cop.sem_cast v (typeof e1) t m = Some vres
      end.

Definition exact_load_sem_pre {CS : compspecs} (Delta : tycontext)
    (id : ident) (e : expr) (P : environ -> mpred) : environ -> mpred :=
  EX sh : share, EX ch : memory_chunk, EX e1 : expr, EX tcast : option type,
  EX B : environ -> Prop, EX p : environ -> val, EX v : val, EX vres : val,
  !! (e = match tcast with None => e1 | Some t => Ecast e1 t end /\
      typeof_temp Delta id = Some int_or_ptr_type /\
      readable_share sh /\
      access_mode (typeof e1) = By_value ch /\
      type_is_volatile (typeof e1) = false /\
      decode_val ch (encode_val ch v) = v /\
      is_pointer_or_integer vres /\
      exact_load_sem_eval Delta e1 tcast B p v vres) &&
  (local B &&
    |> ((fun rho => exact_mapsto sh ch v (p rho) * TT) &&
        subst id (`vres) P)).
