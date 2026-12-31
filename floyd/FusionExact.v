Require Import VST.veric.SeparationLogic.
Require Import compcert.common.Memdata.

Import Clight expr2.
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

Definition address_memvals_at
    (sh : share) (bl : list memval) (a : address) : mpred :=
  predicates_hered.allp
    (res_predicates.jam
      (adr_range_dec a (Zlength bl))
      (fun loc =>
        res_predicates.yesat compcert_rmaps.RML.R.NoneP
          (compcert_rmaps.VAL
            (nth (Z.to_nat (snd loc - snd a)) bl Undef)) sh loc)
      res_predicates.noat).

Definition memvals_at (sh : share) (bl : list memval) (p : val) : mpred :=
  match p with
  | Vptr b ofs => address_memvals_at sh bl (b, Ptrofs.unsigned ofs)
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
