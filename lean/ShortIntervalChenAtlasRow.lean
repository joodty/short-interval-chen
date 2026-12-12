/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasUnit

namespace ChenAtlasV
open Filter Finset Real ChenNovaTypeI ChenNovaVaughan ChenAqUnit
open scoped Classical Topology
set_option maxHeartbeats 800000

theorem uniform_row (L R N a q : ℕ) (hq : 0<q) (hc : q.Coprime N)
    (hl : L≤R) (he : a*R≤N) :
    |∑ b∈Ioc L R, row N q (a*b)| ≤ 2 := by
  let W := ((R-L:ℕ):ℝ)
  let t := W*(if q.Coprime a then 1/(q:ℝ) else 0)
  let S := (Ioc L R).filter (fun b => q∣N-a*b)
  let M := ∑ b∈Ioc L R, if (a*b).Coprime q then (1:ℝ)/q.totient else 0
  have ht : |(S.card:ℝ)-t| ≤ 1 := progression_err N a q L R hq hc hl he
  have hm : |M-t| ≤ 1 := by
    by_cases ha : q.Coprime a
    · have ha' : a.Coprime q := ha.symm
      have heq : M = ∑ b∈Ioc L R, if b.Coprime q then (1:ℝ)/q.totient else 0 := by
        apply sum_congr rfl
        intro b _
        by_cases hb : b.Coprime q
        · rw [ite_eq_left (ha'.mul_left hb),ite_eq_left hb]
        · rw [ite_eq_right (fun h => hb (Nat.coprime_mul_iff_left.mp h).2),ite_eq_right hb]
      unfold t W
      rw [heq,ite_eq_left ha,mul_one_div]
      exact unit_mean L R q hq hl
    · have ha' : ¬a.Coprime q := fun h => ha h.symm
      simp [M,t,Nat.coprime_mul_iff_left,ha',ha]
  have hh : (∑ b∈Ioc L R,row N q (a*b)) = (S.card:ℝ)-M := by
    unfold row
    rw [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [hh,abs_le]
  rw [abs_le] at ht hm
  constructor <;> linarith

noncomputable def typeIIq (N A H U V q : ℕ) :=
  box (A+H/4) (A+H/2) U ((A+H/2)/(V+1)) V (beta U)
    ArithmeticFunction.vonMangoldt (row N q)

theorem local_vaughan {N A H U V q : ℕ} (hend : A+H≤N) (hq : 0<q) (hc : q.Coprime N)
    (hv : 1≤V) (hvl : V≤A+H/4) :
    |vm N A H q - typeIIq N A H U V q| ≤ 2*Real.log N*U*V := by
  let L := A+H/4
  let R := A+H/2
  have hr : R ≤ N := by unfold R; omega
  have hl : L≤R := by unfold L R; omega
  have h (i : ℕ) (_ : i∈Ioc 0 (min (U*V) R)) (t : ℕ) (_ : L/i≤t) (ht : t≤R/i) :
      |∑ b∈Ioc t (R/i),row N q (i*b)| ≤ 2 :=
    uniform_row _ _ _ _ _ hq hc ht ((Nat.mul_div_le R i).trans hr)
  apply (typeI_reduction L R U V (row N q) (fun _ => 2) hl hv hvl h).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  have hlr : Real.log R ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast (show 0<R by omega)) (by exact_mod_cast hr)
  have hlo := Real.log_natCast_nonneg N
  have hu : ((min (U*V) R:ℕ):ℝ)≤U*V := by exact_mod_cast min_le_left (U*V) R
  exact (mul_le_mul hlr (mul_le_mul_of_nonneg_right hu (by norm_num))
    (by positivity) hlo).trans_eq (by ring)

#print axioms local_vaughan
end ChenAtlasV
