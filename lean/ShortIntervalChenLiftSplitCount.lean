/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenLiftSplitSum

/-! Count distinct exceptional products. This estimate does not pay for
the multiplicity of d in the cofactor i. -/
namespace ChenLift
open Finset ArithmeticFunction
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

def properSet (N i : ℕ) : Finset ℕ :=
  (Ioc 0 (N/i)).filter (fun z=>IsPrimePow z ∧ ¬z.Prime)

def bad (N W : ℕ) : Finset ℕ := (Ioc 0 N).filter (exceptional W)

theorem mem_bad {N W d p : ℕ} (hd : 0<d) (hp : 0<p) (hn : p*d≤N)
    (he : powerError W d p ≠ 0) : p*d∈bad N W :=
  mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hd,hn⟩,power_exceptional hd he⟩

lemma count_weight (N i : ℕ) :
    (properSet N i).card * Real.log 2 ≤ properLoad N i := by
  rw [←nsmul_eq_mul,←sum_const]
  refine (sum_le_sum (g:=fun z=>vonMangoldt z) ?_).trans ?_
  · intro z hz
    obtain ⟨q,j,hq,hj,he⟩ := (isPrimePow_nat_iff z).mp (mem_filter.mp hz).2.1
    rw [←he,vonMangoldt_apply_pow hj.ne',vonMangoldt_apply_prime hq]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hq.two_le)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩

lemma bad_union (N W : ℕ) :
    bad N W ⊆ (Ioc 0 W).biUnion (fun i => (properSet N i).image (fun z=>i*z)) := by
  intro n hn
  obtain ⟨hn,i,q,j,hi,hq,hj,he⟩ := mem_filter.mp hn
  refine mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨q^j,?_,he.symm⟩⟩
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hq.pos _,?_⟩,
    (isPrimePow_nat_iff _).mpr ⟨q,j,hq,by omega,rfl⟩,Nat.Prime.not_prime_pow hj⟩
  rw [Nat.le_div_iff_mul_le (mem_Ioc.mp hi).1,Nat.mul_comm,←he]
  exact (mem_Ioc.mp hn).2

theorem bad_count {N : ℕ} (hn : 2≤N) (W : ℕ) :
    (bad N W).card * Real.log 2 ≤ 4*Real.sqrt ((N:ℝ)*W)*Real.log N := by
  have hh : (bad N W).card ≤ ∑ i∈Ioc 0 W,(properSet N i).card :=
    ((card_le_card (bad_union N W)).trans card_biUnion_le).trans
      (sum_le_sum fun _ _ => card_image_le)
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hh)
    (Real.log_nonneg (show (1:ℝ)≤2 by norm_num))
  rw [Nat.cast_sum,sum_mul] at ht
  exact ht.trans ((sum_le_sum (fun i _=>count_weight N i)).trans (properLoad_sum hn W))

#print axioms mem_bad
#print axioms bad_count
end
end ChenLift
