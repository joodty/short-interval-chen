/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchRecipAnyRows

/-! A common rectangular grid of three factors. The physical window
is retained as an indicator, so columns can be transposed exactly. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenNovaVaughan ChenAqUnit ChenAtlasV
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1400000
noncomputable section

lemma grid_row (L R : ℕ) {i : ℕ} (hi : 0 < i) (f : ℕ→ℝ) :
    (∑ j∈Ioc (L/i) (R/i), f j) = ∑ j∈Ioc 0 R, if i*j∈Ioc L R then f j else 0 := by
  rw [←sum_filter,row_filter L R hi]

theorem grid3 (L R : ℕ) (F : ℕ→ℕ→ℕ→ℝ) :
    (∑ i∈Ioc 0 R,∑ j∈Ioc (L/i) (R/i),
      ∑ x∈i.divisorsAntidiagonal,F x.1 x.2 j) =
    ∑ d∈Ioc 0 R, ∑ b∈Ioc 0 R, ∑ j∈Ioc 0 R,
      if d*b*j∈Ioc L R then F d b j else 0 := by
  let G (d b : ℕ) := ∑ j∈Ioc 0 R, if d*b*j∈Ioc L R then F d b j else 0
  calc
    _ = ∑ i∈Ioc 0 R, ∑ x∈i.divisorsAntidiagonal, G x.1 x.2 := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      unfold G
      rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
      exact grid_row L R (mem_Ioc.mp hi).1 _
    _ = _ := by
      rw [unpair 0 R G]
      apply sum_congr rfl
      intro d hd
      rw [grid_row 0 R (mem_Ioc.mp hd).1]
      apply sum_congr rfl
      intro b hb
      by_cases h : d*b∈Ioc 0 R
      · rw [ite_eq_left h]
      rw [ite_eq_right h]
      symm
      apply sum_eq_zero
      intro j hj
      apply ite_eq_right
      intro ht
      exact h (mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp hd).1 (mem_Ioc.mp hb).1,
        (Nat.le_mul_of_pos_right _ (mem_Ioc.mp hj).1).trans (mem_Ioc.mp ht).2⟩)

theorem beta_antidiagonal {W : ℕ} (hw : 1 ≤ W) (i : ℕ) :
    beta W i = -(∑ x∈i.divisorsAntidiagonal, if x.1 ≤ W ∧ W < i then (μ x.1:ℝ) else 0) := by
  by_cases hi : i ≤ W
  · rw [beta_zero hi]
    simp [not_lt.mpr hi]
  have hi' : W < i := lt_of_not_ge hi
  have h1 : i≠1 := by omega
  rw [beta,long,sub_mul,coe_moebius_mul_coe_zeta]
  change (1:ArithmeticFunction ℝ) i -
    (short W (μ:ArithmeticFunction ℝ)*(ζ:ArithmeticFunction ℝ)) i = _
  rw [one_apply_ne h1,zero_sub,ArithmeticFunction.mul_apply]
  congr 1
  apply sum_congr rfl
  intro x hx
  have hx' := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
  rw [short_apply,natCoe_apply,zeta_apply_ne hx'.ne',Nat.cast_one,mul_one,intCoe_apply]
  simp only [hi',and_true]

theorem alpha_antidiagonal {W i : ℕ} (hi : i ≤ W) :
    alpha W W i = ∑ x∈i.divisorsAntidiagonal,(μ x.1:ℝ)*vonMangoldt x.2 := by
  rw [alpha,ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro x hx
  have hi' := Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hx).2
  have ha := Nat.le_of_dvd hi' (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx))
  have hb := Nat.le_of_dvd hi' (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx))
  rw [short_apply,short_apply,ite_eq_left (ha.trans hi),ite_eq_left (hb.trans hi),intCoe_apply]

lemma long_one : long 1 vonMangoldt = vonMangoldt := by
  ext n
  rw [long_apply]
  split
  · rfl
  · rename_i h
    have hn : n ≤ 1 := by omega
    interval_cases n <;> simp

#print axioms grid3
#print axioms beta_antidiagonal
#print axioms alpha_antidiagonal
#print axioms long_one
end
end ChenAqRecip
