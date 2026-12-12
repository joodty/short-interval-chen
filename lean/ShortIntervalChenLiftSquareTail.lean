/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaProgression

/-! Count square-divisible integers in a translated window. The main term
uses only the length, with one unit of endpoint error per square divisor. -/

namespace ChenLift
open Finset
open scoped Classical
set_option maxHeartbeats 850000

variable {N B D L R : ℕ}

lemma square_reciprocal (hb : 0<B) (hd : B≤D) :
    (∑ r∈Ioc B D,1/(r:ℝ)^2) ≤ 1/(B:ℝ) - 1/(D:ℝ) := by
  induction D with
  | zero => omega
  | succ D ih =>
    by_cases h : B≤D
    · have hp : (0:ℝ)<D := Nat.cast_pos.mpr (hb.trans_le h)
      have hx : 1/((D+1:ℕ):ℝ)^2 ≤ 1/(D:ℝ) - 1/((D+1:ℕ):ℝ) := by
        push_cast
        field_simp
        linarith
      rw [sum_Ioc_succ_top h]
      exact (add_le_add (ih h) hx).trans_eq (by ring)
    · have he : B=D+1 := by omega
      subst B
      simp

lemma square_tail_one (hl : L≤R) {r : ℕ} (hr : 0<r) :
    (((Ioc L R).filter (fun n => r^2∣n)).card:ℝ) ≤ ((R-L:ℕ):ℝ)*(1/(r:ℝ)^2)+1 := by
  have ht := (abs_le.mp (ChenNovaTypeI.count_err L R 0 (r^2) (pow_pos hr 2) hl)).2
  simp only [Nat.add_zero,Nat.cast_pow] at ht
  rw [mul_one_div,add_comm]
  exact sub_le_iff_le_add.mp ht

theorem square_tail_aux (hb : 0<B) (D L R : ℕ) :
    (∑ r∈Ioc B D, (((Ioc L R).filter (fun n => r^2∣n)).card:ℝ)) ≤
      ((R-L:ℕ):ℝ)/B + (D-B:ℕ) := by
  by_cases hd : B≤D
  · by_cases hl : L≤R
    · apply (sum_le_sum (fun r hr=>square_tail_one hl (hb.trans (mem_Ioc.mp hr).1))).trans
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
      apply add_le_add_left
      rw [←mul_one_div]
      exact mul_le_mul_of_nonneg_left
        ((square_reciprocal hb hd).trans (sub_le_self _ (by positivity))) (by positivity)
    · simp only [Ioc_eq_empty_of_le (le_of_not_ge hl),filter_empty,card_empty,Nat.cast_zero,
        sum_const_zero]
      positivity
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hd),sum_empty]
    positivity

theorem square_tail (hb : 0<B) :
    (∑ r∈Ioc B (Nat.sqrt N), (((Ioc L R).filter (fun n => r^2∣n)).card:ℝ)) ≤
      ((R-L:ℕ):ℝ)/B + (Nat.sqrt N:ℝ) := by
  exact (square_tail_aux hb (Nat.sqrt N) L R).trans
    (add_le_add le_rfl (Nat.cast_le.mpr (Nat.sub_le ..)))

#print axioms square_tail_aux
#print axioms square_tail
end ChenLift
