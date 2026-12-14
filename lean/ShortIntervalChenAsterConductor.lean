/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Count pairs of frequencies by the reduced denominator of their difference.
The numerator of a difference of frequencies in [0,1) lies strictly between
the negative and the positive denominator. -/
namespace ChenAster
open Finset
open scoped Classical

private lemma conductor_num {r : ℚ} (h : -1 < r ∧ r < 1) :
    -(r.den : ℤ) < r.num ∧ r.num < (r.den : ℤ) := by
  have hp : 0 < (r.den : ℚ) := by exact_mod_cast r.den_pos
  rw [← Rat.num_div_den r, lt_div_iff₀ hp, div_lt_iff₀ hp, neg_one_mul, one_mul] at h
  exact_mod_cast h

private lemma conductor_box (B : ℕ) :
    ((range B).sigma (fun n => Icc (-(n : ℤ)) (n : ℤ))).card = B^2 := by
  rw [card_sigma]
  induction B with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih, Int.card_Icc]
    have h : ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2*b+1 := by omega
    rw [h]
    ring

variable {α : Type*} {ν : α → ℚ} {I : Finset α} {v : α}

/-- There are at most B² neighbors with small difference denominator, including
the zero difference if the vertex occurs among its own neighbors. -/
theorem conductor_count (hν : Set.InjOn ν I)
    (hI : ∀ w ∈ I, 0 ≤ ν w ∧ ν w < 1) (hv : 0 ≤ ν v ∧ ν v < 1) (B : ℕ) :
    (I.filter (fun w => (ν v - ν w).den ≤ B)).card ≤ B^2 := by
  let f : α → Σ _ : ℕ, ℤ := fun w => ⟨(ν v - ν w).den - 1, (ν v - ν w).num⟩
  rw [← conductor_box]
  apply card_le_card_of_injOn f
  · intro w hw
    obtain ⟨hw, hd⟩ := mem_filter.mp hw
    obtain ⟨ha,hb⟩ := hI w hw
    have h := conductor_num (r := ν v - ν w) (by constructor <;> linarith [hv.1,hv.2])
    have hp := (ν v - ν w).den_pos
    apply mem_sigma.mpr
    simp only [f, mem_range, mem_Icc]
    omega
  · intro w hw z hz he
    have hd : (ν v - ν w).den - 1 = (ν v - ν z).den - 1 := congrArg Sigma.fst he
    have hn : (ν v - ν w).num = (ν v - ν z).num :=
      congrArg (fun x : Σ _ : ℕ, ℤ => x.2) he
    apply hν (mem_filter.mp hw).1 (mem_filter.mp hz).1
    have hp := (ν v - ν w).den_pos
    have hq := (ν v - ν z).den_pos
    exact sub_right_inj.mp (Rat.ext hn (by omega))

/-- Sum a uniform bound C over the exceptional neighbors and the better
bound c over all other neighbors. The correlation may be complex valued. -/
theorem conductor_sum {E : Type*} [SeminormedAddCommGroup E] (f : α → E)
    (hν : Set.InjOn ν I) (hI : ∀ w ∈ I, 0 ≤ ν w ∧ ν w < 1)
    (hv : 0 ≤ ν v ∧ ν v < 1) {B K : ℕ} (hK : I.card ≤ K)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hbig : ∀ w ∈ I, ‖f w‖ ≤ C)
    (hsmall : ∀ w ∈ I, B < (ν v - ν w).den → ‖f w‖ ≤ c) :
    ∑ w ∈ I, ‖f w‖ ≤ (B : ℝ)^2*C + K*c := by
  have hcount := conductor_count hν hI hv B
  calc
    _ ≤ ∑ w ∈ I, ((if (ν v - ν w).den ≤ B then C else 0) + c) := by
      apply sum_le_sum
      intro w hw
      split
      · exact (hbig w hw).trans (le_add_of_nonneg_right hc)
      · rename_i hn
        simpa using hsmall w hw (lt_of_not_ge hn)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hC
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hc

#print axioms conductor_count
#print axioms conductor_sum
end ChenAster
