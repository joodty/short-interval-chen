/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
A sixth-moment estimate for a finite real matrix. The proof uses only
finite Cauchy–Schwarz inequalities and works with empty index sets.
The two index types need not be finite.
-/
namespace ChenNovaSix
open Finset
open scoped Classical
set_option maxHeartbeats 1300000

variable {ι κ : Type*}

/-- Entries of the product M Mᵀ M on the indicated row and column sets. -/
noncomputable def P (I : Finset ι) (J : Finset κ) (M : ι→κ→ℝ) (i : ι) (j : κ) : ℝ :=
  ∑ u∈I, ∑ v∈J, M i v * M u v * M u j

noncomputable def action (J : Finset κ) (M : ι→κ→ℝ) (y : κ→ℝ) (i : ι) : ℝ :=
  ∑ j∈J, M i j*y j

noncomputable def dual (I : Finset ι) (M : ι→κ→ℝ) (x : ι→ℝ) (j : κ) : ℝ :=
  ∑ i∈I, M i j*x i

noncomputable def energy (I : Finset ι) (x : ι→ℝ) : ℝ := ∑ i∈I, (x i)^2

lemma energy_nonneg (I : Finset ι) (x : ι→ℝ) : 0≤energy I x :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem adjoint (I : Finset ι) (J : Finset κ) (M : ι→κ→ℝ) (x : ι→ℝ) (y : κ→ℝ) :
    (∑ j∈J, y j * dual I M x j) = ∑ i∈I, x i * action J M y i := by
  simp only [dual,action,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem triple_action (I : Finset ι) (J : Finset κ) (M : ι→κ→ℝ) (y : κ→ℝ) :
    action J M (dual I M (action J M y)) = action J (P I J M) y := by
  funext i
  simp only [action,dual,P,mul_sum,sum_mul]
  rw [sum_comm (s:=J) (t:=I),sum_comm (s:=J) (t:=I)]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro v _
  ring

lemma first_step (I : Finset ι) (J : Finset κ) (M : ι→κ→ℝ) (y : κ→ℝ) :
    energy I (action J M y)^2 ≤ energy J y * energy J (dual I M (action J M y)) := by
  have h := sum_mul_sq_le_sq_mul_sq J y (dual I M (action J M y))
  rw [adjoint] at h
  simpa only [energy,sq] using h

lemma second_step (I : Finset ι) (J : Finset κ) (M : ι→κ→ℝ) (y : κ→ℝ) :
    energy J (dual I M (action J M y))^2 ≤
      energy I (action J M y) * energy I (action J (P I J M) y) := by
  rw [←triple_action]
  have h := sum_mul_sq_le_sq_mul_sq I (action J M y)
    (action J M (dual I M (action J M y)))
  rw [←adjoint] at h
  simpa only [energy,sq] using h

lemma matrix_cs (I : Finset ι) (J : Finset κ) (M : ι→κ→ℝ) (y : κ→ℝ) :
    energy I (action J M y) ≤ energy J y * ∑ i∈I, ∑ j∈J, (M i j)^2 := by
  rw [mul_sum]
  unfold energy action
  apply sum_le_sum
  intro i _
  rw [mul_comm]
  exact sum_mul_sq_le_sq_mul_sq J (M i) y

lemma step_cube {a b c t : ℝ} (ha : 0≤a) (hc : 0≤c)
    (h1 : a^2≤t*b) (h2 : b^2≤a*c) : a^3≤t^2*c := by
  rcases ha.eq_or_lt with hz|hp
  · rw [←hz,zero_pow (by decide : 3≠0)]
    positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    a*a^3 = (a^2)^2 := by ring
    _ ≤ (t*b)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 _
    _ = t^2*b^2 := mul_pow ..
    _ ≤ t^2*(a*c) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = a*(t^2*c) := by ring

/-- The intermediate estimate retains the squared norm of the actual
    product applied to y, which can be smaller than its trace bound. -/
theorem action_cube (I : Finset ι) (J : Finset κ) (M : ι→κ→ℝ) (y : κ→ℝ) :
    energy I (action J M y)^3 ≤ energy J y ^ 2 * energy I (action J (P I J M) y) :=
  step_cube (energy_nonneg _ _) (energy_nonneg _ _)
    (first_step I J M y) (second_step I J M y)

theorem action_trace (I : Finset ι) (J : Finset κ) (M : ι→κ→ℝ) (y : κ→ℝ) :
    energy I (action J M y)^3 ≤
      energy J y^3 * ∑ i∈I, ∑ j∈J, (P I J M i j)^2 := by
  apply (action_cube I J M y).trans
  apply (mul_le_mul_of_nonneg_left (matrix_cs I J (P I J M) y)
    (sq_nonneg (energy J y))).trans_eq
  ring

theorem sixth (I : Finset ι) (J : Finset κ) (M : ι→κ→ℝ) (x : ι→ℝ) (y : κ→ℝ) :
    |∑ i∈I, ∑ j∈J, x i*M i j*y j|^6 ≤
      (∑ i∈I, (x i)^2)^3 * (∑ j∈J, (y j)^2)^3 *
        ∑ i∈I, ∑ j∈J, (P I J M i j)^2 := by
  have hs : (∑ i∈I, ∑ j∈J, x i*M i j*y j) = ∑ i∈I, x i*action J M y i := by
    simp only [action,mul_sum,mul_assoc]
  have hc : (∑ i∈I, x i*action J M y i)^2 ≤ energy I x*energy I (action J M y) :=
    sum_mul_sq_le_sq_mul_sq I x (action J M y)
  rw [hs,show 6=2*3 by decide,pow_mul,sq_abs]
  apply (pow_le_pow_left₀ (sq_nonneg _) hc 3).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (action_trace I J M y) (pow_nonneg (energy_nonneg I x) 3)

#print axioms adjoint
#print axioms triple_action
#print axioms action_cube
#print axioms action_trace
#print axioms sixth
end ChenNovaSix
