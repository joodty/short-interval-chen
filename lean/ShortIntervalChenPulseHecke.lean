/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPulseSieve

/-! Multiplicative convolution with a common divisor index.
In particular, no assumption of a dense input sequence is made. -/
namespace ChenPulse.Spectral
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

def productSum (D : ℕ) (x y : ℕ→ℂ) (p : ℕ×ℕ) :=
  ∑ s∈box D,x (s*p.1)*y (s*p.2)

def coeff (M R D : ℕ) (x y : ℕ→ℂ) (k : ℕ) :=
  ∑ p∈fibre M R k,productSum D x y p

lemma grouped {ι : Type*} (S : Finset ι) (f : ι→ℂ) :
    ‖∑ i∈S,f i‖^2 ≤ (S.card:ℝ)*∑ i∈S,‖f i‖^2 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h

lemma productBound (D : ℕ) (x y : ℕ→ℂ) (i j : ℕ) :
    ‖productSum D x y (i,j)‖^2 ≤ (∑ s∈box D,‖x (s*i)‖^2)*(∑ s∈box D,‖y (s*j)‖^2) := by
  apply le_trans _ (sum_mul_sq_le_sq_mul_sq (box D) (fun s => ‖x (s*i)‖)
    (fun s => ‖y (s*j)‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  exact le_of_eq (sum_congr rfl fun s _ => norm_mul _ _)

def cost (M R D : ℕ) (x y : ℕ→ℂ) :=
  cap (M*R)*((cap (D*M)*mass (D*M) x)*(cap (D*R)*mass (D*R) y))

theorem sparse (M R D : ℕ) (x y : ℕ→ℂ) :
    mass (M*R) (coeff M R D x y) ≤ cost M R D x y := by
  unfold mass coeff cost
  have h0 := cap_nonneg (M*R)
  calc
    _ ≤ cap (M*R)*∑ k∈box (M*R),∑ p∈fibre M R k,‖productSum D x y p‖^2 := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => (grouped _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (multiplicity hk) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [collect M R]
      apply mul_le_mul_of_nonneg_left _ h0
      apply le_trans _ (mul_le_mul (inflated D M x) (inflated D R y)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (cap_nonneg _) (mass_nonneg _ _)))
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      exact sum_le_sum fun j _ => productBound D x y i j

#print axioms sparse
end
end ChenPulse.Spectral
