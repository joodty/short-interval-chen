/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPulseFold

/-! Finite weighted transfer in the mixed spectral bound.
The diagonal estimate and the linear large sieve are explicit hypotheses.
The sieve need only hold on the product coefficients. -/

namespace ChenPulse.Spectral
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

theorem transfer {ι : Type*} {M R D : ℕ} {x y : ℕ→ℂ}
    (hx : supported M x) (hy : supported R y) (F : Finset ι)
    (w : ι→ℝ) (r t : ι→ℂ) (z : ι→ℕ→ℂ) {U V : ℝ}
    (hw : ∀ f∈F,0 ≤ w f) (hV : 0 ≤ V)
    (h : ∀ f∈F,∀ i∈box M,∀ j∈box R,x i≠0 → y j≠0 →
      z f i*z f j = ∑ s∈box D,if s∣i ∧ s∣j then z f ((i/s)*(j/s)) else 0)
    (hdiag : (∑ f∈F,w f*‖r f‖^2) ≤ U)
    (hsieve : (∑ f∈F,w f*‖t f * ∑ k∈box (M*R),coeff M R D x y k*z f k‖^2)
        ≤ V * mass (M*R) (coeff M R D x y)) :
    (∑ f∈F,w f * ‖r f‖ * ‖t f‖ *
          ‖∑ i∈box M,x i*z f i‖ * ‖∑ j∈box R,y j*z f j‖)^2
       ≤ U * V * cost M R D x y := by
  have hr : 0 ≤ ∑ f∈F,w f*‖r f‖^2 :=
    sum_nonneg fun f hf => mul_nonneg (hw f hf) (sq_nonneg _)
  have ht : 0 ≤ ∑ f∈F,w f*‖t f * ∑ k∈box (M*R),coeff M R D x y k*z f k‖^2 :=
    sum_nonneg fun f hf => mul_nonneg (hw f hf) (sq_nonneg _)
  rw [mul_assoc U]
  refine le_trans ?_ (mul_le_mul hdiag (hsieve.trans
    (mul_le_mul_of_nonneg_left (sparse M R D x y) hV)) ht (hr.trans hdiag))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun f hf => mul_nonneg (hw f hf) (sq_nonneg _)
  · exact fun f hf => mul_nonneg (hw f hf) (sq_nonneg _)
  · intro f hf
    rw [←factors hx hy (z f) (h f hf),norm_mul (t f),norm_mul]
    exact le_of_eq (by ring)

#print axioms transfer
end
end ChenPulse.Spectral
