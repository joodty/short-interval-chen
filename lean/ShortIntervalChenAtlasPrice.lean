/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasFit

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

variable {N V W A D : ℕ} {S C : ℝ}

noncomputable def errorCost (N W D : ℕ) (S : ℝ) :=
  (1+Real.log N)^3 * W * D / S

lemma fit_sqrt (f : Fit N V W A D S) :
    (2*Real.sqrt W+1)*S ≤ 3*W := by
  have hs := f.scale
  have hs' : 0<S := by linarith
  have hu : S ≤ Real.sqrt W := (Real.le_sqrt hs'.le (by positivity)).mpr f.width
  have h := Real.sq_sqrt (Nat.cast_nonneg W : (0:ℝ)≤W)
  nlinarith [mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg W),f.width]

lemma price (f : Fit N V W A D S) {X : Finset ℕ} (hx : X.card≤D) :
    ((2*Real.sqrt W+1)*X.card+16*W*(1+Real.log N)^2)*Real.log N ≤
      19*errorCost N W D S := by
  have hl := Real.log_natCast_nonneg N
  have hs := f.scale
  have hp : 0<S := by linarith
  have hw : (1:ℝ)≤W := by exact_mod_cast f.pos.2.1
  have hd : S≤D := le_trans (by nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg S)] :
    S≤(W:ℝ)*S^2) f.gap
  have hj : Real.log N ≤ (1+Real.log N)^3 := by nlinarith [pow_nonneg hl 3]
  have ht : (1+Real.log N)^2*Real.log N ≤ (1+Real.log N)^3 := by
    rw [pow_succ _ 2]
    gcongr
    linarith
  unfold errorCost
  rw [←mul_div_assoc,le_div_iff₀ hp,add_mul,add_mul]
  have h₁ := mul_le_mul (mul_le_mul (fit_sqrt f) (Nat.cast_le.mpr hx : (X.card:ℝ)≤D)
    (by positivity) (by positivity)) hj hl (by positivity)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left ht (show 0≤(W:ℝ) by positivity))
    hd hp.le (by positivity)
  linarith only [h₁,h₂]

theorem rounding {n : ℕ} {E : ℕ→ℝ} {X : Finset ℕ} (hx : X⊆range n)
    (h : ∀ q∈X, E q ≤ C) (hc : 0≤C) : ∑ q∈X,E q ≤ n*C := by
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using card_le_card hx)) hc

#print axioms price
end ChenAtlasWeil
