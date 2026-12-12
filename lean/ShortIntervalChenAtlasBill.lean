/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasPrice
import ShortIntervalChenAtlasPower

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

variable {N A D V W : ℕ} {S C X : ℝ}

lemma dominate (hl : 1≤Real.log N) (hc : 0<C) (hX : 0≤X)
    (hv : (D:ℝ)*V ≤ 2*X) (ha : (A:ℝ)*W ≤ 2*X) (hg : (W:ℝ)*D/S ≤ 2*X) :
    (D:ℝ)*(2*Real.log N*V) + A*(2*Real.log N*W) + C*errorCost N W D S ≤
      (8+16*C)*X*(Real.log N)^3 := by
  have hp : 0 < Real.log N := by linarith
  have h1 : Real.log N ≤ (Real.log N)^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hl (by decide : 1≤(3:ℕ)))
  have h2 : (1+Real.log N)^3 ≤ 8*(Real.log N)^3 := by
    have h := pow_le_pow_left₀ (show 0≤1+Real.log N by positivity) (show
      1+Real.log N ≤ 2*Real.log N by linarith) 3
    rwa [mul_pow,show (2:ℝ)^3=8 by norm_num] at h
  have h₁ : (D:ℝ)*(2*Real.log N*V) ≤ 4*X*(Real.log N)^3 := by
    linarith only [mul_le_mul hv h1 hp.le (by positivity)]
  have h₂ : (A:ℝ)*(2*Real.log N*W) ≤ 4*X*(Real.log N)^3 := by
    linarith only [mul_le_mul ha h1 hp.le (by positivity)]
  have h₃ : errorCost N W D S ≤ 16*X*(Real.log N)^3 := by
    unfold errorCost
    simp only [div_eq_mul_inv] at hg ⊢
    linarith only [mul_le_mul hg h2 (by positivity) (by positivity)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hc.le]

lemma three {v w : ℝ} (hn : 1≤N) (h : w≤v+4/100) :
    (top N:ℝ)*lo N v ≤ 2*(N:ℝ)^(v+49999/100000) ∧
    (bot N:ℝ)*lo N w ≤ 2*(N:ℝ)^(v+49999/100000) ∧
    (lo N w:ℝ)*top N/saving N ≤ 2*(N:ℝ)^(v+49999/100000) := by
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hn
  have hp : (0:ℝ)<N := by linarith
  have ht := top_hi hn
  have hb := bot_hi hn
  have h₁ := lo_le N v
  have h₂ := lo_le N w
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul ht h₁ (by positivity) (by positivity)).trans_eq
    rw [Real.rpow_add hp]
    ring
  · apply (mul_le_mul hb h₂ (by positivity) (by positivity)).trans
    rw [mul_assoc,←Real.rpow_add hp]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · unfold saving
    rw [div_le_iff₀ (by positivity)]
    apply (mul_le_mul h₂ ht (by positivity) (by positivity)).trans
    rw [mul_left_comm,←Real.rpow_add hp,mul_assoc,←Real.rpow_add hp]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

#print axioms dominate
#print axioms three
end ChenAtlasWeil
