/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasRich

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

noncomputable def slack (N : ℕ) := (N:ℝ)^(1/1000:ℝ)

theorem eventually_rich {v w t : ℝ} (h : Scope v w t) :
    ∀ᶠ N : ℕ in atTop, Rich N (lo N v) (lo N w) (bot N) (top N) (saving N) (slack N) := by
  have hl := h.low
  have hu := h.high
  filter_upwards [eventual_fit h,eventually_gt_atTop (1:ℕ),
    gap (show w+83/1000<v*2 by linarith) 8,
    gap (by norm_num : (1:ℝ)+366/1000<458/1000*3) 16] with N hf hn hb hc
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hn.le
  have hp : (0:ℝ)<N := by linarith
  have hv' := le_lo hn.le (show 0≤v by linarith)
  have hs : (N:ℝ)^(83/1000:ℝ) = saving N^2 * slack N^3 := by
    unfold saving slack
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
    norm_num
  have he : (N:ℝ)^(w+83/1000:ℝ) = (N:ℝ)^w*(saving N^2*slack N^3) := by
    rw [Real.rpow_add hp,hs]
  refine ⟨hf,Real.one_le_rpow hn1 (by norm_num : (0:ℝ)≤1/1000),?_,?_,?_⟩
  · have ht : (N:ℝ)^(49999/100000:ℝ) ≤ top N := by
      unfold top lo
      rw [Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    apply le_trans _ ht
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hn1
      (show w+83/1000≤49999/100000 by linarith))
    rw [he]
    exact mul_le_mul_of_nonneg_right (lo_le N w) (hs ▸ Real.rpow_nonneg hp.le (83/1000:ℝ))
  · rw [he,show (N:ℝ)^(v*2:ℝ) = ((N:ℝ)^v)^2 from by
      rw [←Real.rpow_mul_natCast hp.le];norm_num] at hb
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hv' 2
    have h2 := mul_le_mul_of_nonneg_right (lo_le N w)
      (show 0 ≤ saving N^2*slack N^3 by rw [←hs]; positivity)
    nlinarith only [h1,h2,hb]
  · have h9 : (N:ℝ)^(366/1000:ℝ)=saving N^9*slack N^6 := by
      unfold saving slack
      rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
      norm_num
    rw [Real.rpow_add hp,Real.rpow_one,h9,
      show (N:ℝ)^(458/1000*3:ℝ) = ((N:ℝ)^(458/1000:ℝ))^3 by
        rw [←Real.rpow_mul_natCast hp.le];norm_num] at hc
    apply le_trans _ (hc.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 3))
    exact le_of_eq (by ring)

#print axioms eventually_rich
end ChenAtlasWeil
