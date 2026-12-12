/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasPower

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

theorem eventual_fit {v w t : ℝ} (h : Scope v w t) :
    ∀ᶠ N : ℕ in atTop, Fit N (lo N v) (lo N w) (bot N) (top N) (saving N) := by
  have hl := h.low
  have hu := h.high
  have ho := h.order
  filter_upwards [eventually_gt_atTop (1:ℕ),
    gap (by norm_num : (0:ℝ)<4/100) 2,
    gap (show 4/100<v by linarith) 4,gap h.spread 2,
    gap (show 4/100*2<w by linarith) 2,
    gap (show w+4/100*2<v*2 by linarith) 8,
    gap (by norm_num : (1:ℝ)+4/100*9<458/1000*3) 16]
    with N hn hs hv hr hw hb hc
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hn.le
  have hp : (0:ℝ)<N := by linarith
  have hv' := le_lo hn.le (show 0≤v by linarith)
  have hw' := le_lo hn.le (show 0≤w by linarith)
  rw [Real.rpow_zero,mul_one] at hs
  have hpw : (N:ℝ)^(4/100*2:ℝ) = saving N^2 := by
    unfold saving
    rw [←Real.rpow_mul_natCast hp.le]
    norm_num
  have hsp : 0< saving N := by unfold saving; positivity
  have he : (N:ℝ)^(w+4/100*2:ℝ) = (N:ℝ)^w*saving N^2 := by
    rw [Real.rpow_add hp,hpw]
  rw [Real.rpow_add hp] at hr
  change 2*(N:ℝ)^w ≤ (N:ℝ)^v*saving N at hr
  refine ⟨hs,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 2*(N:ℝ)^(4/100:ℝ) ≤ _
    linarith
  · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 ho)
  · apply Nat.floor_le_of_le
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show w≤1 by linarith)
  · linarith only [mul_le_mul_of_nonneg_right hv' hsp.le,hr,lo_le N w]
  · rw [hpw] at hw
    linarith
  · have ht : (N:ℝ)^(49999/100000:ℝ) ≤ top N := by
      unfold top lo
      rw [Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    apply le_trans _ ht
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hn1
      (show w+4/100*2≤49999/100000 by linarith))
    rw [he]
    gcongr
    exact lo_le N w
  · rw [he,show (N:ℝ)^(v*2:ℝ) = ((N:ℝ)^v)^2 from by
      rw [←Real.rpow_mul_natCast hp.le];norm_num] at hb
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _ ) hv' 2
    have h2 := mul_le_mul_of_nonneg_right (lo_le N w) (sq_nonneg (saving N))
    nlinarith only [h1,h2,hb]
  · rw [Real.rpow_add hp,Real.rpow_one,
      show (N:ℝ)^(4/100*9:ℝ) = saving N^9 by
        unfold saving;rw [←Real.rpow_mul_natCast hp.le];norm_num,
      show (N:ℝ)^(458/1000*3:ℝ) = ((N:ℝ)^(458/1000:ℝ))^3 by
        rw [←Real.rpow_mul_natCast hp.le];norm_num] at hc
    rw [mul_assoc]
    exact hc.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 3)

#print axioms eventual_fit
end ChenAtlasWeil
