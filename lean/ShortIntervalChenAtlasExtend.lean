/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasWide

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

noncomputable def saving2 (N : ℕ) := (N:ℝ)^(18/1000:ℝ)
structure Shape (v w t : ℝ) : Prop where
  low : 3/10≤v
  high : w<39/100
  order : v≤w
  spread : w<v+16/1000
  start : v+49999/100000<t

lemma near_shape : Shape (317/1000) (33/100) (817/1000) := by constructor <;> norm_num
lemma wide_shape : Shape (37125/100000) (38425/100000) (87125/100000) := by constructor <;> norm_num

theorem eventual_wide {v w t : ℝ} (h : Shape v w t) :
    ∀ᶠ N : ℕ in atTop, Wide N (lo N v) (lo N w) (bot N) (top N) (saving2 N) := by
  have hl := h.low
  have hu := h.high
  have ho := h.order
  filter_upwards [eventually_gt_atTop (1:ℕ),
    gap (by norm_num : (0:ℝ)<18/1000) 2,
    gap (show 18/1000<v by linarith) 4,gap (show w<v+18/1000 by linarith [h.spread]) 2,
    gap (show 18/1000*2<w by linarith) 2,
    gap (show w+18/1000*6<v*2 by linarith) 8,
    gap (by norm_num : (1:ℝ)+18/1000*17<458/1000*3) 16]
    with N hn hs hv hr hw hb hc
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hn.le
  have hp : (0:ℝ)<N := by linarith
  have hv' := le_lo hn.le (show 0≤v by linarith)
  have hw' := le_lo hn.le (show 0≤w by linarith)
  rw [Real.rpow_zero,mul_one] at hs
  have hpw : (N:ℝ)^(18/1000*2:ℝ) = saving2 N^2 := by
    unfold saving2
    rw [←Real.rpow_mul_natCast hp.le]
    norm_num
  have hsp : 0< saving2 N := by unfold saving2; positivity
  have he : (N:ℝ)^(w+18/1000*6:ℝ) = (N:ℝ)^w*saving2 N^6 := by
    rw [Real.rpow_add hp]
    unfold saving2
    rw [←Real.rpow_mul_natCast hp.le]
    norm_num
  rw [Real.rpow_add hp] at hr
  change 2*(N:ℝ)^w ≤ (N:ℝ)^v*saving2 N at hr
  refine ⟨hs,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 2*(N:ℝ)^(18/1000:ℝ) ≤ _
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
      (show w+18/1000*6≤49999/100000 by linarith))
    rw [he]
    gcongr
    exact lo_le N w
  · rw [he,show (N:ℝ)^(v*2:ℝ) = ((N:ℝ)^v)^2 from by
      rw [←Real.rpow_mul_natCast hp.le];norm_num] at hb
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _ ) hv' 2
    have h2 := mul_le_mul_of_nonneg_right (lo_le N w) (pow_nonneg hsp.le 6)
    nlinarith only [h1,h2,hb]
  · rw [Real.rpow_add hp,Real.rpow_one,
      show (N:ℝ)^(18/1000*17:ℝ) = saving2 N^17 by
        unfold saving2;rw [←Real.rpow_mul_natCast hp.le];norm_num,
      show (N:ℝ)^(458/1000*3:ℝ) = ((N:ℝ)^(458/1000:ℝ))^3 by
        rw [←Real.rpow_mul_natCast hp.le];norm_num] at hc
    rw [mul_assoc]
    exact hc.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 3)

#print axioms eventual_wide
end ChenAtlasWeil
