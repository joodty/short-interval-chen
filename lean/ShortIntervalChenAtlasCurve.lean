/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticSawBase

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

variable {N Z k p s A V B W T h : ℕ}

noncomputable def osc (N Z k p s : ℕ) : ℝ :=
  (k:ℝ)*((Z:ℝ)-N)/p - (k:ℝ)*((Z:ℝ)-N)/s

lemma osc_bound (hz : Z≤N) (hk : k≤h) (hv : 0<V) (hp : V≤p) (hs : V≤ s)
    (hp' : p≤ s+T) (hs' : s≤p+T) :
    |osc N Z k p s| * (V:ℝ)^2 ≤ h*N*T := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast hv.trans_le hp
  have hs0 : (0:ℝ)< s := by exact_mod_cast hv.trans_le hs
  have hd : |(s:ℝ)-p| ≤ T := by
    rw [abs_le]
    have ha : (p:ℝ)≤ s+T := by exact_mod_cast hp'
    have hb : (s:ℝ)≤p+T := by exact_mod_cast hs'
    constructor <;> linarith
  have he : osc N Z k p s*p*s=(k:ℝ)*((Z:ℝ)-N)*(s-p:ℝ) := by
    unfold osc
    field_simp
  have hu : |(Z:ℝ)-N| ≤ N := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hz))]
    linarith [Nat.cast_nonneg (α:=ℝ) Z]
  calc
    _ ≤ |osc N Z k p s| * ((p:ℝ)*s) := by
      rw [sq]
      gcongr
    _ = |osc N Z k p s*p*s| := by simp [abs_mul,mul_assoc]
    _ ≤ _ := by
      rw [he,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
      exact mul_le_mul (mul_le_mul (Nat.cast_le.mpr hk) hu (abs_nonneg _) (Nat.cast_nonneg _))
        hd (abs_nonneg _) (by positivity)

lemma curvature {S : ℝ} (hz : Z≤N) (hk : k≤h) (hv : 0<V) (hp : V≤p) (hs : V≤ s)
    (hp' : p≤ s+T) (hs' : s≤p+T) (hS : 1≤S) (hh : (h:ℝ)≤2*S)
    (ht : (T:ℝ)≤2*S^2) (hb : (B:ℝ)≤2*(W:ℝ)*S^2)
    (hw : (W:ℝ)≤V*S) (hc : 16*(N:ℝ)*S^9 ≤ (A:ℝ)^3) :
    |osc N Z k p s| * (B:ℝ)^2 ≤ (A:ℝ)^3 := by
  have hv0 : (0:ℝ)<V := by positivity
  have hs0 : 0<S := by linarith
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hv0)).mp
  calc
    _ = |osc N Z k p s| * (V:ℝ)^2 * (B:ℝ)^2 := by ring
    _ ≤ h*(N:ℝ)*T * (B:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (osc_bound hz hk hv hp hs hp' hs') (sq_nonneg _)
    _ ≤ 2*S*(N:ℝ)*(2*S^2) * (2*((V:ℝ)*S)*S^2)^2 := by
      have hb' : (B:ℝ)≤2*((V:ℝ)*S)*S^2 := hb.trans (by gcongr)
      gcongr
    _ = 16*(N:ℝ)*S^9 * (V:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

#print axioms curvature
end ChenAtlasWeil
