/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasSpan

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

structure Rich (N V W A D : ℕ) (S R : ℝ) : Prop extends Fit N V W A D S where
  normal : 1≤R
  space : (W:ℝ)*(S^2*R^3) ≤ D
  length : 2*W*(S^2*R^3)≤(V:ℝ)^2
  bend : 16*(N:ℝ)*S^9*R^6 ≤ (A:ℝ)^3

variable {N V W A D Z k p s B T h : ℕ} {S R : ℝ}

lemma Rich.pieces (f : Rich N V W A D S R) :
    ∃ B J : ℕ, 0<B ∧ B≤V*V ∧ (B:ℝ)≤2*W*(S^2*R^3) ∧ D≤J*B ∧
      (J:ℝ)*W*(S^2*R^3) ≤ 2*D := by
  let B := ⌈(W:ℝ)*(S^2*R^3)⌉₊
  have hs := f.scale
  have hr := f.normal
  have hS : 1≤(S^2*R^3) := one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ hr)
  have hw : (1:ℝ)≤W := (one_le_pow₀ (show 1≤S by linarith)).trans f.width
  have h0 : (1:ℝ)≤W*(S^2*R^3) := one_le_mul_of_one_le_of_one_le hw hS
  have hb : (W:ℝ)*(S^2*R^3) ≤ B := Nat.le_ceil _
  have hp : 0<B := by exact_mod_cast (lt_of_lt_of_le one_pos (h0.trans hb))
  have hh : (B:ℝ)≤2*W*(S^2*R^3) := by
    dsimp only [B]
    linarith [Nat.ceil_lt_add_one (show 0≤(W:ℝ)*(S^2*R^3) by positivity)]
  have hd : B≤D := Nat.ceil_le.mpr f.space
  refine ⟨B,D/B+1,hp,?_,hh,?_,?_⟩
  · rw [←sq]
    exact_mod_cast hh.trans f.length
  · simpa only [mul_comm B] using (Nat.lt_mul_div_succ D hp).le
  · rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (D/B+1))).trans
    have ht : (D/B+1)*B ≤ 2*D := by rw [add_mul,one_mul];have := Nat.div_mul_le_self D B;omega
    exact_mod_cast ht


lemma curved {S : ℝ} (hz : Z≤N) (hk : k≤h) (hv : 0<V) (hp : V≤p) (hs : V≤ s)
    (hp' : p≤ s+T) (hs' : s≤p+T) (hS : 1≤S) (hR : 1≤R) (hh : (h:ℝ)≤2*S)
    (ht : (T:ℝ)≤2*S^2) (hb : (B:ℝ)≤2*(W:ℝ)*(S^2*R^3))
    (hw : (W:ℝ)≤V*S) (hc : 16*(N:ℝ)*S^9*R^6 ≤ (A:ℝ)^3) :
    |osc N Z k p s| * (B:ℝ)^2 ≤ (A:ℝ)^3 := by
  have hv0 : (0:ℝ)<V := by positivity
  have hs0 : 0<S := by linarith
  have hr : 0<R := by linarith
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hv0)).mp
  calc
    _ = |osc N Z k p s| * (V:ℝ)^2 * (B:ℝ)^2 := by ring
    _ ≤ h*(N:ℝ)*T * (B:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (osc_bound hz hk hv hp hs hp' hs') (sq_nonneg _)
    _ ≤ 2*S*(N:ℝ)*(2*S^2) * (2*((V:ℝ)*S)*(S^2*R^3))^2 := by
      have hb' : (B:ℝ)≤2*((V:ℝ)*S)*(S^2*R^3) := hb.trans (by gcongr)
      gcongr
    _ = 16*(N:ℝ)*S^9*R^6 * (V:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)


#print axioms curved
end ChenAtlasWeil
