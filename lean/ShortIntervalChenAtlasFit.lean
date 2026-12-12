/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasCurve

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

structure Fit (N V W A D : ℕ) (S : ℝ) : Prop where
  scale : 2≤S
  start : 2*S≤V
  order : V≤W
  high : W≤N
  spread : (W:ℝ)≤V*S
  width : S^2≤W
  gap : (W:ℝ)*S^2 ≤ D
  small : 2*W*S^2≤(V:ℝ)^2
  curve : 16*(N:ℝ)*S^9 ≤ (A:ℝ)^3

variable {N V W A D : ℕ} {S : ℝ}

namespace Fit
variable (f : Fit N V W A D S)
include f

lemma pos : 0<V ∧ 0<W ∧ 0<N ∧ 0<A ∧ 0<D := by
  have hs := f.scale
  have h0 : 0<S := by linarith
  have hv : (0:ℝ)<V := by linarith [f.start]
  have hw := hv.trans_le (Nat.cast_le.mpr f.order : (V:ℝ)≤W)
  have hn := hw.trans_le (Nat.cast_le.mpr f.high : (W:ℝ)≤N)
  have ha := lt_of_lt_of_le (by positivity : (0:ℝ)<16*N*S^9) f.curve
  have hd := lt_of_lt_of_le (by positivity : (0:ℝ)<W*S^2) f.gap
  refine ⟨by exact_mod_cast hv,by exact_mod_cast hw,by exact_mod_cast hn,?_,by exact_mod_cast hd⟩
  by_contra! h
  simp [show A=0 by omega] at ha

lemma cut :
    2≤⌈S⌉₊ ∧ (⌈S⌉₊:ℝ) ≤ 2*S ∧ ⌈S⌉₊≤V ∧ ⌈S⌉₊≤N ∧
      (⌈S^2⌉₊:ℝ) ≤ 2*S^2 ∧ ⌈S^2⌉₊ ≤ W := by
  have hs := f.scale
  have hn : 0≤S := by linarith
  have ht : (⌈S⌉₊:ℝ) ≤ 2*S := by linarith [Nat.ceil_lt_add_one hn]
  have hh : ⌈S⌉₊≤V := by exact_mod_cast ht.trans f.start
  refine ⟨?_,ht,hh,hh.trans (f.order.trans f.high),?_,Nat.ceil_le.mpr f.width⟩
  · exact_mod_cast hs.trans (Nat.le_ceil S)
  · nlinarith [Nat.ceil_lt_add_one (sq_nonneg S)]

lemma partition :
    ∃ B J : ℕ, 0<B ∧ B≤V*V ∧ (B:ℝ)≤2*W*S^2 ∧ D≤J*B ∧
      (J:ℝ)*W*S^2 ≤ 2*D := by
  let B := ⌈(W:ℝ)*S^2⌉₊
  have hs := f.scale
  have hS : 1≤S^2 := by nlinarith
  have hw : (1:ℝ)≤W := hS.trans f.width
  have h0 : (1:ℝ)≤W*S^2 := one_le_mul_of_one_le_of_one_le hw hS
  have hb : (W:ℝ)*S^2 ≤ B := Nat.le_ceil _
  have hp : 0<B := by exact_mod_cast (lt_of_lt_of_le one_pos (h0.trans hb))
  have hh : (B:ℝ)≤2*W*S^2 := by
    dsimp only [B]
    linarith [Nat.ceil_lt_add_one (show 0≤(W:ℝ)*S^2 by positivity)]
  have hd : B≤D := Nat.ceil_le.mpr f.gap
  refine ⟨B,D/B+1,hp,?_,hh,?_,?_⟩
  · rw [←sq]
    exact_mod_cast hh.trans f.small
  · simpa only [mul_comm B] using (Nat.lt_mul_div_succ D hp).le
  · rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (D/B+1))).trans
    have ht : (D/B+1)*B ≤ 2*D := by rw [add_mul,one_mul];have := Nat.div_mul_le_self D B;omega
    exact_mod_cast ht

end Fit
#print axioms Fit.partition
end ChenAtlasWeil
