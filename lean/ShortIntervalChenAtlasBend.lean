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

lemma bend {a Q B x : ℝ} (hq : 0<Q) (hb : 0<B) (h : Q≤x) (hl : x+1≤Q+B)
    (ha : |a| *B^2 ≤ Q^3) :
    |a/(x+1)-a/x-(-a/Q^2)| ≤ 2/B := by
  have hx : 0<x := hq.trans_le h
  have ht : 0≤1/Q^2 - 1/(x*(x+1)) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul h (by linarith) hq.le hx.le
  have hr : (x*(x+1)-Q^2)*Q ≤ 2*B*(x*(x+1)) := by
    have h₁ : (x-Q)*Q≤B*x := mul_le_mul (by linarith) h hq.le hb.le
    have h₂ : (x+1-Q)*Q≤B*(x+1) := mul_le_mul (by linarith) (by linarith) hq.le hb.le
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (show 0≤x+1 by positivity),
      mul_le_mul_of_nonneg_right h₂ hx.le,sq_nonneg (x-Q),
      mul_nonneg hq.le (mul_nonneg (sub_nonneg.mpr h) (show 0≤x+1-Q by linarith))]
  have hh : 1/Q^2 - 1/(x*(x+1)) ≤ 2*B/Q^3 := by
    field_simp
    nlinarith only [hr]
  have he : a/(x+1)-a/x-(-a/Q^2) = a*(1/Q^2 - 1/(x*(x+1))) := by
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg ht]
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans
  field_simp
  <;> nlinarith only [ha]

lemma rounded {d B : ℝ} (hb : 0<B) (hd : B≤d) (x : ℝ) :
    ∃ b : ℤ, |x-b/d|≤1/B := by
  have hp := hb.trans_le hd
  refine ⟨⌊x*d⌋,?_⟩
  have h : (⌊x*d⌋:ℝ)/d ≤ x := (div_le_iff₀ hp).mpr (Int.floor_le _)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  apply le_trans _ (one_div_le_one_div_of_le hb hd)
  have ht := Int.lt_floor_add_one (x*d)
  field_simp
  linarith

#print axioms bend
end ChenAtlasWeil
