/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenHourPairsScale

/-!
Real exponent arithmetic for PulseReflectionKuz (K13).  Analytic estimates
and the applicability of a sieve factorization are separate obligations.
-/
namespace ChenPulse.ReflectionKuz
set_option maxHeartbeats 800000
variable {K a b x y p t t' u γ : ℝ}

noncomputable def score (K a b x y t : ℝ) : ℝ :=
  let Q := 2*y+t
  let E := x+2*y-b
  Q - 1/2 - (t-E)/2 + max K (1/2-Q)/2 + max K (Q-(b-a))/2

noncomputable def loss (K a b p y t' γ u : ℝ) : ℝ :=
  let Q := 2*y+t'-u
  let E := p+2*y-b
  let ω := max 0 (E-t'+u)
  Q - 1/2 - 2*γ-u + (ω+E-t'+u)/2 +
    max K (1/2-Q)/2 + max K (Q+2*p-a-b-γ)/2

structure Layer (a b x y p t t' γ u : ℝ) : Prop where
  pc : p ≤ x
  maxC : x ≤ a
  ordered : a ≤ b
  divisor : 0 ≤ γ
  gcd : 0 ≤ u
  positive : x+2*y-b < t
  capacity : t ≤ 2*y
  part : t' ≤ t
  remaining : t-γ ≤ t'

lemma max_shift {z z' s : ℝ} (h : z' ≤ z+s) (hs : 0 ≤ s) :
    max K z' ≤ max K z + s := by
  exact max_le (by linarith [le_max_left K z]) (by linarith [le_max_right K z])

/-- Centering, shared factors and missing factors do not increase the final score. -/
theorem compare (h : Layer a b x y p t t' γ u) :
    loss K a b p y t' γ u ≤ score K a b x y t - (3*γ+u)/2 := by
  obtain ⟨hp,hx,_,hg,hu,he,_,ht,hr⟩ := h
  have hw : max 0 (p+2*y-b-t'+u) ≤ γ+u := max_le (by linarith) (by linarith)
  have h1 : max K (1/2-(2*y+t'-u)) ≤ max K (1/2-(2*y+t))+(t-t'+u) :=
    max_shift (by linarith) (by linarith)
  have h2 : max K (2*y+t'-u+2*p-a-b-γ) ≤ max K (2*y+t-(b-a)) :=
    max_le_max le_rfl (by linarith)
  unfold loss score
  dsimp
  linarith

theorem saved (h : Layer a b x y p t t' γ u)
    (hb : 1/2-K ≤ b) (hc : score K a b x y t < 0) :
    p+2*y-b-2*γ-t' < 0 ∧ 2*(p+2*y-b)-b-γ-u < 0 ∧
    loss K a b p y t' γ u < 0 := by
  have hcomp := compare (K := K) h
  obtain ⟨hp,hx,_,hg,hu,he,ht,_,hr⟩ := h
  refine ⟨by linarith, ?_, by linarith⟩
  unfold score at hc
  dsimp at hc
  linarith [le_max_left K (1/2-(2*y+t)),le_max_left K (2*y+t-(b-a))]

theorem balanced {δ : ℝ} (hx : x ≤ 317/1000-δ)
    (hy : y ≤ 3757/10000-317/1000+δ) (hd : δ=4/100000) :
    score (183/1000) (317/1000) (317/1000) x y (2*y) ≤ -(1506/100000) := by
  unfold score
  dsimp
  rcases max_choice (183/1000:ℝ) (1/2-(2*y+2*y)) with h|h <;>
    rcases max_choice (183/1000:ℝ) (2*y+2*y-(317/1000-317/1000)) with k|k <;>
      rw [h,k] <;> linarith

/-- The original sufficient condition (K1) implies (K13). -/
theorem comparison (he : x+2*y-b ≤ t) :
    score K a b x y t ≤ (2*y+t) - 1/2 +
      max K (1/2-(2*y+t))/2 + max K (2*y+t-2*(b-a))/4 + max K (2*y+t)/4 := by
  have h1 : 2 * max K (2*y+t-(b-a)) ≤
      max K (2*y+t-2*(b-a)) + max K (2*y+t) := by
    rcases max_choice K (2*y+t-(b-a)) with h|h
    · rw [h]
      linarith [le_max_left K (2*y+t-2*(b-a)),le_max_left K (2*y+t)]
    · rw [h]
      linarith [le_max_right K (2*y+t-2*(b-a)),le_max_right K (2*y+t)]
  unfold score
  dsimp
  linarith

#print axioms compare
#print axioms saved
#print axioms balanced
#print axioms comparison
end ChenPulse.ReflectionKuz
