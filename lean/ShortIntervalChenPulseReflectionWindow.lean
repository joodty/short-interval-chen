/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenHourPairsScale

/-!
Scale-dependent savings in the direct window and the three-quarter split.
Only scalar implications are certified here.
-/
namespace ChenPulse.ReflectionWindow
set_option maxHeartbeats 600000
variable {ρ μ d m₀ τ L ζ v k K₂ H B Q δ γ Y R y q₁ q₂ z l : ℝ}

lemma principal (_hμ : ρ ≤ μ) (hk : k = 1-μ)
    (hK : K₂ = 1-ρ-(μ-ρ)/2) (hz : 2*ζ ≤ μ-ρ)
    (_hv : 0 ≤ v) (hl : L = ζ-v) (_hm : 0 ≤ L) :
    max (k+2*L) (k+2*L+B-δ+γ)/2 - L/2 ≤ max K₂ (K₂+B-δ+γ)/2 := by
  rcases max_choice (k+2*L) (k+2*L+B-δ+γ) with h|h <;> rw [h]
  · linarith [le_max_left K₂ (K₂+B-δ+γ)]
  · linarith [le_max_right K₂ (K₂+B-δ+γ)]

lemma small_large (hk : k ≤ K₂) (hz : 0 ≤ z) (hl : 0 ≤ l) :
    max (k-z-l) (k-z-l+B-δ+γ+l-z) ≤ max K₂ (K₂+B-δ+γ) := by
  exact max_le_max (by linarith) (by linarith)

lemma small_small (hk : k ≤ K₂) (hz : 0 ≤ z) (hζ : 0 ≤ ζ) (_hv : 0 ≤ v) :
    min (Q-k-2*ζ-(2-2*(7/64))*v) (B+k-2*z+2*(7/64)*v) ≤
    B+K₂+7/64*max 0 (Q-B-2*K₂) := by
  have h0 := min_le_left (Q-k-2*ζ-(2-2*(7/64))*v) (B+k-2*z+2*(7/64)*v)
  have h1 := min_le_right (Q-k-2*ζ-(2-2*(7/64))*v) (B+k-2*z+2*(7/64)*v)
  linarith [le_max_right (0:ℝ) (Q-B-2*K₂)]

lemma triple (ht : τ=m₀-(μ-ρ)/18+(μ-ρ)/2)
    (hL : 2*L ≤ μ-ρ) (hd : 14*d+9*m₀ < 11*ρ) :
    14*(d+L)+9*τ < 11*μ := by
  linarith

lemma discard (_hy : y ≤ Y) (h₁ : y-3*Y/4 ≤ z) (h₂ : z ≤ R) :
    y-R ≤ y-z ∧ y-z ≤ 3*Y/4 := by
  constructor <;> linarith

lemma short_prefix (hY : 0 ≤ Y) (hy : y ≤ Y) (hR : 2*Y/5 ≤ R)
    (hp : z < y-3*Y/4) (ha : 2*q₂ ≤ z) :
    z+q₂ < R := by
  linarith

lemma duplicate (hy : y ≤ Y) (hR : 2*Y/5 ≤ R)
    (hl : q₂ ≤ q₁) (hu : q₁ < y-3*Y/4) (hs : R < q₁+q₂) :
    y-R ≤ (q₁+q₂)+q₁ ∧ (q₁+q₂)+q₁ ≤ 3*Y/4 ∧ q₁ ≤ Y/4 := by
  constructor
  · linarith
  constructor <;> linarith

#print axioms principal
#print axioms small_large
#print axioms small_small
#print axioms triple
#print axioms discard
#print axioms short_prefix
#print axioms duplicate
end ChenPulse.ReflectionWindow
