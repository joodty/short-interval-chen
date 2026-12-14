/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
Necessary conditions for the continuous exponent tests of §§3–4 of
notes/9145.md. Only the prices at d = D and e = 0 are
used. The inequalities are closed, so the tests also apply at the
boundary of a box. They make no assertion about other estimates.
-/

namespace ChenAster.Prices
variable {μ ζ α D τ : ℝ}

/-- Long branch of (7), keeping the two possible cases at equality. -/
def Long (μ ζ α D : ℝ) : Prop :=
  ∃ y : ℝ, 0 ≤ y ∧ D-y ≤ α-ζ ∧
    ((α-ζ ≤ D+y ∧ (7*D+5*y-4*(μ-2*ζ))/2 ≤ 0) ∨
     (D+y ≤ α-ζ ∧ 3*D/2+y/2-(μ-2*ζ) ≤ 0))

/-- Short branch of (8). The actual y is retained in E. -/
def Short (μ ζ α D : ℝ) : Prop :=
  ∃ y t v : ℝ,
    let E := D+y-(μ-α-ζ)
    0 ≤ y ∧ D-y ≤ α-ζ ∧ 0 ≤ v ∧ v ≤ ζ ∧ E ≤ t ∧
    0 ≤ α-y-t-v ∧ 4*E ≤ α-y-t-v ∧ 8*E ≤ D ∧ 8*E ≤ 2*α-ζ-D+v

def Bilinear (μ ζ α D : ℝ) : Prop :=
  D ≤ (μ-2*ζ)/2 ∨ Long μ ζ α D ∨ Short μ ζ α D

theorem long_bound (hα : α ≤ μ/2) (hd : (μ-2*ζ)/2 < D) (h : Long μ ζ α D) :
    12*D ≤ 4*(μ-2*ζ)+5*(α-ζ) := by
  obtain ⟨y,hy,hx,hcase⟩ := h
  rcases hcase with ⟨_,h₁⟩ | ⟨h₂,_⟩ <;> linarith

theorem short_bound (h : Short μ ζ α D) :
    15*D ≤ 8*(μ-2*ζ) ∧ 17*D ≤ 8*(μ-2*ζ)+2*α := by
  obtain ⟨y,t,v,_,hx,_,hv,_,_,_,h₁,h₂⟩ := h
  constructor
  · linarith only [hx,h₁]
  · linarith only [hx,hv,h₂]

theorem switch_bound (hr : 0 ≤ μ-2*ζ) (hα : α ≤ μ/2) (h : Bilinear μ ζ α D) :
    D ≤ 13*(μ-2*ζ)/24 := by
  by_cases hd : D ≤ (μ-2*ζ)/2
  · linarith
  rcases h with hlow | hl | hs
  · exact (hd hlow).elim
  · linarith only [hα,long_bound hα (lt_of_not_ge hd) hl]
  · linarith only [hr,(short_bound hs).1]

theorem switch_origin (hα : α ≤ 1/2) (h : Bilinear 1 (183/1000) α D) :
    D ≤ 13*(634/1000)/24 ∧ (19/2)*D ≤ 4*(817/1000) := by
  have hb := switch_bound (by norm_num) hα h
  constructor <;> linarith only [hb]

theorem switch_moving (hα : α ≤ 1/2) (h : Bilinear 1 (12875/100000) α D) :
    D ≤ 13*(7425/10000)/24 ∧ (19/2)*D ≤ 4*1 := by
  have hb := switch_bound (by norm_num) hα h
  constructor <;> linarith only [hb]

theorem direct_moving (hα : α ≤ 1/2) (h : Bilinear 1 (12875/100000) α D) :
    D ≤ 421/1000 := by
  linarith only [(switch_moving hα h).1]

/-- The first and third squared terms in §4 at zero Mellin frequency,
allowing a separate real split s for every sample. -/
def Triple (μ D u₁ u₂ u₃ σ : ℝ) : Prop :=
  ∃ s : ℝ,
    2*D-μ+σ ≤ (D-u₁+σ-s)/2 ∧
    2*D-μ+σ ≤ (2*D-u₂-u₃)/2-(D-s)/4

def Boxes (μ τ D : ℝ) : Prop :=
  ∀ u₁ u₂ u₃ σ : ℝ,
    0 ≤ σ → μ-2*τ ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ u₃ →
    u₁+u₂+u₃+σ = μ → u₃+σ ≤ τ → 2*σ ≤ 3*τ-μ →
    Triple μ D u₁ u₂ u₃ σ

theorem triple_sample
    (h : Triple μ D ((μ-τ)/2) ((μ-τ)/2) ((μ-τ)/2) ((3*τ-μ)/2)) :
    D ≤ 3*μ/4-5*τ/8 := by
  obtain ⟨s,h₁,h₂⟩ := h
  have hl : 3*D ≤ 2*μ-τ-s := by linarith only [h₁]
  have hu : 5*D ≤ 4*μ-4*τ+s := by linarith only [h₂]
  linarith only [hl,hu]

theorem triple_bound (ht : μ/3 ≤ τ) (h : Boxes μ τ D) :
    D ≤ 3*μ/4-5*τ/8 := by
  apply triple_sample
  exact h _ _ _ _ (by linarith) (by linarith) le_rfl le_rfl
    (by ring) (by linarith) (by linarith)

/-- The two tests use the same splitting threshold τ. The triple sample
is required only when τ reaches μ/3. -/
theorem direct_bound (hm : 0 ≤ μ) (ht : τ ≤ 2*μ/5)
    (h : Bilinear μ 0 τ D) (hb : μ/3 ≤ τ → Boxes μ τ D) :
    D ≤ 52*μ/101 := by
  by_cases hd : D ≤ (μ-2*0)/2
  · linarith
  rcases h with hlow | hl | hs
  · exact (hd hlow).elim
  · have hu := long_bound (by linarith) (lt_of_not_ge hd) hl
    linarith only [hu,hm,ht]
  · have hu := (short_bound hs).2
    by_cases hτ : μ/3 ≤ τ
    · linarith only [hu,triple_bound hτ (hb hτ)]
    · linarith only [hu,hτ,hm]

theorem direct_origin (ht : τ ≤ 2*(817/1000)/5)
    (h : Bilinear (817/1000) 0 τ D)
    (hb : (817/1000)/3 ≤ τ → Boxes (817/1000) τ D) :
    D ≤ 52*(817/1000)/101 ∧ D < 421/1000 := by
  have hu := direct_bound (by norm_num) ht h hb
  exact ⟨hu,by linarith only [hu]⟩

#print axioms long_bound
#print axioms short_bound
#print axioms switch_bound
#print axioms switch_origin
#print axioms switch_moving
#print axioms direct_moving
#print axioms triple_sample
#print axioms triple_bound
#print axioms direct_bound
#print axioms direct_origin
end ChenAster.Prices
