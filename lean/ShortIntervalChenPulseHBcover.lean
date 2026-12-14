/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPulseReflectionTriple
import ShortIntervalChenPulseReflectionDual

/-! All lengths in this file are logarithmic exponents in millionths.
Uniform reflected sieve for 0.858 ≤ ρ ≤ 0.859, including intermediate
window positions. The spectral and distribution estimates remain separate. -/
namespace ChenPulse.HB
open ChenPulse.ReflectionDual ChenPulse.ReflectionTriple
set_option maxHeartbeats 1800000
variable {ρ ν D d σ s L α y t t₂ E : ℝ}

def layer (ρ ν D : ℝ) : Prop :=
  858000 ≤ ρ ∧ ρ ≤ 859000 ∧ ρ ≤ ν ∧ ν ≤ 1000000 ∧
    0 < D ∧ D + 1000000 - ν ≤ 532400 ∧ D ≤ 456000

theorem scaled (hl : 858000 ≤ ρ) (hu : ρ ≤ 859000) (hn : ρ ≤ ν)
    (hv : ν ≤ 1000000) (hd : 0 < D)
    (hs : ρ*D ≤ (ρ-467600)*min 1000000 (2*ν-ρ)) :
    layer ρ ν D := by
  have hz : 0 < ρ := by linarith
  have ht := mul_le_mul_of_nonneg_left (min_le_right (1000000:ℝ) (2*ν-ρ))
    (show 0 ≤ ρ-467600 by linarith)
  have ht' := mul_le_mul_of_nonneg_left (min_le_left (1000000:ℝ) (2*ν-ρ))
    (show 0 ≤ ρ-467600 by linarith)
  refine ⟨hl,hu,hn,hv,hd,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hz
    linarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 935200-ρ by linarith)]
  · apply le_of_mul_le_mul_left _ hz
    linarith

theorem budget (h : layer ρ ν D) :
    D + 1000000-ν ≤ 532400 ∧ D + 393700 + 73900 ≤ ν ∧
    D/3+100 ≤ 393700+ν-1000000 ∧ 2*D/3+200 ≤ ν-500000 := by
  obtain ⟨hp,hq,hv,hu,hd,ha,hb⟩ := h
  constructor
  · linarith
  refine ⟨?_,?_,?_⟩ <;> linarith

noncomputable def lower (d L σ : ℝ) := max 0 (4*(d+L)-2000000+σ)
noncomputable def upper (d L σ : ℝ) := min d (2000000-2*σ-3*(d+L))

theorem widthRange (h : layer ρ ν D) (hd : 357990 ≤ d) (hd' : d ≤ D)
    (hL : L ≤ 1000000-ν) (hs : 2*σ ≤ 3*393700-1000000) :
    lower d L σ + (D-d) + 1550 ≤ upper d L σ := by
  have hh := (budget h).1
  obtain ⟨hp,hq,hv,hu,hD,ha,hb⟩ := h
  unfold lower upper
  rcases max_choice (0:ℝ) (4*(d+L)-2000000+σ) with h|h <;>
    rw [h] <;> apply le_min <;> linarith

theorem tripleRange (h : layer ρ ν D) (hd : 357990 ≤ d) (hd' : d ≤ D)
    (hL : L ≤ 1000000-ν) (hs : 2*σ ≤ 3*393700-1000000)
    (hu : lower d L σ + 510 ≤ s)
    (hv : s ≤ lower d L σ + 510 + (D-d)) :
    cost d L 1000000 σ s 255 := by
  have hw := widthRange h hd hd' hL hs
  have ht : σ ≤ d := by linarith
  apply sufficient
  · rw [min_eq_right ht]
    unfold lower at hu
    linarith only [hu,le_max_right (0:ℝ) (4*(d+L)-2000000+σ)]
  · unfold upper at hw
    linarith only [hv, hw, min_le_right d (2000000-2*σ-3*(d+L))]

theorem mode6 (h : layer ρ ν D) (ha : α ≤ 831500-ρ/2) :
    3*D+100 < (2*ν-1000000)+(ν-α) ∧
    2*D/5+50 < 1000000-2*α := by
  have hh := (budget h).1
  obtain ⟨hp,hq,hv,hu,hD,hl,hr⟩ := h
  constructor <;> linarith

theorem mode1 (h : layer ρ ν D) (ha : α ≤ 448000) :
    D+100 < ν-α := by linarith [(budget h).1]

def released (ρ α y t t₂ : ℝ) : Prop :=
  (393700 ≤ α ∧ α ≤ 831500-ρ/2 ∧ t ≤ 2*y/3 ∧ t₂ ≤ y/3) ∨
  (831500-ρ/2 ≤ α ∧ α ≤ 448000 ∧ t ≤ y ∧ t₂ ≤ 0) ∨
  (448000 ≤ α ∧ α ≤ 500000 ∧ t ≤ 2*y ∧ t₂ ≤ y)

noncomputable def twice (ρ α y t t₂ E : ℝ) : ℝ :=
  let Q := 2*y+t
  2*Q-1000000-t+E+max (1000000-ρ) (500000-Q) +
    max (1000000-ρ) (reflection (1000000-ρ) Q (y+t₂)-(1000000-2*α))

theorem spectralRange (h : layer ρ ν D) (hy : y ≤ D-(α+ν-1000000)+40)
    (hE : E ≤ D+y-(ν-α)) (h2 : 0 ≤ t₂)
    (ht : released ρ α y t t₂) :
    2*E+100 < ν-α ∧ twice ρ α y t t₂ E ≤ -960 := by
  have he := (budget h).1
  have hl := h.1
  have hu := h.2.1
  have hv := h.2.2.1
  have hm : y ≤ 532440-α := by linarith only [he,hy]
  have hn : E ≤ 64840 := by linarith only [he,hm,hE]
  have hg : 7/64*(2*y+t-(y+t₂)) ≤ (1000000-ρ) := by
    rcases ht with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> linarith
  have hj : reflection (1000000-ρ) (2*y+t) (y+t₂) ≤ y+t₂+(1000000-ρ) := by
    unfold reflection
    rw [max_eq_left hg]
    exact min_le_right _ _
  constructor
  · rcases ht with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> linarith
  unfold twice
  dsimp
  rcases max_choice ((1000000-ρ):ℝ) (500000-(2*y+t)) with hq|hq <;> rw [hq] <;>
    rcases max_choice ((1000000-ρ):ℝ) (reflection (1000000-ρ) (2*y+t) (y+t₂)-(1000000-2*α))
      with hr|hr <;> rw [hr] <;>
    rcases ht with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> linarith

#print axioms scaled
#print axioms budget
#print axioms widthRange
#print axioms tripleRange
#print axioms mode6
#print axioms mode1
#print axioms spectralRange
end ChenPulse.HB
