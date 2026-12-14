/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenHourPairsScale

/-!
Scalar geometry for PulseReflectionHB. The base parameter h can run
continuously from 0.858 to 0.859. Fees here are twice the V2 exponent.
This does not formalize any analytic number theory or the sieve integral.
-/
namespace ChenPulse.ReflectionHB
set_option maxHeartbeats 1300000

variable {h ν D α d s l : ℝ}

structure Regime (h ν D : ℝ) : Prop where
  lower : 858/1000 ≤ h
  upper : h ≤ 859/1000
  window : h ≤ ν
  growth : D ≤ h-4676/10000 + (92/100)*(ν-h)
  cap : D ≤ 457/1000

noncomputable def level (h ν : ℝ) : ℝ :=
  (h-4676/10000)*min 1 (2*ν-h)/h

lemma actual (hh : 858/1000 ≤ h) (hu : h ≤ 859/1000) (hw : h ≤ ν) :
    Regime h ν (level h ν) := by
  have hp : 0 < h := by linarith
  have hd : 0 ≤ h-4676/10000 := by linarith
  refine ⟨hh,hu,hw,?_,?_⟩
  · unfold level
    apply (div_le_iff₀ hp).mpr
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (2*ν-h)) hd
    have h2 : 0 ≤ (92/100)*h-2*(h-4676/10000) := by linarith
    nlinarith only [h1, mul_nonneg h2 (sub_nonneg.mpr hw)]
  · unfold level
    apply (div_le_iff₀ hp).mpr
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (2*ν-h)) hd
    linarith

noncomputable def mid (h : ℝ) : ℝ := 4025/10000-(h-858/1000)/2
noncomputable def ycap (ν D α : ℝ) : ℝ := D-(α+ν-1)+4/100000

noncomputable def price (h ν D α t t₂ : ℝ) : ℝ :=
  let Y := ycap ν D α
  let Q := 2*Y+t
  let E := 2*D-(2*ν-1)+4/100000
  let K := 1-h
  2*Q-1-t+E+max K (1/2-Q)+max K (K+Y+t₂-((ν-α)-(α+ν-1)))

lemma bounds (hr : Regime h ν D) :
    ν-D-3937/10000 ≥ 739/10000 ∧
    2*D/3 < (2*ν-1)/2-2/10000 ∧
    D/3+1/10000 < 3937/10000+ν-1 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma triple (hr : Regime h ν D) (hd : d ≤ D) (hd' : h-50001/100000 ≤ d)
    (hs : s ≤ (3*(3937/10000)-1)/2) (hl : l ≤ 1-ν) :
    max 0 (4*(d+l)-2+s) + (D-d) + 155/100000 ≤ min d (2-2*s-3*(d+l)) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr
  apply le_min <;> rcases max_choice (0:ℝ) (4*(d+l)-2+s) with hk|hk <;>
    rw [hk] <;> linarith

lemma high (hr : Regime h ν D) (hl : 3937/10000 ≤ α) (hu : α ≤ 1/2) :
    2*(2*D-(2*ν-1)+4/100000) < ν-α-1/10000 ∧
    7*(2*ycap ν D α) < 64*(1-h) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr
  unfold ycap
  constructor <;> linarith

lemma sixth (hr : Regime h ν D) (hl : 3937/10000 ≤ α) (hu : α ≤ mid h) :
    3*D < (2*ν-1)+(ν-α)-1/10000 ∧
    2*D/5+5/100000 < (ν-α)-(α+ν-1) ∧
    price h ν D α (2*ycap ν D α/3) (ycap ν D α/3) ≤ -(3706/1000000) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr
  unfold mid at hu
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  dsimp
  unfold ycap
  simp only [max_def]
  split_ifs <;> linarith

lemma first (hr : Regime h ν D) (hl : mid h ≤ α) (hu : α ≤ 448/1000) :
    D+1/10000 < ν-α ∧
    price h ν D α (ycap ν D α) 0 ≤ -(96/100000) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr
  unfold mid at hl
  refine ⟨by linarith,?_⟩
  unfold price
  dsimp
  unfold ycap
  simp only [max_def]
  split_ifs <;> linarith

lemma zeroth (hr : Regime h ν D) (hl : 448/1000 ≤ α) (_hu : α ≤ 1/2) :
    price h ν D α (2*ycap ν D α) (ycap ν D α) ≤ -(594/10000) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr
  unfold price
  dsimp
  unfold ycap
  simp only [max_def]
  split_ifs <;> linarith

/-- All short-side positions have a verified upper bound on the chosen
twice-exponent price. Existence of the corresponding divisors is separate. -/
theorem select_price (hh : 858/1000 ≤ h) (hu : h ≤ 859/1000) (hw : h ≤ ν)
    (hl : 3937/10000 ≤ α) (ha : α ≤ 1/2) :
    let D := level h ν
    let Y := ycap ν D α
    let T := if α ≤ mid h then 2*Y/3 else if α ≤ 448/1000 then Y else 2*Y
    let T₂ := if α ≤ mid h then Y/3 else if α ≤ 448/1000 then 0 else Y
    price h ν D α T T₂ ≤ -(96/100000) := by
  have hr := actual hh hu hw
  dsimp only
  split_ifs with H H'
  · exact (sixth hr hl H).2.2.trans (by norm_num)
  · exact (first hr (le_of_not_ge H) H').2
  · exact (zeroth hr (le_of_not_ge H') ha).trans (by norm_num)

#print axioms select_price
#print axioms actual
#print axioms bounds
#print axioms triple
#print axioms high
#print axioms sixth
#print axioms first
#print axioms zeroth
end ChenPulse.ReflectionHB
