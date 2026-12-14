/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterMovingFour

/-! Moving windows with three prime labels. The thresholds refer to
the 0.398 splitting exponent. Only the Type II inequalities are tested. -/
namespace ChenAster.Moving
open ChenAster.Cone (room)
open ChenAster.Triple (price)
set_option maxHeartbeats 1600000

structure Three (p r s : ℝ) : Prop where
  p₀ : 2685/10000 ≤ p
  p₁ : p ≤ 26905/100000
  r₀ : 764/10000 ≤ r
  r₁ : r ≤ 7695/100000
  s₀ : 252/10000 ≤ s
  s₁ : s ≤ 262/10000
  d₀ : 3713/10000 ≤ p+r+s
  d₁ : p+r+s ≤ 3715/10000
  cap : p+3*r ≤ 4999/10000

variable {p r s a b h ζ : ℝ}

theorem three_actual (hf : Three p r s) :
    p+3*r < 49999/100000 ∧ 1/10<p ∧ p<1/3 ∧ r<1/10 ∧ 0<s ∧ s<r ∧
    37124/100000 < p+r+s ∧ p+r+s ≤ 3715/10000 := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem three_sample : Three (2688/10000) (7685/100000) (2575/100000) := by
  constructor <;> norm_num

/-- Distinct from the 0.3749 splitting exponent of the four-label argument. -/
noncomputable def τ₃ (h : ℝ) := 398/1000*h

/-- These two lower bounds use only the upper endpoint for h. -/
theorem three_threshold (hu : h ≤ 100001/100000) (hz : ζ ≤ h-87124/100000) :
    2692/10000 ≤ τ₃ h-ζ ∧ 7424/10000 ≤ h-2*ζ := by
  unfold τ₃
  constructor <;> linarith

lemma three_step_1 (hf : Three p r s) (hh : 7424/10000 ≤ a+b)
    (ha : 2692/10000 ≤ a) (hu : a ≤ p+s+1/10000) :
    once a b (p+r+s) p r := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_⟩
  refine ⟨by linarith,?_⟩
  intro e he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma three_step_2 (hf : Three p r s) (hh : 7424/10000 ≤ a+b)
    (ha : p+s+1/10000 ≤ a) (hu : a ≤ p+r+1/10000) :
    room b a (p+s) r 0 r := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_⟩
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  rw [max_eq_right (by linarith : 0 ≤ p+s+r+0-a),
      max_eq_right (by linarith : 0 ≤ p+s+r+r-a)]
  linarith

lemma three_step_3 (hf : Three p r s) (hh : 7424/10000 ≤ a+b)
    (ha : p+r+1/10000 ≤ a) (hb : a ≤ b) :
    room b a (p+r) s s s := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_⟩
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  by_cases h : 0 ≤ p+r+s+s-a
  · rw [max_eq_right h]
    linarith
  rw [max_eq_left (le_of_not_ge h)]
  linarith

theorem three_cover (hf : Three p r s) (hh : 7424/10000 ≤ a+b)
    (ha : 2692/10000 ≤ a) (hb : a ≤ b) :
    once a b (p+r+s) p r ∨ room b a (p+s) r 0 r ∨ room b a (p+r) s s s := by
  rcases le_total a (p+s+1/10000) with h|h
  · exact Or.inl (three_step_1 hf hh ha h)
  right
  rcases le_total a (p+r+1/10000) with h'|h'
  · exact Or.inl (three_step_2 hf hh h h')
  exact Or.inr (three_step_3 hf hh h' hb)

theorem three_moving (hf : Three p r s) (hu : h ≤ 100001/100000)
    (hz : ζ ≤ h-87124/100000) (hh : h-2*ζ ≤ a+b)
    (ha : τ₃ h-ζ ≤ a) (hb : a ≤ b) :
    once a b (p+r+s) p r ∨ room b a (p+s) r 0 r ∨ room b a (p+r) s s s := by
  obtain ⟨ha',hh'⟩ := three_threshold hu hz
  exact three_cover hf (hh'.trans hh) (ha'.trans ha) hb

#print axioms three_actual
#print axioms three_sample
#print axioms three_threshold
#print axioms three_step_1
#print axioms three_step_2
#print axioms three_step_3
#print axioms three_cover
#print axioms three_moving
end ChenAster.Moving
