/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterMovingFour
/-! Costs for one difference with an extra divisor of the common column
included in the step. The two chosen parts need not be disjoint. -/
namespace ChenAster.Blocks
open ChenAster.Cone ChenAster.Triple
set_option maxHeartbeats 1600000
variable {a b d x t u : ℝ}

def step (a b d x t u : ℝ) : Prop :=
  x-a ≤ -(1/10000) ∧ 1/100 ≤ t ∧ 0 ≤ u ∧ u ≤ d-x ∧
  1/20 ≤ a-(d-x)-t-u ∧
  ∀ e : ℝ, 0 ≤ e →
    let E := 2*d-x-e-b
    E-t ≤ -(1/10000) ∧
    2*E+1/2000 ≤ (a-(d-x)-t-u)/2 ∧
    2*E+1/2000 ≤ (d-e-u)/4 ∧
    2*E+1/2000 ≤ (2*a-d+e+u)/4

lemma origin_step (hd : 40840/100000 ≤ d) (hu : d ≤ 41750/100000)
    (ha : 29500/100000 ≤ a) (hb : 81699/100000 ≤ a+b)
    (hx : a-674/100000 ≤ x) (hx' : x ≤ a-1/10000)
    (ht : 2485/100000 ≤ t) (ht' : t ≤ 3149/100000)
    (hw : 2750/100000 ≤ u) (hw' : u ≤ 3414/100000)
    (ha' : a ≤ 31000/100000) : step a b d x t u := by
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro e he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma origin_middle (hd : 40840/100000 ≤ d) (hu : d ≤ 41750/100000)
    (ha : 31000/100000 ≤ a) (hb : 81699/100000 ≤ a+b)
    (hx : a-674/100000 ≤ x) (hx' : x ≤ a-1/10000)
    (ht : 2485/100000 ≤ t) (ht' : t ≤ 6400/100000)
    (ha' : a ≤ 36700/100000) : step a b d x t 0 := by
  refine ⟨by linarith,by linarith,le_rfl,by linarith,by linarith,?_⟩
  intro e he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma origin_end (hu : d ≤ 41750/100000)
    (hb : 81699/100000 ≤ a+b) (hab : a ≤ b)
    (hx' : x ≤ a-1/10000)
    (hy : 1/50 ≤ d-x) (hr : d-x ≤ 6400/100000) :
    room b a x (d-x) (d-x) (d-x) := by
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  by_cases h : 0 ≤ x+(d-x)+(d-x)-a
  · rw [max_eq_right h]
    linarith
  rw [max_eq_left (le_of_not_ge h)]
  linarith

lemma moving_step (hd : 37120/100000 ≤ d) (hu : d ≤ 37900/100000)
    (ha : 25810/100000 ≤ a) (hb : 74240/100000 ≤ a+b)
    (hx : a-429/100000 ≤ x) (hx' : x ≤ a-1/10000)
    (ht : 1999/100000 ≤ t) (ht' : t ≤ 2418/100000)
    (hw : 2392/100000 ≤ u) (hw' : u ≤ 2811/100000)
    (ha' : a ≤ 27100/100000) : step a b d x t u := by
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro e he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma moving_middle (hd : 37120/100000 ≤ d) (hu : d ≤ 37900/100000)
    (ha : 27100/100000 ≤ a) (hb : 74240/100000 ≤ a+b)
    (hx : a-429/100000 ≤ x) (hx' : x ≤ a-1/10000)
    (ht : 1999/100000 ≤ t) (ht' : t ≤ 6300/100000)
    (ha' : a ≤ 33600/100000) : step a b d x t 0 := by
  refine ⟨by linarith,by linarith,le_rfl,by linarith,by linarith,?_⟩
  intro e he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma moving_end (hu : d ≤ 37900/100000)
    (hb : 74240/100000 ≤ a+b) (hab : a ≤ b)
    (hx' : x ≤ a-1/10000)
    (hy : 1/50 ≤ d-x) (hr : d-x ≤ 6300/100000) :
    room b a x (d-x) (d-x) (d-x) := by
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  by_cases h : 0 ≤ x+(d-x)+(d-x)-a
  · rw [max_eq_right h]
    linarith
  rw [max_eq_left (le_of_not_ge h)]
  linarith

variable {h v w σ : ℝ}
theorem origin_three (hd : 4084/10000 ≤ d) (hu : d ≤ 4175/10000)
    (hh : 81699/100000 ≤ h) (h₁ : u≤v) (h₂ : v≤w)
    (hs : u+v+w+σ=h) (hw : w+σ≤295/1000) :
    let cost:=2*d-h+σ
    cost+1/10000 ≤ (d-w)/2 ∧ cost+1/10000 ≤ d/4 ∧
    cost+1/10000 ≤ (2*d-u-v)/2-d/4 := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem moving_lengths {ζ : ℝ} (hh : h ≤ 100001/100000)
    (hz : ζ ≤ h-87124/100000) :
    2581/10000 ≤ 387/1000*h-ζ ∧ 7424/10000 ≤ h-2*ζ := by
  constructor <;> linarith

#print axioms origin_step
#print axioms moving_step
#print axioms origin_middle
#print axioms moving_middle
#print axioms origin_end
#print axioms moving_end
#print axioms origin_three
#print axioms moving_lengths
end ChenAster.Blocks
