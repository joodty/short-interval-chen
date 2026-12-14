/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterCone
import ShortIntervalChenAsterMovingSplit
/-! One short-side difference after freezing one more factor.
The first three ranges can be handled with four actual prime labels. -/
namespace ChenAster.Moving
open ChenAster.Cone
open ChenAster.Triple (price)
set_option maxHeartbeats 1600000

structure Four (p r s v : ℝ) : Prop where
  p₀ : 242/1000 ≤ p
  p₁ : p ≤ 2460/10000
  r₀ : 8/100 ≤ r
  r₁ : r ≤ 849/10000
  s₀ : 26/1000 ≤ s
  s₁ : s ≤ 34/1000
  v₀ : 12/1000 ≤ v
  v₁ : v ≤ 15/1000
  d₀ : 3713/10000 ≤ p+r+s+v
  d₁ : p+r+s+v ≤ 3735/10000
  cap : p+3*r ≤ 4999/10000
  gap₁ : 6*v ≤ 2*p-(p+r+s+v)-8*(2*(p+r+s+v)-7424/10000)-26/10000
  gap₂ : 6*s-8*v ≤ 2*p-(p+r+s+v)-8*(2*(p+r+s+v)-7424/10000)-26/10000

variable {p r s v a b : ℝ}

def once (a b d x t : ℝ) : Prop :=
  x-a ≤ -(1/10000) ∧ ∀ e : ℝ, 0 ≤ e →
    let E := 2*d-x-e-b
    E-t ≤ -(1/10000) ∧
    2*E+1/2000 ≤ (a-(d-x)-t)/2 ∧
    2*E+1/2000 ≤ (d-e)/4 ∧
    2*E+1/2000 ≤ (2*a-d+e)/4

theorem four_actual (hf : Four p r s v) :
    p+3*r < 49999/100000 ∧ p+r+s+3*v < 49999/100000 ∧
    1/10<p ∧ p<1/3 ∧ r<1/10 ∧ s<r ∧ v<s ∧ p+r+s≤3615/10000 := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem four_sample : Four (24595/100000) (8465/100000) (2975/100000) (1315/100000) := by
  constructor <;> norm_num

lemma four_step_1 (hf : Four p r s v) (hh : 7424/10000 ≤ a+b)
    (ha : 2461/10000 ≤ a) (hu : a ≤ p+v+1/10000) :
    once a b (p+r+s+v) (p) s := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  refine ⟨by linarith,?_⟩
  intro e he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma four_step_2 (hf : Four p r s v) (hh : 7424/10000 ≤ a+b)
    (ha : p+v+1/10000 ≤ a) (hu : a ≤ p+s+1/10000) :
    once a b (p+r+s+v) (p+v) s := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  refine ⟨by linarith,?_⟩
  intro e he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma four_step_3 (hf : Four p r s v) (hh : 7424/10000 ≤ a+b)
    (ha : p+s+1/10000 ≤ a) (hu : a ≤ p+s+v+1/10000) :
    once a b (p+r+s+v) (p+s) r := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  refine ⟨by linarith,?_⟩
  intro e he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma four_step_4 (hf : Four p r s v) (hh : 7424/10000 ≤ a+b)
    (ha : p+s+v+1/10000 ≤ a) (hu : a ≤ p+r+1/10000) :
    room b a (p+s+v) r 0 r := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  rw [max_eq_right (by linarith : 0 ≤ p+s+v+r+0-a),
      max_eq_right (by linarith : 0 ≤ p+s+v+r+r-a)]
  linarith

lemma four_step_5 (hf : Four p r s v) (hh : 7424/10000 ≤ a+b)
    (ha : p+r+1/10000 ≤ a) (hb : a ≤ b) :
    room b a (p+r) (s+v) (s+v) (s+v) := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  by_cases h : 0 ≤ p+r+(s+v)+(s+v)-a
  · rw [max_eq_right h]
    linarith
  rw [max_eq_left (le_of_not_ge h)]
  linarith

theorem four_cover (hf : Four p r s v) (hh : 7424/10000 ≤ a+b)
    (ha : 2461/10000 ≤ a) (hb : a ≤ b) :
    once a b (p+r+s+v) p s ∨ once a b (p+r+s+v) (p+v) s ∨
    once a b (p+r+s+v) (p+s) r ∨
    room b a (p+s+v) r 0 r ∨ room b a (p+r) (s+v) (s+v) (s+v) := by
  rcases le_total a (p+v+1/10000) with h|h
  · exact Or.inl (four_step_1 hf hh ha h)
  right
  rcases le_total a (p+s+1/10000) with h'|h'
  · exact Or.inl (four_step_2 hf hh h h')
  right
  rcases le_total a (p+s+v+1/10000) with h''|h''
  · exact Or.inl (four_step_3 hf hh h' h'')
  right
  rcases le_total a (p+r+1/10000) with h₁|h₁
  · exact Or.inl (four_step_4 hf hh h'' h₁)
  exact Or.inr (four_step_5 hf hh h₁ hb)

#print axioms four_actual
#print axioms four_sample
#print axioms four_cover


variable {h d σ₀ u w t : ℝ}

noncomputable def fourLoss (d h σ₀ t : ℝ) := 2*d-h+σ₀+5*t/2

theorem small_band_four (hd : d≤3735/10000) (ht : t≤4/100)
    (hl : t+8712/10000≤h)
    (hs : 2*σ₀≤3*τ h-h) :
    fourLoss d h σ₀ t ≤ -(5/1000) := by
  unfold τ at hs
  unfold fourLoss
  linarith

theorem large_band_four (hd : d≤3735/10000) (hn : 3713/10000≤d)
    (hh : h≤100001/100000) (ht : 4/100<t)
    (hl : t+8712/10000≤h) (hs : 2*σ₀≤3*τ h-h)
    (hz : 0≤σ₀) (hu : u≤v) (hv : v≤w) (hw : w+σ₀≤τ h) (he : u+v+w+σ₀=h) :
    let U:=d+t-u
    let B:=2*(d+t)-v-w
    let V:=1/50
    let E:=fourLoss d h σ₀ t
    35/1000≤d+t-w ∧ E+3/1000 ≤ (U+σ₀+V)/2 ∧
    E+4/1000 ≤ d/4+t/2-V ∧ E+7/1000 ≤ B/2-d/4+t/2-V ∧
    E+9/100 ≤ (U+σ₀+V+B)/2-d/4 := by
  unfold τ at hs hw
  dsimp only [fourLoss]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms small_band_four
#print axioms large_band_four
end ChenAster.Moving
