/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterCone

/-! Five ordered prime bands. The three smaller factors generate eight
actual choices for the first common factor in dispersion. -/
namespace ChenAster.Moving
open ChenAster.Cone
open ChenAster.Triple (price)
set_option maxHeartbeats 2000000

structure Five (p r s v u : ℝ) : Prop where
  p₀ : 24549/100000 ≤ p
  p₁ : p ≤ 24551/100000
  r₀ : 8409/100000 ≤ r
  r₁ : r ≤ 8411/100000
  s₀ : 2399/100000 ≤ s
  s₁ : s ≤ 2401/100000
  v₀ : 1199/100000 ≤ v
  v₁ : v ≤ 1201/100000
  u₀ : 599/100000 ≤ u
  u₁ : u ≤ 601/100000

def picks (p s v u x : ℝ) : Prop :=
  x=p ∨ x=p+u ∨ x=p+v ∨ x=p+v+u ∨ x=p+s ∨ x=p+s+u ∨ x=p+s+v ∨ x=p+s+v+u

variable {p r s v u d a b x e : ℝ}

theorem size_five (hf : Five p r s v u) :
    3715/10000 ≤ p+r+s+v+u ∧ p+r+s+v+u ≤ 3717/10000 ∧
    p+3*r < 49999/100000 ∧ p+r+s+3*v < 49999/100000 ∧
    1/10 < p ∧ p < 1/3 ∧ r < 1/10 ∧ s < r ∧ v < s ∧ u < v ∧ 1/200 < u := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_,_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem choose_short (hf : Five p r s v u) (ha : 2461/10000 ≤ a) (hb : a ≤ 288/1000) :
    ∃ x, picks p s v u x ∧ 245/1000 ≤ x ∧ 1/10000 ≤ a-x ∧ a-x ≤ 62/10000 := by
  rcases hf with ⟨hp,hp',hr,hr',hs,hs',hv,hv',hu,hu'⟩
  clear hr hr'
  by_cases h0 : a < p+u+1/10000
  · refine ⟨p,by simp [picks],?_,?_,?_⟩ <;> linarith
  by_cases h1 : a < p+v+1/10000
  · refine ⟨p+u,by simp [picks],?_,?_,?_⟩ <;> linarith
  by_cases h2 : a < p+v+u+1/10000
  · refine ⟨p+v,by simp [picks],?_,?_,?_⟩ <;> linarith
  by_cases h3 : a < p+s+1/10000
  · refine ⟨p+v+u,by simp [picks],?_,?_,?_⟩ <;> linarith
  by_cases h4 : a < p+s+u+1/10000
  · refine ⟨p+s,by simp [picks],?_,?_,?_⟩ <;> linarith
  by_cases h5 : a < p+s+v+1/10000
  · refine ⟨p+s+u,by simp [picks],?_,?_,?_⟩ <;> linarith
  by_cases h6 : a < p+s+v+u+1/10000
  · refine ⟨p+s+v,by simp [picks],?_,?_,?_⟩ <;> linarith
  exact ⟨p+s+v+u,by simp [picks],by linarith,by linarith,by linarith⟩

def shifts (a b d x e : ℝ) : Prop :=
  let H:=2*d-x-e-b
  x-e-a ≤ -(1/10000) ∧ d-e-b ≤ -(1/10000) ∧
    2*H+1/2000 ≤ (a-(d-x))/4 ∧ 2*H+1/2000 ≤ (d-e)/8 ∧
    2*H+1/2000 ≤ (2*a-d+e)/8

theorem shift_margin (hd : 3715/10000 ≤ d) (hd' : d ≤ 3717/10000)
    (hb : 7424/10000 ≤ a+b) (ha : 2461/10000 ≤ a) (ha' : a≤288/1000)
    (hx : 245/1000 ≤ x) (hx' : 1/10000 ≤ a-x) (hx'' : a-x ≤ 62/10000) (he : 0≤e) :
    shifts a b d x e := by
  unfold shifts
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem middle_five (hf : Five p r s v u) (hh : 7424/10000 ≤ a+b)
    (ha : 288/1000 ≤ a) (ha' : a ≤ 331/1000) :
    room b a (p+s+v+u) r 0 r := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_,_⟩
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  rw [max_eq_right (by linarith : 0 ≤ p+s+v+u+r+0-a),
      max_eq_right (by linarith : 0 ≤ p+s+v+u+r+r-a)]
  linarith

theorem high_five (hf : Five p r s v u) (hh : 7424/10000 ≤ a+b)
    (ha : 331/1000 ≤ a) (hb : a ≤ b) :
    room b a (p+r) (s+v+u) (s+v+u) (s+v+u) := by
  rcases hf with ⟨_,_,_,_,_,_,_,_,_,_⟩
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  by_cases hc : 0 ≤ p+r+(s+v+u)+(s+v+u)-a
  · rw [max_eq_right hc];linarith
  rw [max_eq_left (le_of_not_ge hc)]
  linarith

theorem five_cover (hf : Five p r s v u) (hh : 7424/10000 ≤ a+b)
    (ha : 2461/10000 ≤ a) (hb : a ≤ b) :
    (∃ x, picks p s v u x ∧ ∀ e : ℝ, 0≤e → shifts a b (p+r+s+v+u) x e) ∨
    room b a (p+s+v+u) r 0 r ∨ room b a (p+r) (s+v+u) (s+v+u) (s+v+u) := by
  rcases le_total a (288/1000) with h|h
  · obtain ⟨x,hp,hx,hm,hH⟩ := choose_short hf ha h
    have hd := size_five hf
    exact Or.inl ⟨x,hp,fun e he => shift_margin hd.1 hd.2.1 hh ha h hx hm hH he⟩
  right
  rcases le_total a (331/1000) with h'|h'
  · exact Or.inl (middle_five hf hh h h')
  exact Or.inr (high_five hf hh h' hb)

#print axioms size_five
#print axioms choose_short
#print axioms shift_margin
#print axioms five_cover
end ChenAster.Moving
