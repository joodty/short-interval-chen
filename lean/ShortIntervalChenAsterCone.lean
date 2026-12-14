/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterTriple

/-! A region of exponents rather than isolated boxes. All three margins are
uniform on the closed region. The underlying analytic estimates are separate. -/
namespace ChenAster.Cone
open ChenAster.Triple
variable {p r s a b h u v w z : ℝ}

def room (m l x y t₁ t₂ : ℝ) : Prop :=
  x-l  ≤  -(1/10000) ∧ x+2*y-m-(t₁+t₂)  ≤  -(1/10000) ∧
    price m l x y t₁ t₂  ≤  -(1/10000)

structure Region (p r s : ℝ) : Prop where
  p₀ : 20/100  ≤  p
  p₁ : p  ≤  3019/10000
  s₀ : 1/1000  ≤  s
  sep : s+1/10000  ≤  r
  r₁ : r  ≤  1/10
  test : p+3*r  ≤  4999/10000
  lo : 4086/10000  ≤  p+r+s
  hi : p+r+s  ≤  4119/10000
  diag : 2*(p+r+s)+s-r  ≤  81679/100000
  shared : 7*(p+r+s)+3*(r+s)+r  ≤  326776/100000
  full : 7*(p+r+s)+5*r  ≤  326776/100000

theorem phase_one (hc : Region p r s) (hh : 81699/100000  ≤  a+b)
    (ha : 302/1000  ≤  a) (hb : a  ≤  p+s+1/10000) :
    room b a p (r+s) 0 r := by
  rcases hc with ⟨hp,hq,hs,hr,hu,ht,hl,hd,hi,hj,hk⟩
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  rw [max_eq_right (by linarith : 0  ≤  p+(r+s)+0-a),
      max_eq_right (by linarith : 0  ≤  p+(r+s)+r-a)]
  linarith

theorem phase_two (hc : Region p r s) (hh : 81699/100000  ≤  a+b)
    (ha : p+s+1/10000  ≤  a) (hb : a  ≤  b) :
    room b a (p+s) r r r := by
  rcases hc with ⟨hp,hq,hs,hr,hu,ht,hl,hd,hi,hj,hk⟩
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  by_cases hz : 0  ≤  p+s+r+r-a
  · rw [max_eq_right hz];linarith
  rw [max_eq_left (le_of_not_ge hz)]
  linarith

theorem two (hc : Region p r s) (hh : 81699/100000  ≤  a+b)
    (ha : 302/1000  ≤  a) (hb : a  ≤  b) :
    room b a p (r+s) 0 r ∨ room b a (p+s) r r r := by
  rcases le_total a (p+s+1/10000) with h|h
  · exact Or.inl (phase_one hc hh ha h)
  exact Or.inr (phase_two hc hh h hb)

theorem three (hc : Region p r s) (hh : 81699/100000  ≤  h)
    (hu : u ≤ v) (hv : v ≤ w) (hs : u+v+w+z=h)
    (hw : w+z ≤ 302/1000) :
    let d:=p+r+s
    let loss:=2*d-h+z
    loss+1/10000  ≤  (d-w)/2 ∧ loss+1/10000  ≤  d/4 ∧
      loss+1/10000  ≤  (2*d-u-v)/2-d/4 := by
  have hd := hc.hi
  dsimp only
  exact ⟨by linarith,by linarith,by linarith⟩

theorem range_one (hp : Band p r s) : Region p r s := by
  rcases hp with ⟨_,_,_,_,_,_⟩
  constructor <;> linarith

theorem range_two (hp : 30186/100000 ≤ p) (hp' : p ≤ 30190/100000)
    (hr : 5830/100000 ≤ r) (hr' : r ≤ 5840/100000)
    (hs : 5116/100000 ≤ s) (hs' : s ≤ 5120/100000) :
    Region p r s ∧ 41132/100000  ≤  p+r+s ∧ p+r+s  ≤  41150/100000 := by
  refine ⟨?_,by linarith,by linarith⟩
  constructor <;> linarith

theorem ceiling (hc : Region p r s) : p+r+s < 41165/100000 := by
  linarith only [hc.diag,hc.p₁,hc.shared]

#print axioms two
#print axioms three
#print axioms range_one
#print axioms range_two
#print axioms ceiling
end ChenAster.Cone
