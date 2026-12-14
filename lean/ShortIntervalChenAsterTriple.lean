/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Strict uniform margins for all shapes of the five-fold identity
on a three-prime family strictly above the square-root level at h=.817. -/
namespace ChenAster.Triple
variable {p r s a b h t z u v w : ℝ}
structure Band (p r s : ℝ) : Prop where
  p₀ : 2998/10000 ≤ p
  p₁ : p ≤ 3002/10000
  r₀ : 618/10000 ≤ r
  r₁ : r ≤ 622/10000
  s₀ : 471/10000 ≤ s
  s₁ : s ≤ 476/10000

lemma size (hp : Band p r s) :
    4087/10000 ≤ p+r+s ∧ p+r+s ≤ 41/100 ∧
    p+3*r < 49999/100000 ∧ s<r ∧ r<1/10 ∧ 1/10<p ∧ p<1/3 := by
  rcases hp with ⟨_,_,_,_,_,_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

noncomputable def price (m l x y t₁ t₂ : ℝ) :=
  2*(x+2*y-m)+max 0 (x+y+t₁-l)+max 0 (x+y+t₂-l)-x/2-y-(t₁+t₂)/2

def passes (m l x y t₁ t₂ : ℝ) : Prop :=
  x-l ≤ -(1/1000) ∧ x+2*y-m-(t₁+t₂) ≤ -(1/1000) ∧
    price m l x y t₁ t₂ ≤ -(1/1000)

lemma price_mono {x y v w : ℝ} (ht : 0≤t) :
    price b a (x-t) y v w ≤ price b a x y v w := by
  have hv := max_le_max (le_refl (0:ℝ))
    (show x-t+y+v-a≤x+y+v-a by linarith)
  have hw := max_le_max (le_refl (0:ℝ))
    (show x-t+y+w-a≤x+y+w-a by linarith)
  unfold price
  linarith only [hv,hw,ht]

theorem middle (hp : Band p r s) (hh : 81699/100000 ≤ a+b)
    (ha : 302/1000≤a) (hu : a≤349/1000) :
    passes b a p (r+s) 0 r := by
  rcases hp with ⟨_,_,_,_,_,_⟩
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  rw [max_eq_right (by linarith : 0≤p+(r+s)+0-a),
      max_eq_right (by linarith : 0≤p+(r+s)+r-a)]
  linarith

theorem balanced (hp : Band p r s) (hh : 81699/100000 ≤ a+b)
    (ha : 349/1000≤a) (hb : a≤b) :
    passes b a (p+s) r r r := by
  rcases hp with ⟨_,_,_,_,_,_⟩
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  by_cases hc : 0≤p+s+r+r-a
  · rw [max_eq_right hc]
    linarith
  rw [max_eq_left (le_of_not_ge hc)]
  linarith

theorem all_type_two (hp : Band p r s) (hh : 81699/100000 ≤ a+b)
    (ha : 302/1000≤a) (hb : a≤b) :
    (passes b a p (r+s) 0 r ∨ passes b a (p+s) r r r) := by
  rcases le_total a (349/1000) with h|h
  · exact Or.inl (middle hp hh ha h)
  exact Or.inr (balanced hp hh h hb)

/-- The three terms after Cauchy on the product of the two longer
dual intervals. z is the exponent of the product frozen before Poisson. -/
theorem all_type_three (hp : Band p r s) (hh : 81699/100000 ≤ h)
    (hu : u≤v) (hv : v≤w) (hs : u+v+w+z=h)
    (hw : w+z≤302/1000) (hz : 2*z≤3*(302/1000)-h) :
    let d:=p+r+s
    let loss:=2*d-h+z
    loss+24/10000 ≤ (d-w)/2 ∧ loss+24/10000 ≤ d/4 ∧
      loss+24/10000 ≤ (2*d-u-v)/2-d/4 := by
  have hd := (size hp).2.1
  dsimp only
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms size
#print axioms all_type_two
#print axioms all_type_three
#print axioms price_mono
end ChenAster.Triple
