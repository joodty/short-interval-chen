/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPulseReflectionHB

/-!
Passing from actual divisor lengths to the three prices. This complements
select_price. Selection of the divisors and arithmetic estimates are separate.
-/
namespace ChenPulse.ReflectionHB
variable {h ν D α d x y t t₂ z T T₂ : ℝ}
set_option maxHeartbeats 1000000

structure Support (h ν D α d x y : ℝ) : Prop where
  regime : Regime h ν D
  lower : 3937/10000 ≤ α
  upper : α ≤ 1/2
  low : ν-1/2-1/100000 ≤ d
  top : d ≤ D
  split : d = x+y
  reserved : x ≤ α+ν-1-4/100000
  cap : y ≤ ycap ν D α

lemma lengths (hs : Support h ν D α d x y) :
    3/100000 ≤ y ∧ 2*(d+y-(ν-α)) < ν-α := by
  have hz := (high hs.regime hs.lower hs.upper).1
  obtain ⟨hr,hl,hu,hd,hD,hxy,hx,hy⟩ := hs
  unfold ycap at hy
  constructor <;> linarith

lemma ordinary (hs : Support h ν D α d x y) (hm : α ≤ mid h)
    (ht : y/2 ≤ t) (hT : t ≤ 2*y/3) :
    d+y-(ν-α)+3/100000 < t ∧ t ≤ 2*ycap ν D α/3 := by
  have hz := (sixth hs.regime hs.lower hm).1
  obtain ⟨hr,hl,hu,hd,hD,hxy,hx,hy⟩ := hs
  constructor
  · unfold ycap at hy
    linarith
  · linarith

lemma exceptional (hs : Support h ν D α d x y) (hm : α ≤ mid h)
    (hz : 2*y/3 < z) (hp : z ≤ D/5) :
    d+y-(ν-α)+9/100000 < 2*(y-z) ∧
    2*(y-z) ≤ 2*ycap ν D α/3 ∧ y-z ≤ ycap ν D α/3 := by
  have hk := (sixth hs.regime hs.lower hm).2.1
  obtain ⟨hr,hl,hu,hd,hD,hxy,hx,hy⟩ := hs
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma one_full (hs : Support h ν D α d x y) (hm : mid h ≤ α)
    (hα : α ≤ 448/1000) : d+y-(ν-α)+1/10000 < y := by
  have hk := (first hs.regime hm hα).1
  linarith [hs.top]

lemma both_full (hs : Support h ν D α d x y) :
    d+y-(ν-α)+4/100000 ≤ 2*y := by
  linarith [hs.split,hs.reserved,hs.upper]

lemma price_upper (hs : Support h ν D α d x y) (ht : t ≤ T)
    (ht₂ : t₂ ≤ T₂) :
    let Q := 2*y+t
    let K := 1-h
    2*Q-1-t+(d+y-(ν-α))+max K (1/2-Q)+
      max K (K+y+t₂-((ν-α)-(α+ν-1))) ≤ price h ν D α T T₂ := by
  have hY := hs.cap
  have hE : d+y-(ν-α) ≤ 2*D-(2*ν-1)+4/100000 := by
    unfold ycap at hY
    linarith [hs.top]
  have hleft : max (1-h) (1/2-(2*y+t)) ≤
      max (1-h) (1/2-(2*ycap ν D α+T)) + (2*ycap ν D α+T-(2*y+t)) := by
    apply max_le
    · linarith [le_max_left (1-h) (1/2-(2*ycap ν D α+T))]
    · linarith [le_max_right (1-h) (1/2-(2*ycap ν D α+T))]
  have hright : max (1-h) (1-h+y+t₂-((ν-α)-(α+ν-1))) ≤
      max (1-h) (1-h+ycap ν D α+T₂-((ν-α)-(α+ν-1))) :=
    max_le_max le_rfl (by linarith)
  unfold price
  dsimp only
  linarith

/-- A limitation of testing the entire HB corner by the two uniform sufficient
conditions. This is not a necessary condition for prime distribution. -/
theorem uniform_barrier {τ Y T E L₁ L₂ : ℝ}
    (hy : D-(τ-183/1000) ≤ Y)
    (he : E = D+Y-(817/1000-τ))
    (ht : E ≤ T)
    (h₁ : 183/1000 ≤ L₁) (h₂ : 183/1000 ≤ L₂)
    (hp : 2*(2*Y+T)-1-T+E+L₁+L₂ < 0)
    (h3 : 14*(D+183/1000)+9*τ < 11) :
    2*D-2925/10000 < τ ∧ D < 345953125/1000000000 := by
  constructor <;> linarith

#print axioms uniform_barrier
#print axioms lengths
#print axioms ordinary
#print axioms exceptional
#print axioms one_full
#print axioms both_full
#print axioms price_upper
end ChenPulse.ReflectionHB
