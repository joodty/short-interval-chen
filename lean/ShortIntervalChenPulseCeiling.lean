/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Relaxed necessary conditions for a particular continuous cover at
the shortest origin window. These statements do not concern all sieves. -/
namespace ChenPulse.Ceiling
set_option maxHeartbeats 800000
variable {D a b x y t J : ℝ}

/-- The two maxima may be as small as 0.183. -/
def endpoint (b x y t J a : ℝ) : Prop :=
  let Q := 2*y+t
  let E := x+2*y-b
  x ≤ a ∧ E ≤ t ∧ 2*Q-1-t+E+max (183/1000) (1/2-Q)
      +max (183/1000) (J-(b-a)) ≤ 0

theorem relaxed (h : endpoint b x y t J a) (hm : x+y=D) :
    4*D ≤ 3*a+b+317/1000 := by
  unfold endpoint at h
  dsimp at h
  obtain ⟨hx,he,hp⟩ := h
  linarith only [hx,he,hp,hm,le_max_left (183/1000:ℝ) (1/2-(2*y+t)),
    le_max_left (183/1000:ℝ) (J-(b-a))]

/-- At a = the threshold, the three-smooth range is either empty
or its extremal corner must be covered by T3. -/
theorem direct (h : endpoint b x y t J a) (hm : x+y=D)
    (hp : a+b=817/1000)
    (hc : a ≤ (817/1000)/3 ∨ 14*D+9*a ≤ 11*(817/1000)) :
    D ≤ 4403125/10000000 := by
  have he := relaxed h hm
  rcases hc with hs|hs <;> linarith only [he,hp,hs]

theorem reflected (h : endpoint b x y t J a) (hm : x+y=D)
    (hp : a+b=634/1000) (ha : a ≤ b) :
    D ≤ 396250/1000000 := by linarith only [relaxed h hm,hp,ha]

theorem legacy (ha : a ≤ 317/1000)
    (hp : 8*(2*D-634/1000) ≤ D ∨
      12*D ≤ 4*(634/1000)+5*a ∨ 7*D ≤ 4*(634/1000)) :
    D ≤ 396250/1000000 := by
  rcases hp with h|h|h <;> linarith

/-- Even the ideal calculation at level .450 is negative when supplied
with the two directed integral bounds. -/
theorem price {profit mass : ℝ}
    (hp : profit ≤ 433111344674795/100000000000000)
    (hm : 53175023382391/100000000000000 ≤ mass) :
    profit-4*(817/1000)*mass/(396250/1000000) < -(54/1000) := by
  linarith

#print axioms relaxed
#print axioms direct
#print axioms reflected
#print axioms legacy
#print axioms price
end ChenPulse.Ceiling
