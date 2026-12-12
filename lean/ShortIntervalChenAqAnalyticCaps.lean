/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
Necessary inequalities for the high-conductor method of W. Aquila,
"Chen's theorem with a prime below N^0.915", 2612.01170v1, §§5–6.

These are real inequalities at the upper corner of a *proposed* level.
No analytic result from the manuscript is assumed. The tests below keep
only some of its necessary positive margins, so impossibility here rules
out that certificate but does not rule out other distribution theorems.
-/
namespace ChenAqAnalytic
set_option maxHeartbeats 900000

/-- The window exponent is h, the second physical variable has exponent
v, and the outer and terminal modulus caps are r and s. Translation and
frequency subdivision have exponents t and b. The nonnegative costs
δ and ε cover the stride and the padding from division. -/
structure Corner where
  h : ℝ
  v : ℝ
  r : ℝ
  s : ℝ
  δ : ℝ
  ε : ℝ
  t : ℝ
  b : ℝ
  stride : 0 ≤ δ
  padding : 0 ≤ ε
  K : 0 < h + v - 1 - δ - r - ε

namespace Corner
variable (x : Corner)

def d := x.r + x.s
def j := x.v - x.δ - x.ε
def z := x.δ + x.r + 2*x.s + x.v - x.h
noncomputable def g := x.d - (x.h - 1/2)

def Direct (m : ℝ) : Prop :=
  0 < m*x.s - x.z - x.b ∧
  0 < 2*x.j - (x.r+(2+m)*x.s) - 4*x.z - max (1-x.h-x.b) 0

def Translate (p c : ℝ) : Prop :=
  0 < x.j - p - x.t ∧ 0 < x.t - 4*x.z ∧
  0 < 2*x.j - c - 8*x.z - max (1-x.h+p+x.t-x.j-x.b) 0

def Smooth : Prop :=
  0 < 2*x.j - x.d - 4*x.z - max (1-x.h+x.s+x.t-x.j) 0

def General : Prop :=
  x.Direct 1 ∨ x.Direct 2 ∨ x.Translate (2*x.s) x.d ∨ x.Translate x.r (3*x.s)

theorem terminal : 1/2 - x.v + x.g < x.s := by
  unfold g d
  linarith only [x.K,x.stride,x.padding]

theorem expense : 2*x.g < x.z := by
  unfold g d z
  linarith only [x.K,x.stride,x.padding]

theorem j_le : x.j ≤ x.v := by
  unfold j
  linarith only [x.stride,x.padding]

theorem direct_one (h : x.Direct 1) : 12*x.g < 3*x.v - 1 := by
  have hh : x.r + x.s = x.g + x.h - 1/2 := by unfold g d; ring
  linarith only [h.1,h.2,x.terminal,x.expense,x.j_le,hh,le_max_left (1-x.h-x.b) 0]

theorem direct_two (h : x.Direct 2) : 12*x.g < 5*x.v - x.h - 1 := by
  have hh : x.r + x.s = x.g + x.h - 1/2 := by unfold g d; ring
  linarith only [h.2,x.terminal,x.expense,x.j_le,hh,le_max_right (1-x.h-x.b) 0]

theorem moving (h : x.Translate (2*x.s) x.d) : 10*x.g < 3*x.v - 1 := by
  linarith only [h.1,h.2.1,x.terminal,x.expense,x.j_le]

theorem outer (h : x.Translate x.r (3*x.s)) : 19*x.g < 5*x.v - 3/2 := by
  linarith only [h.2.2,x.terminal,x.expense,x.j_le,le_max_right (1-x.h+x.r+x.t-x.j-x.b) 0]

theorem smooth_cost (h : x.Smooth) : x.d + 4*x.z < 2*x.v := by
  unfold Smooth at h
  linarith only [h,x.j_le,le_max_right (1-x.h+x.s+x.t-x.j) 0]

theorem smooth (h : x.Smooth) : 9*x.d < 2*x.v + 8*x.h - 4 := by
  have hu := x.expense
  unfold g at hu
  linarith only [x.smooth_cost h,hu]

/-- This is a cap over the *entire continuous choice* of r, s, b and t. -/
theorem envelope (h : x.General) :
    x.g < max (max ((3*x.v-1)/12) ((5*x.v-x.h-1)/12))
      (max ((3*x.v-1)/10) ((5*x.v-3/2)/19)) := by
  rcases h with h|h|h|h
  · exact lt_max_of_lt_left (lt_max_of_lt_left (by linarith only [x.direct_one h]))
  · exact lt_max_of_lt_left (lt_max_of_lt_right (by linarith only [x.direct_two h]))
  · exact lt_max_of_lt_right (lt_max_of_lt_left (by linarith only [x.moving h]))
  · exact lt_max_of_lt_right (lt_max_of_lt_right (by linarith only [x.outer h]))

theorem balanced (h : x.General) (hv : x.v = 1/3) (hh : 2/3 ≤ x.h) :
    x.d < x.h - 1/2 + 1/114 := by
  have he := x.envelope h
  unfold g at he
  rcases lt_max_iff.mp he with hi|hi <;> rcases lt_max_iff.mp hi with hi|hi <;>
    linarith only [hv,hh,hi]

theorem reflected_origin (h : x.General) (hv : x.v ≤ 1/2) (hh : x.h = 817/1000) :
    x.d < 4487/12000 := by
  have he := x.envelope h
  unfold g at he
  rcases lt_max_iff.mp he with hi|hi <;> rcases lt_max_iff.mp hi with hi|hi <;>
    linarith only [hv,hh,hi]

theorem reflected_moving (h : x.General) (hv : x.v ≤ 1/2) (hh : x.h = 697/800) :
    x.d < 697/800 - 1/2 + 1/19 := by
  have he := x.envelope h
  unfold g at he
  rcases lt_max_iff.mp he with hi|hi <;> rcases lt_max_iff.mp hi with hi|hi <;>
    linarith only [hv,hh,hi]

/-- A mark a must fit in at least one capacity. In this case K>0
rules out the outer capacity, so the smooth estimate is more expensive. -/
theorem smooth_mark (h : x.Smooth) {a : ℝ} (ha : a ≤ max x.r x.s)
    (hr : x.h+x.v-1 ≤ a) : 5*x.d < 4*x.h-2*x.v-4*a := by
  have hs : a ≤ x.s := by
    rcases le_max_iff.mp ha with hi|hi
    · linarith only [hi,hr,x.K,x.stride,x.padding]
    · exact hi
  have hx := x.smooth_cost h
  unfold d z at *
  linarith only [hx,hs,x.stride]

theorem moving_smooth_mark (h : x.Smooth)
    (hl : 310494/1000000 ≤ x.v) (hu : x.v ≤ 379006/1000000)
    (hh : x.h = 697/800) (ha : 2835/10000 ≤ max x.r x.s) :
    x.d < 346003/1000000 := by
  linarith only [hl,hh,x.smooth_mark h ha (by linarith only [hh,hu])]

/-- For the prime-side scale Y = N^.817 the mark b=.2835 must fit
at a relative exponent a=b/.817, even granting a full-length window. -/
theorem origin_smooth_mark (h : x.Smooth) (hv : x.v = 1/3)
    (hh : x.h ≤ 1) (ha : (2835/10000)/(817/1000) ≤ max x.r x.s) :
    x.d < 39/100 := by
  linarith only [hv,hh,x.smooth_mark h ha (by linarith only [hh,hv])]

end Corner

/-- Exponent test in §3.1 after fixing all but the largest prime.
The height is N^w and the available prime length has exponent h+w-1. -/
def FrozenFits (h w θ ε f : ℝ) : Prop := θ*w + ε*w + f ≤ h+w-1

theorem frozen_obstruction {h w θ ε f : ℝ} (hw : 0 ≤ w)
    (he : 0 ≤ ε) (hf : 0 ≤ f) (hp : FrozenFits h w θ ε f) :
    1-h ≤ (1-θ)*w := by
  unfold FrozenFits at hp
  linarith only [hp,mul_nonneg he hw,hf]

theorem frozen_origin {w ε f : ℝ} (hw : 0 ≤ w) (he : 0 ≤ ε) (hf : 0 ≤ f)
    (hp : FrozenFits (817/1000) w (7/12) ε f) : 4392/10000 ≤ w := by
  linarith only [frozen_obstruction hw he hf hp]

theorem frozen_moving {w ε f : ℝ} (hw : 0 ≤ w) (he : 0 ≤ ε) (hf : 0 ≤ f)
    (hp : FrozenFits (697/800) w (7/12) ε f) : 309/1000 ≤ w := by
  linarith only [frozen_obstruction hw he hf hp]

theorem frozen_even_sqrt {w ε f : ℝ} (hw : 0 ≤ w) (he : 0 ≤ ε) (hf : 0 ≤ f)
    (hp : FrozenFits (817/1000) w (1/2) ε f) : 366/1000 ≤ w := by
  linarith only [frozen_obstruction hw he hf hp]

#print axioms Corner.envelope
#print axioms Corner.balanced
#print axioms Corner.reflected_origin
#print axioms Corner.reflected_moving
#print axioms Corner.moving_smooth_mark
#print axioms Corner.origin_smooth_mark
#print axioms frozen_origin
#print axioms frozen_moving
#print axioms frozen_even_sqrt
end ChenAqAnalytic
