/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenHourPairsScale

/-!
Scalar part of Chen-20261214-PulseReflection, equations P1, P7, P8 and P9.
The analytic Poisson and Kloosterman estimates are not assumed to be verified here.
-/
namespace ChenPulse.ReflectionScale
set_option maxHeartbeats 600000
variable {α ζ a b x y d D δ e t ρ : ℝ}

/-- Saving in each exponent of the normalized second square. -/
def Cost (α ζ b d y e t ρ : ℝ) : Prop :=
  let E := d+y-b-e
  E - t ≤ -ρ ∧
  2*E - (d-e+y+t)/2 ≤ -ρ ∧
  2*E + (d-e+y+t+ζ)/2 - α ≤ -ρ

/-- Nonnegative exponent of the Möbius divisor only lowers the cost. -/
lemma cost (he : 0 ≤ e)
    (ht : d+y-b+ρ ≤ t)
    (hz : 4*(d+y-b)+2*ρ ≤ d+y+t)
    (hl : 4*(d+y-b)+d+y+t+ζ+2*ρ ≤ 2*α) :
    Cost α ζ b d y e t ρ := by
  unfold Cost
  dsimp
  constructor
  · linarith
  constructor <;> linarith

structure Box (α ζ a b x y d D δ : ℝ) : Prop where
  dim : a = α-ζ
  ordered : a ≤ b
  split : x+y=d
  mod : d ≤ D
  xcap : x ≤ a-δ
  ycap : y ≤ D-a+δ

lemma one (h : Box α ζ a b x y d D δ) (he : 0 ≤ e)
    (ht : D+ρ ≤ b)
    (hz : 5*D+2*δ+2*ρ ≤ 4*b+2*a)
    (hl : 11*D+6*δ+2*ρ ≤ 4*(a+b)+4*a+ζ) :
    Cost α ζ b d y e y ρ := by
  obtain ⟨ha,hab,hxy,hd,hx,hy⟩ := h
  apply cost he <;> linarith

lemma two (h : Box α ζ a b x y d D δ) (he : 0 ≤ e)
    (ht : ρ ≤ δ)
    (hz : 4*D+δ+2*ρ ≤ 4*b+a)
    (hl : 12*D+7*δ+2*ρ ≤ 4*(a+b)+5*a+ζ) :
    Cost α ζ b d y e (2*y) ρ := by
  obtain ⟨ha,hab,hxy,hd,hx,hy⟩ := h
  apply cost he <;> linarith

/-- Uniform balanced reflection between the two endpoints. -/
theorem balanced {h : ℝ} (hh : 817/1000 ≤ h) (_hu : h ≤ 1)
    (hbox : Box (1/2) (1-h) (h-1/2) (h-1/2) x y d D (4/100000)) (he : 0 ≤ e)
    (hc : D ≤ h - 4584/10000) :
    Cost (1/2) (1-h) (h-1/2) d y e (2*y) (4/100000) := by
  apply two hbox he <;> linarith

/-- One-sided example with a shorter coefficient on the n side. -/
theorem unbalanced
    (hbox : Box (4665/10000) (183/1000) (2835/10000) (3505/10000)
      x y d (35/100) (4/100000)) (he : 0 ≤ e) :
    Cost (4665/10000) (183/1000) (3505/10000) d y e y (4/100000) := by
  apply one hbox he <;> norm_num

/-- At full target depth, both sides moving still leave a positive long-frequency cost. -/
theorem obstruction (hx : x ≤ 317/1000) (hxy : x+y=3757/10000) :
    1022/10000 ≤ 2*(3757/10000+y-317/1000) +
      (3757/10000+y+2*y+183/1000)/2 - 1/2 := by
  linarith

#print axioms cost
#print axioms one
#print axioms two
#print axioms balanced
#print axioms unbalanced
#print axioms obstruction
end ChenPulse.ReflectionScale
