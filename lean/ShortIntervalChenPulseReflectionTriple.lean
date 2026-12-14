/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenHourPairsScale

/-!
Three smooth factors. Scalar implications T2 through T4 of PulseTriple.
No trace-function or smooth Poisson estimates are encoded here.
-/
namespace ChenPulse.ReflectionTriple
set_option maxHeartbeats 500000
variable {d L μ σ s δ τ D u v w : ℝ}

def cost (d L μ σ s δ : ℝ) : Prop :=
  let ρ := 2*(d+L)-μ+σ
  let B := 3*(d+L)-μ+σ
  ρ-(s+σ)/2 ≤ -δ ∧ ρ-(s+d)/2 ≤ -δ ∧ ρ+(d+s+L)/4-B/2 ≤ -δ

theorem sufficient (hl : 4*(d+L)-2*μ+2*σ-min d σ+2*δ ≤ s)
    (hu : s+4*δ ≤ 2*μ-2*σ-3*(d+L)) :
    cost d L μ σ s δ := by
  unfold cost
  dsimp
  refine ⟨?_,?_,?_⟩
  · linarith [min_le_right d σ]
  · linarith [min_le_left d σ]
  · linarith

theorem width (hs : σ ≤ d)
    (hl : 4*(d+L)-2*μ+σ+2*δ ≤ s)
    (hu : s ≤ 4*(d+L)-2*μ+σ+2*δ+(D-d))
    (h : 7*(d+L)+3*σ+(D-d)+6*δ ≤ 4*μ) :
    cost d L μ σ s δ := by
  apply sufficient
  · rw [min_eq_right hs]
    linarith only [hl]
  · linarith

theorem three (h : u+v+w+σ=μ) (hu : u+σ ≤ τ) (hv : v+σ ≤ τ)
    (hw : w+σ ≤ τ) (hD : d ≤ D)
    (hbudget : 14*(D+L)+9*τ+12*δ ≤ 11*μ) :
    7*(d+L)+3*σ+(D-d)+6*δ ≤ 4*μ := by
  linarith

theorem at_target :
    cost (3757/10000) (183/1000) 1 0 (265/1000) (14/1000) := by
  apply sufficient <;> norm_num

#print axioms sufficient
#print axioms width
#print axioms three
#print axioms at_target
end ChenPulse.ReflectionTriple
