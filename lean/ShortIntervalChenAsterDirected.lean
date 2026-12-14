/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterConductor
import ShortIntervalChenAsterCorrelation

/-! The directed version requires only one bound on the number of neighbours.
Only the two point correlation at large conductor and one large sieve are inputs. -/
namespace ChenAster
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
variable {α β ι κ : Type*}

theorem directed (J : Finset ι) (T : Finset κ) (V : Finset β)
    (U : β → Finset α) (A : α → ι → ℂ) (B : β → κ → ℂ) (w : β → α → ℂ)
    (ν : α → ℚ) {L C M m : ℝ} {K Q : ℕ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hinj : ∀ v ∈ V, Set.InjOn ν (U v))
    (hr : ∀ v ∈ V, ∀ u ∈ U v, 0 ≤ ν u ∧ ν u < 1)
    (hK : ∀ v ∈ V, (U v).card ≤ K)
    (hw : ∀ v ∈ V, ∀ u ∈ U v, ‖w v u‖ ≤ C)
    (hc : ∀ v ∈ V, ∀ x ∈ U v, ∀ u ∈ U v, ‖∑ j ∈ J, A x j * conj (A u j)‖ ≤ M)
    (hf : ∀ v ∈ V, ∀ x ∈ U v, ∀ u ∈ U v, Q < (ν x - ν u).den →
      ‖∑ j ∈ J, A x j * conj (A u j)‖ ≤ m)
    (hs : ∀ z : β → ℂ, (∑ k ∈ T, ‖∑ v ∈ V, z v * B v k‖^2) ≤
      L * ∑ v ∈ V, ‖z v‖^2) :
    (∑ j ∈ J, ∑ k ∈ T,
      ‖∑ v ∈ V, (∑ u ∈ U v, w v u * A u j) * B v k‖^2) ≤
      L * V.card * K * C^2 * ((Q:ℝ)^2*M + K*m) := by
  refine correlation_sieve J T V U A B w hL (by positivity)
    (fun v hv => Nat.cast_le.mpr (hK v hv)) hw ?_ hs
  intro v hv x hx
  exact conductor_sum (fun u => ∑ j ∈ J, A x j * conj (A u j))
    (hinj v hv) (hr v hv) (hr v hv x hx) (hK v hv) hM hm (hc v hv x hx) (hf v hv x hx)

#print axioms directed
end ChenAster
