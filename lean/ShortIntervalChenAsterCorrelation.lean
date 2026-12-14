/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
Weighted correlations of a finite family of columns, followed by a
large sieve estimate on the opposite side. The Gram expansion follows
the finite-sum identities in ShortIntervalChenPrismInvEnergy.lean and
ShortIntervalChenAtlasGram.lean.
-/
namespace ChenAster
open Finset
open scoped ComplexConjugate

variable {α β ι κ : Type*}

lemma correlation_expansion (J : Finset ι) (U : Finset α)
    (A : α → ι → ℂ) (w : α → ℂ) :
    ((∑ j ∈ J, ‖∑ u ∈ U, w u * A u j‖^2 : ℝ) : ℂ) =
      ∑ v ∈ U, ∑ u ∈ U, (w v * conj (w u)) *
        (∑ j ∈ J, A v j * conj (A u j)) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
    sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

/-- Each vertex is charged the absolute sum of its correlations inside U.
The norm is taken after the sum over j. -/
theorem correlation_energy (J : Finset ι) (U : Finset α)
    (A : α → ι → ℂ) (w : α → ℂ) {C M : ℝ}
    (hw : ∀ v ∈ U, ‖w v‖ ≤ C)
    (hM : ∀ v ∈ U, (∑ u ∈ U, ‖∑ j ∈ J, A v j * conj (A u j)‖) ≤ M) :
    (∑ j ∈ J, ‖∑ u ∈ U, w u * A u j‖^2) ≤ (U.card : ℝ) * C^2 * M := by
  have he := congrArg (fun z : ℂ => ‖z‖) (correlation_expansion J U A w)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _)] at he
  rw [he, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun v hv => ?_
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hM v hv) (sq_nonneg C))
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, sq C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hw v hv) (hw u hu) (norm_nonneg _) ((norm_nonneg _).trans (hw v hv)))
    (norm_nonneg _)

/-- Each v may use a different finite neighbor set. No symmetry of the
neighbor relation and no common frequency list are required. -/
theorem correlation_sieve (J : Finset ι) (T : Finset κ) (V : Finset β)
    (U : β → Finset α) (A : α → ι → ℂ) (B : β → κ → ℂ) (w : β → α → ℂ)
    {L K C M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hK : ∀ v ∈ V, ((U v).card : ℝ) ≤ K)
    (hw : ∀ v ∈ V, ∀ u ∈ U v, ‖w v u‖ ≤ C)
    (hc : ∀ v ∈ V, ∀ x ∈ U v, (∑ u ∈ U v, ‖∑ j ∈ J, A x j * conj (A u j)‖) ≤ M)
    (hs : ∀ z : β → ℂ, (∑ k ∈ T, ‖∑ v ∈ V, z v * B v k‖^2) ≤
      L * ∑ v ∈ V, ‖z v‖^2) :
    (∑ j ∈ J, ∑ k ∈ T,
      ‖∑ v ∈ V, (∑ u ∈ U v, w v u * A u j) * B v k‖^2) ≤
      L * V.card * K * C^2 * M := by
  refine (sum_le_sum fun j _ => hs (fun v => ∑ u ∈ U v, w v u * A u j)).trans ?_
  rw [← mul_sum, sum_comm]
  have hv : ∀ v ∈ V, (∑ j ∈ J, ‖∑ u ∈ U v, w v u * A u j‖^2) ≤ K * C^2 * M := by
    intro v hv
    apply (correlation_energy J (U v) A (w v) (hw v hv) (hc v hv)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK v hv)
      (sq_nonneg C)) hM
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hv) hL).trans_eq
  rw [sum_const, nsmul_eq_mul]
  ring

#print axioms correlation_energy
#print axioms correlation_sieve
end ChenAster
