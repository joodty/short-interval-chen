/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticSawBase

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

noncomputable def pair (Q : Finset ℕ) (f : ℕ→ℕ→ℂ) (p s : ℕ) :=
  ∑ q∈Q, f p q * conj (f s q)

lemma gram (Q X : Finset ℕ) (f : ℕ→ℕ→ℂ) :
    (∑ q∈Q, ‖∑ p∈X, f p q‖^2) ≤ ∑ p∈X,∑ s∈X, ‖pair Q f p s‖ := by
  have he : ((∑ q∈Q, ‖∑ p∈X,f p q‖^2 : ℝ):ℂ) = ∑ p∈X, ∑ s∈X, pair Q f p s := by
    have hc (q : ℕ) : ((‖∑ p∈X,f p q‖^2:ℝ):ℂ) =
        ∑ p∈X, ∑ s∈X, f p q * conj (f s q) := by
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,mul_comm,map_sum,sum_mul]
      simp_rw [mul_sum]
    rw [Complex.ofReal_sum]
    simp_rw [hc]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg
    (sum_nonneg (fun _ _ => sq_nonneg _))] at hn
  rw [hn]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

lemma sum_diagonal {X : Finset ℕ} {F : ℕ→ℕ→ℝ} {T M : ℝ} (hm : 0≤M)
    (hd : ∀ p∈X,F p p ≤ T) (h : ∀ p∈X,∀ s∈X,p≠s → F p s≤M) :
    (∑ p∈X,∑ s∈X,F p s) ≤ X.card*(T+X.card*M) := by
  have hr (p : ℕ) (hp : p∈X) : (∑ s∈X,F p s) ≤ T+X.card*M := by
    rw [←add_sum_erase _ (F p) hp]
    refine add_le_add (hd p hp) ?_
    apply (sum_le_sum (fun s (hs : s∈X.erase p) =>
      h p hp s (mem_of_mem_erase hs) (ne_of_mem_erase hs).symm)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hm
  exact (sum_le_sum hr).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem l1 {Q X : Finset ℕ} {F : ℕ→ℕ→ℂ} {M : ℝ} (hm : 0≤M)
    (hu : ∀ p∈X, ∀ q∈Q, ‖F p q‖≤1)
    (h : ∀ p∈X, ∀ s∈X, p≠s → ‖pair Q F p s‖≤M) :
    (∑ q∈Q, ‖∑ p∈X,F p q‖)^2 ≤ Q.card*(X.card*(Q.card+X.card*M)) := by
  have hc := sum_mul_sq_le_sq_mul_sq Q (fun _ => (1:ℝ)) (fun q => ‖∑ p∈X,F p q‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (gram Q X F).trans
  apply sum_diagonal hm _ h
  intro p hp
  unfold pair
  apply (norm_sum_le _ _).trans
  have he (q : ℕ) (hq : q∈Q) : ‖F p q * conj (F p q)‖ ≤ 1 := by
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_mul (hu p hp q hq) (hu p hp q hq) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  exact (sum_le_sum he).trans_eq (by simp)

#print axioms l1
end ChenAtlasWeil
