/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchCutBase

/-! Row-dependent Vaughan cutoffs cost just two binary masks. The
weight transfer spends no additional divisor bound, even at p=1. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenTensor ChenNovaVaughan
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1400000
noncomputable section

theorem linearize (Q : Finset ℕ) (g : ℕ → ℝ) : ∃ y : ℕ → ℝ,
    (∀ q∈Q, |y q|≤1) ∧ (∑ q∈Q, |g q|) = ∑ q∈Q, y q*g q := by
  refine ⟨fun q => if 0≤g q then 1 else -1,?_,?_⟩
  · intro q _
    dsimp only
    split <;> norm_num
  apply sum_congr rfl
  intro q _
  dsimp only
  split
  · rename_i h
    rw [abs_of_nonneg h,one_mul]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]

theorem selected {Q X : Finset ℕ} {F : MatrixR} {k : ℕ} {B : ℝ}
    (hk : Q.card<2^k) (h : bounded Q X (priced F) B)
    (U V : ℕ→ℕ) (y : ℕ→ℝ) (hy : ∀ q∈Q, |y q|≤1) (e : ℕ→ℕ) :
    (∑ p∈X, Real.log p*cost Q F U V y p (e p)) ≤ (k:ℝ)^2*B := by
  have h₁ := h.gt hk (fun q => U q+1) (fun p => p/e p)
  have h₂ := h₁.gt hk (fun q => V q+1) e
  have ht := h₂ y (fun p => (μ (p/e p):ℝ)) hy (fun p _ => mu_le _)
  rw [pow_two,mul_assoc]
  apply le_trans _ ht
  apply le_trans _ (le_abs_self _)
  apply le_of_eq
  simp only [cost,mul_sum,ChenTensor.test]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro p _
  simp only [mask,priced]
  split_ifs <;> ring

theorem cut_alpha {Q X : Finset ℕ} {F : MatrixR} {N k : ℕ} {B : ℝ}
    (hx : X ⊆ Icc 1 N) (hk : Q.card<2^k)
    (h : ∀ a : ℕ→ℝ, (∀ p∈X, |a p|≤Real.log N) →
      (∑ q∈Q, |∑ p∈X, a p*F q p|) ≤ B) (U V : ℕ→ℕ) :
    (∑ q∈Q, |∑ p∈X, alpha (U q) (V q) p*F q p|) ≤ (k:ℝ)^2*B := by
  obtain ⟨y,hy,he⟩ := linearize Q (fun q => ∑ p∈X, alpha (U q) (V q) p*F q p)
  have hm (p : ℕ) (hp : p∈X) := column_max Q F U V y (show 0<p from (mem_Icc.mp (hx hp)).1)
  choose! e he' using hm
  rw [he]
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum he').trans (selected hk (priced_bound hx h) U V y hy e)

theorem scaled_bound {Q X : Finset ℕ} {F : MatrixR} {N : ℕ} {B : ℝ}
    (h : ∀ a : ℕ→ℝ, (∀ p∈X, |a p|≤Real.log N) →
      (∑ q∈Q, |∑ p∈X, a p*F q p|) ≤ B)
    (c : ℕ→ℝ) (hc : ∀ p∈X, |c p|≤Real.log N) :
    bounded Q X (fun q p => c p*F q p) B := by
  intro y b hy hb
  have ha (p : ℕ) (hp : p∈X) : |b p*c p| ≤ Real.log N := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb p hp)).trans (hc p hp)
  unfold ChenTensor.test
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (h (fun p => b p*c p) ha)
  apply sum_le_sum
  intro q hq
  have he : (∑ p∈X, y q*b p*(c p*F q p)) = y q * ∑ p∈X, b p*c p*F q p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [he,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hy q hq)

theorem cut_one {Q X : Finset ℕ} {F : MatrixR} {N k : ℕ} {B : ℝ}
    (_hx : X ⊆ Icc 1 N) (hk : Q.card<2^k)
    (h : ∀ a : ℕ→ℝ, (∀ p∈X, |a p|≤Real.log N) →
      (∑ q∈Q, |∑ p∈X, a p*F q p|) ≤ B) (U : ℕ→ℕ)
    (c : ℕ→ℝ) (hc : ∀ p∈X, |c p|≤Real.log N) :
    (∑ q∈Q, |∑ p∈X.filter (fun p => p≤U q), c p*F q p|) ≤ (k:ℝ)*B := by
  obtain ⟨y,hy,he⟩ := linearize Q (fun q => ∑ p∈X.filter (fun p => p≤U q), c p*F q p)
  have ht := (scaled_bound h c hc).gt hk (fun q => U q+1) id
  apply le_trans _ (ht y (fun _ => 1) hy (by simp))
  apply le_trans _ (le_abs_self _)
  rw [he]
  apply le_of_eq
  simp only [sum_filter,mul_sum,ChenTensor.test,mask,mul_one,id_eq,Nat.lt_succ_iff]

#print axioms cut_alpha
#print axioms cut_one
end
end ChenAqRecip
