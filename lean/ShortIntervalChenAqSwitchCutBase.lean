/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasBits
import ShortIntervalChenNovaVaughan

/-! A single divisor per column suffices. The normalized von Mangoldt
weights on the divisors are a probability measure when p>1. Optimize
a linear functional before imposing the two triangular masks. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenTensor ChenNovaVaughan
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1300000
noncomputable section

def cost (Q : Finset ℕ) (F : MatrixR) (U V : ℕ→ℕ) (y : ℕ→ℝ) (p e : ℕ) :=
  ∑ q∈Q, y q * (μ (p/e):ℝ) *
    (if e < V q+1 then (if p/e < U q+1 then F q p else 0) else 0)

theorem column_decompose (Q : Finset ℕ) (F : MatrixR) (U V : ℕ→ℕ) (y : ℕ→ℝ) (p : ℕ) :
    (∑ q∈Q, y q*(alpha (U q) (V q) p*F q p)) =
      ∑ e∈p.divisors, vonMangoldt e*cost Q F U V y p e := by
  simp only [cost,mul_sum]
  rw [sum_comm (s:=p.divisors)]
  apply sum_congr rfl
  intro q _
  rw [alpha,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal'
    (fun d e => short (U q) (μ : ArithmeticFunction ℝ) d * short (V q) vonMangoldt e),
    sum_mul,mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [short_apply,intCoe_apply,Nat.lt_succ_iff]
  split_ifs <;> ring

theorem column_max (Q : Finset ℕ) (F : MatrixR) (U V : ℕ→ℕ) (y : ℕ→ℝ)
    {p : ℕ} (hp : 0<p) : ∃ e : ℕ,
    (∑ q∈Q, y q*(alpha (U q) (V q) p*F q p)) ≤
      Real.log p * cost Q F U V y p e := by
  have hn : p.divisors.Nonempty := ⟨p,Nat.mem_divisors.mpr ⟨dvd_refl _,hp.ne'⟩⟩
  obtain ⟨e,_,hm⟩ := exists_max_image _ (cost Q F U V y p) hn
  refine ⟨e,?_⟩
  rw [column_decompose,←vonMangoldt_sum,sum_mul]
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hm d hd) vonMangoldt_nonneg

def priced (F : MatrixR) : MatrixR := fun q p => Real.log p * F q p

theorem priced_bound {Q X : Finset ℕ} {F : MatrixR} {N : ℕ} {B : ℝ}
    (hx : X ⊆ Icc 1 N)
    (h : ∀ a : ℕ→ℝ, (∀ p∈X, |a p|≤Real.log N) →
      (∑ q∈Q, |∑ p∈X, a p*F q p|) ≤ B) :
    bounded Q X (priced F) B := by
  intro y b hy hb
  let a (p : ℕ) := b p * Real.log p
  have ha (p : ℕ) (hp : p∈X) : |a p| ≤ Real.log N := by
    obtain ⟨hp',hpn⟩ := mem_Icc.mp (hx hp)
    unfold a
    rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (hb p hp)).trans
      (Real.log_le_log (by exact_mod_cast (show 0<p from hp')) (Nat.cast_le.mpr hpn))
  unfold ChenTensor.test
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (h a ha)
  apply sum_le_sum
  intro q hq
  have he : (∑ p∈X, y q*b p*priced F q p) = y q * ∑ p∈X, a p*F q p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    unfold priced a
    ring
  rw [he,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hy q hq)

#print axioms column_decompose
#print axioms column_max
#print axioms priced_bound
end
end ChenAqRecip
