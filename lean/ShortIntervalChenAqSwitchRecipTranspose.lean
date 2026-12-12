/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchRecipRow
import ShortIntervalChenAtlasRow

/-! With U = 1 the Vaughan coefficient on the first factor is -1
away from one. Transposing gives the exact j-band with no adjoint
cutoff approximation and preserves the sign of its two endpoints. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenNovaVaughan ChenAqUnit ChenAtlasV
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1400000
noncomputable section

theorem beta_one {n : ℕ} (hn : 1 < n) : beta 1 n = -1 := by
  have hs : short 1 (μ : ArithmeticFunction ℝ) = 1 := by
    ext k
    rw [short_apply,ArithmeticFunction.one_apply]
    by_cases he : k=1
    · simp [he]
    by_cases hz : k=0
    · simp [hz]
    rw [ite_eq_right he,ite_eq_right (show ¬k≤1 by omega)]
  rw [beta,long,hs,sub_mul,one_mul,coe_moebius_mul_coe_zeta]
  change (1 : ArithmeticFunction ℝ) n - (ζ : ArithmeticFunction ℝ) n = -1
  rw [ArithmeticFunction.one_apply,ite_eq_right hn.ne',
    natCoe_apply,zeta_apply_ne (by omega),Nat.cast_one,zero_sub]

def segment (N q L R V W : ℕ) :=
  ∑ p∈Ioc V W, vonMangoldt p * ∑ b∈Ioc (L/p) (R/p), row N q (p*b)

def fractBand (N q L R V W : ℕ) :=
  ∑ p∈(Ioc V W).filter (fun p => p.Coprime q),
    vonMangoldt p * (Int.fract (phase N L p q) - Int.fract (phase N R p q))

theorem transpose (N q L R : ℕ) {V W : ℕ} (hl : L ≤ R) (hv : V ≤ W) (hw : W ≤ L) :
    box L R 1 (R/(V+1)) V (beta 1) vonMangoldt (row N q) -
    box L R 1 (R/(W+1)) W (beta 1) vonMangoldt (row N q) =
      -segment N q L R V W := by
  rw [←typeII,←typeII,
    mul_comm (beta 1) (long V vonMangoldt),mul_comm (beta 1) (long W vonMangoldt),
    convolution,convolution]
  unfold ChenNovaVaughan.box
  simp only [Nat.zero_max,←sum_sub_distrib]
  unfold segment
  rw [←sum_neg_distrib]
  symm
  have hsub : Ioc V W ⊆ Ioc 0 R := by
    intro p hp
    obtain ⟨hl',hu⟩ := mem_Ioc.mp hp
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  apply Eq.trans _ (sum_subset hsub (f:=fun p =>
    ∑ b∈Ioc (L/p) (R/p), (row N q (p*b)*long V vonMangoldt p*beta 1 b -
      row N q (p*b)*long W vonMangoldt p*beta 1 b)) ?_)
  · apply sum_congr rfl
    intro p hp
    obtain ⟨hpv,hpw⟩ := mem_Ioc.mp hp
    have hpp : 0 < p := by omega
    have hpl : 1 ≤ L/p := (Nat.le_div_iff_mul_le hpp).mpr (by omega)
    rw [mul_sum,←sum_neg_distrib]
    apply sum_congr rfl
    intro b hb
    have hbl := mem_Ioc.mp hb
    rw [long_apply,long_apply,ite_eq_left hpv,ite_eq_right (not_lt.mpr hpw),
      beta_one (by omega)]
    ring
  · intro p hp hn
    apply sum_eq_zero
    intro b _
    have he : V < p ↔ W < p := by
      rw [mem_Ioc] at hn
      omega
    simp only [long_apply,he,sub_self]

theorem typeII_segment (N A H q : ℕ) {V W : ℕ} (hv : V ≤ W) (hw : W ≤ A+H/4) :
    typeIIq N A H 1 V q - typeIIq N A H 1 W q =
      -segment N q (A+H/4) (A+H/2) V W :=
  transpose N q _ _ (by omega) hv hw

theorem segment_error {N q L R : ℕ} (hl : L ≤ R) (he : R ≤ N)
    (hq : 0 < q) (hn : q.Coprime N) (V W : ℕ) :
    |segment N q L R V W - fractBand N q L R V W| ≤
      (∑ p∈Ioc V W, vonMangoldt p) * ((q.divisors.card:ℝ)/q.totient) := by
  unfold segment fractBand
  rw [sum_filter,←sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  have hp' := (Nat.zero_le _).trans_lt (mem_Ioc.mp hp).1
  by_cases hc : p.Coprime q
  · rw [ite_eq_left hc,←mul_sub,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_mul_of_nonneg_left (row_error hl he hp' hq hc) vonMangoldt_nonneg
  · rw [ite_eq_right hc,row_zero_sum he hn hc,mul_zero,sub_zero,abs_zero]
    exact mul_nonneg vonMangoldt_nonneg (by positivity)

theorem typeII_error {N A H q V W : ℕ} (he : A+H ≤ N)
    (hq : 0 < q) (hn : q.Coprime N) (hv : V ≤ W) (hw : W ≤ A+H/4) :
    |typeIIq N A H 1 V q - typeIIq N A H 1 W q +
      fractBand N q (A+H/4) (A+H/2) V W| ≤
      (∑ p∈Ioc V W, vonMangoldt p) * ((q.divisors.card:ℝ)/q.totient) := by
  rw [typeII_segment _ _ _ _ hv hw,neg_add_eq_sub,abs_sub_comm]
  exact segment_error (by omega) (by omega) hq hn V W

#print axioms beta_one
#print axioms transpose
#print axioms typeII_segment
#print axioms typeII_error
end
end ChenAqRecip
