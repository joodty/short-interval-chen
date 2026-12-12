/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchGeneralBase

/-! The trilinear reduction for every real multiplier satisfying
a uniform incomplete progression estimate. This applies even to a
unit restriction at a second, coprime modulus. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenNovaVaughan
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1700000
noncomputable section

lemma packed_vm (L R : ℕ) {W : ℕ} (hw : 1≤W) (f : ℕ→ℝ) :
    packed L R W f (fun _ => 1) vonMangoldt =
      ∑ n∈Ioc L R, f n*vonMangoldt n := by
  have he (i : ℕ) :
      (∑ x∈i.divisorsAntidiagonal, (μ x.1:ℝ)*(1:ℝ)) =
      if i=1 then (1:ℝ) else 0 := by
    rw [Nat.sum_divisorsAntidiagonal (fun b _ => (μ b:ℝ)*(1:ℝ))]
    simp only [mul_one]
    have h := congrArg (fun a : ArithmeticFunction ℝ => a i)
      (show (μ:ArithmeticFunction ℝ)*(ζ:ArithmeticFunction ℝ) = 1 from coe_moebius_mul_coe_zeta)
    simpa only [coe_mul_zeta_apply,intCoe_apply,ArithmeticFunction.one_apply] using h
  unfold packed
  simp only [he,ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq' _ 1,ite_eq_left (mem_Ioc.mpr ⟨one_pos,hw⟩)]
  simp only [Nat.div_one,mul_one]
  apply sum_congr rfl
  intro n _
  ring

theorem general_identity {L R W : ℕ} (f : ℕ→ℝ) (hw : 1≤W) (hs : W*W≤L) (hl : L≤R) :
    (∑ n∈Ioc L R, f n*vonMangoldt n) +
      (∑ d∈Ioc 0 W, (μ d:ℝ)*∑ p∈Ioc (L/d) (R/d), splitLog W d p * f (p*d)) =
    ∑ d∈Ioc 0 W, ((∑ p∈Ioc (L/d) (R/d), f (d*p)*(μ d:ℝ)*Real.log p) -
      (∑ p∈Ioc (L/d) (R/d), f (d*p)*alpha W W d*1)) := by
  have hr := (Nat.le_mul_of_pos_right W hw).trans (hs.trans hl)
  have hp := pack hr L f vonMangoldt (fun _ => 1)
  have hq := pack hr L f (fun _ => 1) vonMangoldt
  rw [packed_vm L R hw] at hq
  have he : (∑ d∈Ioc 0 W, ∑ p∈Ioc (L/d) (R/d), f (d*p)*alpha W W d*1) =
      packed L R W f vonMangoldt (fun _ => 1) := by
    apply sum_congr rfl
    intro d hd
    rw [←alpha_antidiagonal (mem_Ioc.mp hd).2,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [Nat.mul_comm d p]
    ring
  rw [sum_sub_distrib,he,←hp,←hq]
  simp only [←sum_add_distrib,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro p hp
  have hi := (mem_Ioc.mp ((row_iff L R (mem_Ioc.mp hd).1).mp hp)).1
  rw [Nat.mul_comm d p] at hi ⊢
  have hg := log_facets (hs.trans_lt hi) (mem_Ioc.mp hd).1
  rw [sub_eq_iff_eq_add.mp hg]
  ring

theorem general_error {L R W : ℕ} {B : ℝ} (f : ℕ→ℝ) (hw : 1≤W) (hs : W*W≤L)
    (hl : L≤R) (h : ∀ d∈Ioc 0 W, ∀ t : ℕ, L/d≤t → t≤R/d →
      |∑ p∈Ioc t (R/d), f (p*d)| ≤ B) :
    |(∑ n∈Ioc L R, f n*vonMangoldt n) +
      (∑ d∈Ioc 0 W, (μ d:ℝ)*∑ p∈Ioc (L/d) (R/d), splitLog W d p * f (p*d))| ≤
      B*W*Real.log R := by
  have hr := (Nat.le_mul_of_pos_right W hw).trans (hs.trans hl)
  rw [general_identity f hw hs hl]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d∈Ioc 0 W, Real.log R*B := by
      apply sum_le_sum
      intro d hd
      have ht (t : ℕ) (h₁ : L/d≤t) (h₂ : t≤R/d) :
          |∑ p∈Ioc t (R/d), f (d*p)| ≤ B := by
        simpa only [Nat.mul_comm d] using h d hd t h₁ h₂
      have hp := ht (L/d) le_rfl (Nat.div_le_div_right hl)
      have hB := (abs_nonneg _).trans hp
      apply (abs_sub _ _).trans
      apply (add_le_add (log_row_bound f B hl ht) (unit_row_bound W W f B hp)).trans
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right
        (log_add_div_le (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2.trans hr⟩)) hB
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]; ring

#print axioms packed_vm
#print axioms general_identity
#print axioms general_error
end
end ChenAqRecip
