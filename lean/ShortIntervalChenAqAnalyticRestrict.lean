/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasRow

/-! Restricting the centered row to units of a second modulus. -/
namespace ChenAqUnit
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 680000

lemma unit_mu (b r : ℕ) (hr : 0 < r) :
    (if b.Coprime r then (1:ℝ) else 0) =
      ∑ d∈r.divisors, if d∣b then (μ d:ℝ) else 0 := by
  have hg : 0 < Nat.gcd b r := Nat.gcd_pos_of_pos_right b hr
  have h : r.divisors.filter (fun d => d∣b) = (Nat.gcd b r).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,hr.ne',hg.ne',ne_eq,not_false_eq_true,and_true,
      Nat.dvd_gcd_iff]
    exact and_comm
  rw [←sum_filter,h]
  change _ = ∑ d∈(Nat.gcd b r).divisors, (μ : ArithmeticFunction ℝ) d
  rw [←coe_mul_zeta_apply,coe_moebius_mul_coe_zeta,ArithmeticFunction.one_apply]

lemma scaled_row {N m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hc : m.Coprime N)
    (L R a : ℕ) (hl : L ≤ R) (he : a*R ≤ N) :
    |∑ b∈(Ioc L R).filter (fun b => d∣b), row N m (a*b)| ≤ 2 := by
  have him : (Ioc L R).filter (fun b => d∣b) =
      (Ioc (L/d) (R/d)).image (fun j => d*j) := by
    ext b
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hb,h⟩
      exact ⟨b/d,(ChenNovaVaughan.row_iff L R hd).mpr (by rwa [Nat.mul_div_cancel' h]),
        Nat.mul_div_cancel' h⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(ChenNovaVaughan.row_iff L R hd).mp hj,dvd_mul_right _ _⟩
  have hi : Set.InjOn (fun j => d*j) (Ioc (L/d) (R/d)) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  have ht : a*d*(R/d) ≤ N := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left a (Nat.mul_div_le _ _)).trans he
  rw [him,sum_image hi]
  simp_rw [←mul_assoc a d]
  exact ChenAtlasV.uniform_row _ _ _ _ _ hm hc (Nat.div_le_div_right hl) ht

theorem restricted {N m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hc : m.Coprime N)
    (L R a : ℕ) (hl : L ≤ R) (he : a*R ≤ N) :
    |∑ b∈Ioc L R, if (a*b).Coprime r then row N m (a*b) else 0| ≤
      2*(r.divisors.card:ℝ) := by
  by_cases ha : a.Coprime r
  · have h (b : ℕ) : (if (a*b).Coprime r then row N m (a*b) else 0) =
        ∑ d∈r.divisors, (μ d:ℝ)*(if d∣b then row N m (a*b) else 0) := by
      have ht := congrArg (fun x : ℝ => x * row N m (a*b)) (unit_mu b r hr)
      have h' : (a*b).Coprime r ↔ b.Coprime r := Nat.coprime_mul_iff_left.trans (and_iff_right ha)
      simpa only [h',sum_mul,ite_mul,mul_ite,one_mul,
        zero_mul,mul_zero] using ht
    simp_rw [h]
    rw [sum_comm]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (g:=fun _ => (2:ℝ)) _).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_comm])
    intro d hd
    rw [←mul_sum,←sum_filter,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ChenNovaVaughan.mu_le d)).trans
      (scaled_row hm (Nat.pos_of_mem_divisors hd) hc L R a hl he)
  · simp [Nat.coprime_mul_iff_left,ha]

#print axioms restricted
end ChenAqUnit
