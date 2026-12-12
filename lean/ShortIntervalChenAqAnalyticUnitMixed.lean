/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitCounting
import ShortIntervalChenAqAnalyticUnitDensity

namespace ChenAqUnit.Crt
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 700000

lemma mixed_count {m s k : ℕ} (hm : 0 < m) (hs : 0 < s) (h : m.Coprime s)
    (hk : k.Coprime (m*s)) (c u B L : ℕ) :
    |(∑ j∈Ioc B (B+L), if Nat.ModEq m (c+k*j) u ∧ (c+k*j).Coprime s then (1:ℝ) else 0)
      - (L:ℝ)/(m*s)*s.totient| ≤ (s.divisors.card:ℝ) := by
  let F (d j : ℕ) : ℝ := if Nat.ModEq m (c+k*j) u ∧ d∣c+k*j then 1 else 0
  have he (j : ℕ) :
      (if Nat.ModEq m (c+k*j) u ∧ (c+k*j).Coprime s then (1:ℝ) else 0) =
      ∑ d∈s.divisors, (μ d:ℝ)*F d j := by
    by_cases h₁ : Nat.ModEq m (c+k*j) u
    · simpa [F,h₁,mul_ite] using unit_mu (c+k*j) s hs
    · simp [F,h₁]
  have hh : (L:ℝ)/(m*s)*s.totient = ∑ d∈s.divisors, (μ d:ℝ)*((L:ℝ)/(m*d)) := by
    calc
      _ = (L:ℝ)/m*((s.totient:ℝ)/s) := by ring
      _ = _ := by
        rw [←density hs,mul_sum]
        apply sum_congr rfl
        intro d _
        ring
  simp_rw [he]
  rw [sum_comm,hh,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) _).trans_eq (by simp)
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have hk' := hk.coprime_dvd_right (Nat.mul_dvd_mul_left m hd')
  rw [←mul_sum,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ChenNovaVaughan.mu_le d)).trans
    (congruences hm (Nat.pos_of_mem_divisors hd) (h.coprime_dvd_right hd') hk' c u B L)

lemma unit_count {s k : ℕ} (hs : 0 < s) (hk : k.Coprime s) (c B L : ℕ) :
    |(∑ j∈Ioc B (B+L), if (c+k*j).Coprime s then (1:ℝ) else 0) -
      (L:ℝ)/s*s.totient| ≤ (s.divisors.card:ℝ) := by
  have hu (j : ℕ) : Nat.ModEq 1 (c+k*j) 0 := by unfold Nat.ModEq; omega
  simpa only [hu,true_and,Nat.cast_one,one_mul] using
    mixed_count (by decide : 0 < 1) hs (Nat.coprime_one_left s)
      (show k.Coprime (1*s) by simpa using hk) c 0 B L

#print axioms mixed_count
#print axioms unit_count
end ChenAqUnit.Crt
