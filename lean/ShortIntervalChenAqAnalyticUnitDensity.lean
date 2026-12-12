/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticRestrict

namespace ChenAqUnit.Crt
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 520000

lemma zeros {s d : ℕ} (hd : d∣s) :
    ((range s).filter (fun j => d∣j)).card = s/d := by
  rw [←Nat.Ioc_filter_dvd_card_eq_div]
  apply card_bij' (fun j _ => s-j) (fun j _ => s-j)
  · intro j hj
    obtain ⟨ht,h⟩ := mem_filter.mp hj
    have ht' := mem_range.mp ht
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,Nat.dvd_sub hd h⟩
  · intro j hj
    obtain ⟨ht,h⟩ := mem_filter.mp hj
    have ht' := mem_Ioc.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.dvd_sub hd h⟩
  · intro j hj
    have ht := mem_range.mp (mem_filter.mp hj).1
    omega
  · intro j hj
    have ht := mem_Ioc.mp (mem_filter.mp hj).1
    omega

lemma density {s : ℕ} (hs : 0 < s) :
    (∑ d∈s.divisors, (μ d:ℝ)/d) = (s.totient:ℝ)/s := by
  have h : (∑ j∈range s, if j.Coprime s then (1:ℝ) else 0) = (s.totient:ℝ) := by
    simp_rw [show ∀ j : ℕ, j.Coprime s ↔ s.Coprime j from fun _ => Nat.coprime_comm]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.totient_eq_card_coprime]
  simp_rw [unit_mu _ s hs] at h
  rw [sum_comm] at h
  rw [eq_div_iff (by positivity : (s:ℝ) ≠ 0),sum_mul,←h]
  apply sum_congr rfl
  intro d hd
  have hp := Nat.pos_of_mem_divisors hd
  have hd' := (Nat.mem_divisors.mp hd).1
  rw [←sum_filter,sum_const,nsmul_eq_mul,zeros hd']
  have he : ((s/d:ℕ):ℝ)*d = s := by exact_mod_cast Nat.div_mul_cancel hd'
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity : (d:ℝ) ≠ 0)]
  calc
    _ = (μ d:ℝ)*(((s/d:ℕ):ℝ)*d) := by rw [he]
    _ = _ := by ring

#print axioms density
end ChenAqUnit.Crt
