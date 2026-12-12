/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! The proper prime powers above a cubic cutoff are supported on
multiples of squares whose roots exceed the corresponding linear cutoff. -/
namespace ChenLift
open Finset ArithmeticFunction

theorem power_support {B V j : ℕ} (hb : B^3 ≤ V) (hj : V < j)
    (hp : ¬j.Prime) (hl : vonMangoldt j ≠ 0) :
    ∃ r : ℕ, B < r ∧ r^2 ∣ j := by
  obtain ⟨q,k,hq,hk,he⟩ := (isPrimePow_nat_iff j).mp (vonMangoldt_ne_zero_iff.mp hl)
  have hk₂ : 2 ≤ k := by
    by_contra! h
    have h₁ : k = 1 := by omega
    rw [h₁,pow_one] at he
    exact hp (he ▸ hq)
  refine ⟨q^(k/2),?_,?_⟩
  · have hu : j ≤ (q^(k/2))^3 := by
      rw [← he,← pow_mul]
      exact pow_le_pow_right₀ hq.one_le (by omega)
    by_contra! hr
    exact (not_le_of_gt hj) ((hu.trans (Nat.pow_le_pow_left hr 3)).trans hb)
  · rw [← he,← pow_mul]
    exact pow_dvd_pow q (by omega)

theorem power_support_sqrt {B V j n N : ℕ} (hb : B^3 ≤ V) (hj : V < j)
    (hp : ¬j.Prime) (hl : vonMangoldt j ≠ 0) (hd : j ∣ n)
    (hn : 0 < n) (hN : n ≤ N) :
    ∃ r∈Ioc B N.sqrt, r^2 ∣ n := by
  obtain ⟨r,hr,hs⟩ := power_support hb hj hp hl
  have he := dvd_trans hs hd
  have hu := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hn he).trans hN)
  exact ⟨r,mem_Ioc.mpr ⟨hr,hu⟩,he⟩

#print axioms power_support
#print axioms power_support_sqrt
end ChenLift
