/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchTripleCollapse

/-! The top half of the Möbius range uses the full complementary
von Mangoldt weight. In particular this is the entire case W = 1. -/
namespace ChenAqRecip
open Finset ArithmeticFunction
open scoped Classical
set_option maxHeartbeats 650000

theorem splitLog_edge {W d p : ℕ} (hd : d ≤ W) (hw : W < 2*d) (hp : 0<p) :
    splitLog W d p = Real.log p - vonMangoldt p := by
  have he : Real.log p = ∑ x∈p.divisorsAntidiagonal, vonMangoldt x.2 := by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ j => vonMangoldt j),vonMangoldt_sum]
  have h₁ : (1,p)∈p.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hp.ne'⟩
  rw [eq_sub_iff_add_eq,add_comm,he,←add_sum_erase _ _ h₁]
  unfold splitLog
  rw [←add_sum_erase _ _ h₁]
  simp only [mul_one,not_lt.mpr hd,false_and,if_false,zero_add]
  congr 1
  apply sum_congr rfl
  rintro ⟨b,j⟩ hx
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  have hbj : b*j=p := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have hb : 1<b := by
    by_contra! h
    interval_cases b
    · simp at hbj
      omega
    · rw [one_mul] at hbj
      exact hn (by rw [hbj])
  by_cases hj : 1<j
  · have h₁ : W<d*b := by
      rw [mul_comm]
      exact hw.trans_le (Nat.mul_le_mul_right _ hb)
    have h₂ : W<d*j := by
      rw [mul_comm]
      exact hw.trans_le (Nat.mul_le_mul_right _ hj)
    exact if_pos ⟨h₁,h₂⟩
  · have h : j=1 := by
      have hj₀ : j≠0 := by intro he; rw [he,mul_zero] at hbj; omega
      omega
    simp [h]

#print axioms splitLog_edge
end ChenAqRecip
