/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchTripleCollapse

/-! A disjoint partition of the actual logarithmic divisor weight.
The strict cut on the complementary factor avoids double counting
even when W^2 is at least p*d. -/
namespace ChenLift
open Finset ArithmeticFunction ChenAqRecip
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

def smallPart (W d p : ℕ) : ℝ :=
  ∑ u∈Ioc 0 (W/d), if u∣p then vonMangoldt u else 0

def primePart (W d p : ℕ) : ℝ :=
  ∑ b∈Ioc 0 (W/d), if b∣p ∧ W<d*(p/b) then vonMangoldt (p/b) else 0

lemma small_nonneg (W d p : ℕ) : 0 ≤ smallPart W d p :=
  sum_nonneg fun _ _ => by split <;> first | exact vonMangoldt_nonneg | exact le_rfl

lemma prime_nonneg (W d p : ℕ) : 0 ≤ primePart W d p :=
  sum_nonneg fun _ _ => by split <;> first | exact vonMangoldt_nonneg | exact le_rfl

lemma cut_divisors {W d p : ℕ} (hp : 0<p) (hd : 0<d) (f : ℕ→ℝ) :
    (∑ b∈Ioc 0 (W/d), if b∣p then f b else 0) =
      ∑ b∈p.divisors, if d*b≤W then f b else 0 := by
  rw [←sum_filter,←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext b
  rw [mem_filter,mem_filter,mem_Ioc,Nat.mem_divisors,Nat.le_div_iff_mul_le hd,Nat.mul_comm b d]
  exact ⟨fun h => ⟨⟨h.2,hp.ne'⟩,h.1.2⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hp,h.2⟩,h.1.1⟩⟩

lemma small_antidiag {W d p : ℕ} (hp : 0<p) (hd : 0<d) :
    smallPart W d p = ∑ x∈p.divisorsAntidiagonal,
      if d*x.2≤W then vonMangoldt x.2 else 0 := by
  rw [smallPart,cut_divisors hp hd,
    Nat.sum_divisorsAntidiagonal' (fun _ j => if d*j≤W then vonMangoldt j else 0)]

lemma prime_antidiag {W d p : ℕ} (hp : 0<p) (hd : 0<d) :
    primePart W d p = ∑ x∈p.divisorsAntidiagonal,
      if d*x.1≤W ∧ W<d*x.2 then vonMangoldt x.2 else 0 := by
  let f (b : ℕ) := if W<d*(p/b) then vonMangoldt (p/b) else 0
  have h : primePart W d p = ∑ b∈Ioc 0 (W/d), if b∣p then f b else 0 := by
    unfold primePart f
    apply sum_congr rfl
    intro b _
    by_cases hb : b∣p <;> simp [hb]
  rw [h,cut_divisors hp hd,Nat.sum_divisorsAntidiagonal
    (fun b j => if d*b≤W ∧ W<d*j then vonMangoldt j else 0)]
  apply sum_congr rfl
  intro b _
  by_cases hb : d*b≤W <;> simp [hb,f]

theorem split_exact {W d p : ℕ} (hp : 0<p) (hd : 0<d) :
    splitLog W d p = Real.log p - smallPart W d p - primePart W d p := by
  have hh : Real.log p = ∑ x∈p.divisorsAntidiagonal, vonMangoldt x.2 := by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ j => vonMangoldt j),vonMangoldt_sum]
  rw [hh,small_antidiag hp hd,prime_antidiag hp hd,splitLog,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split_ifs <;> first | omega | ring

theorem part_bounds {W d p : ℕ} (hp : 0<p) (hd : 0<d) :
    0 ≤ smallPart W d p ∧ 0 ≤ primePart W d p ∧
      smallPart W d p + primePart W d p ≤ Real.log p := by
  refine ⟨small_nonneg ..,prime_nonneg ..,?_⟩
  have h := (splitLog_bound W d p).1
  rw [split_exact hp hd] at h
  linarith only [h]

#print axioms split_exact
#print axioms part_bounds
end
end ChenLift
