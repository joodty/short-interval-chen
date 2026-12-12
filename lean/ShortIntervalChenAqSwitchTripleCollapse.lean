/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchTripleShape

/-! Keep the Möbius variable separate. Combining the two other
variables costs at most log p, independently of the divisor count.
The resulting factor p has no prime support. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenNovaVaughan ChenAqUnit ChenAtlasV
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1600000
noncomputable section

def splitLog (W d p : ℕ) :=
  ∑ x∈p.divisorsAntidiagonal,
    if W < d*x.1 ∧ W < d*x.2 then vonMangoldt x.2 else 0

theorem splitLog_bound (W d p : ℕ) : 0 ≤ splitLog W d p ∧ splitLog W d p ≤ Real.log p := by
  constructor
  · apply sum_nonneg
    intro x _
    split <;> first | exact vonMangoldt_nonneg | exact le_rfl
  calc
    splitLog W d p ≤ ∑ x∈p.divisorsAntidiagonal, vonMangoldt x.2 :=
      sum_le_sum (fun _ _ => by split <;> first | exact le_rfl | exact vonMangoldt_nonneg)
    _ = Real.log p := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ j => vonMangoldt j),vonMangoldt_sum]

theorem splitLog_prime {W d p : ℕ} (hd : d ≤ W) (hp : p.Prime) : splitLog W d p=0 := by
  apply sum_eq_zero
  intro x hx
  obtain ⟨h,hp'⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h₁ := Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)
  apply ite_eq_right
  rintro ⟨ha,hb⟩
  rcases (Nat.dvd_prime hp).mp h₁ with he|he
  · rw [he,mul_one] at ha
    omega
  · rw [he] at h
    have h₂ : x.2=1 := Nat.mul_left_cancel hp.pos (h.trans (Nat.mul_one p).symm)
    rw [h₂,mul_one] at hb
    omega

lemma grid2 {A B R : ℕ} (hb : B ≤ R) (F : ℕ→ℕ→ℝ) :
    (∑ p∈Ioc A B, ∑ x∈p.divisorsAntidiagonal, F x.1 x.2) =
      ∑ b∈Ioc 0 R, ∑ j∈Ioc 0 R, if b*j∈Ioc A B then F b j else 0 := by
  rw [unpair A B F]
  have hs : Ioc 0 B ⊆ Ioc 0 R := fun p h =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hb⟩
  apply Eq.trans _ (sum_subset hs (f:=fun b =>
    ∑ j∈Ioc 0 R, if b*j∈Ioc A B then F b j else 0) ?_)
  · apply sum_congr rfl
    intro b h
    rw [grid_row A B (mem_Ioc.mp h).1]
    apply sum_subset hs
    intro j hj hn
    apply ite_eq_right
    intro ht
    exact hn (mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,
      (Nat.le_mul_of_pos_left _ (mem_Ioc.mp h).1).trans (mem_Ioc.mp ht).2⟩)
  · intro b h hn
    apply sum_eq_zero
    intro j hj
    apply ite_eq_right
    intro ht
    exact hn (mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,
      (Nat.le_mul_of_pos_right _ (mem_Ioc.mp hj).1).trans (mem_Ioc.mp ht).2⟩)

theorem collapse {N q L R W : ℕ} (hw : W ≤ R) (hs : W*W ≤ L) :
    tri N q L R W = -(∑ d∈Ioc 0 W, (μ d:ℝ) *
      ∑ p∈Ioc (L/d) (R/d), splitLog W d p * row N q (p*d)) := by
  apply neg_injective
  rw [neg_neg,←form_tri N q L hw]
  unfold form
  rw [shrink hw]
  · apply sum_congr rfl
    intro d h
    obtain ⟨hd,hd'⟩ := mem_Ioc.mp h
    let F (b j : ℕ) := (μ d:ℝ) *
      ((if W < d*b ∧ W < d*j then vonMangoldt j else 0) * row N q (b*j*d))
    have he : (μ d:ℝ)*(∑ p∈Ioc (L/d) (R/d), splitLog W d p * row N q (p*d)) =
        ∑ p∈Ioc (L/d) (R/d), ∑ x∈p.divisorsAntidiagonal, F x.1 x.2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      rw [splitLog,sum_mul,mul_sum]
      apply sum_congr rfl
      intro x hx
      unfold F
      rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
    rw [he,grid2 (Nat.div_le_self R d) F]
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro j hj
    simp only [row_iff L R hd,←Nat.mul_assoc]
    unfold F
    rw [Nat.mul_comm (b*j) d,←mul_assoc]
    by_cases ht : d*b*j∈Ioc L R
    · have hp := (facets hs (mem_Ioc.mp ht).1 hd (mem_Ioc.mp hb).1 (mem_Ioc.mp hj).1).2 hd'
      simp only [ite_eq_left ht,hd',hp,true_and,and_true]
      split_ifs <;> ring
    · simp only [ite_eq_right ht]
  · intro d _ hd
    simp [not_le.mpr hd]

#print axioms splitLog_bound
#print axioms splitLog_prime
#print axioms collapse
end
end ChenAqRecip
