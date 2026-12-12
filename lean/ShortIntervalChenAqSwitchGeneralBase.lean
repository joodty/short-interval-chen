/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchTripleCollapse

/-! Direct identity for an arbitrary test sequence. The two omitted
facets of the logarithmic divisor sum are disjoint above W squared. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenNovaVaughan
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1600000
noncomputable section

def facet (W d p : ℕ) (g h : ℕ→ℝ) :=
  ∑ x∈p.divisorsAntidiagonal, if d*x.1 ≤ W then g x.1*h x.2 else 0

lemma log_facets {W d p : ℕ} (ht : W*W < p*d) (hd : 0 < d) :
    Real.log p - splitLog W d p =
      facet W d p vonMangoldt (fun _ => 1) + facet W d p (fun _ => 1) vonMangoldt := by
  have he : facet W d p vonMangoldt (fun _ => 1) =
      ∑ x∈p.divisorsAntidiagonal, if d*x.2 ≤ W then vonMangoldt x.2 else 0 := by
    simp only [facet,mul_one]
    rw [Nat.sum_divisorsAntidiagonal (fun b _ => if d*b ≤ W then vonMangoldt b else 0),
      Nat.sum_divisorsAntidiagonal' (fun _ j => if d*j ≤ W then vonMangoldt j else 0)]
  have hh : Real.log p = ∑ x∈p.divisorsAntidiagonal, vonMangoldt x.2 := by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ j => vonMangoldt j),vonMangoldt_sum]
  rw [he,hh,facet,splitLog,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hs : ¬(d*x.1 ≤ W ∧ d*x.2 ≤ W) := by
    rintro ⟨h₁,h₂⟩
    apply ht.not_ge
    rw [←(Nat.mem_divisorsAntidiagonal.mp hx).1,mul_comm (x.1*x.2),←mul_assoc]
    exact Nat.mul_le_mul h₁ ((Nat.le_mul_of_pos_left x.2 hd).trans h₂)
  split_ifs <;> first | omega | ring

def packed (L R W : ℕ) (f g h : ℕ→ℝ) :=
  ∑ i∈Ioc 0 W, (∑ x∈i.divisorsAntidiagonal, (μ x.1:ℝ)*g x.2) *
    ∑ j∈Ioc (L/i) (R/i), h j * f (j*i)

theorem pack {W R : ℕ} (hw : W ≤ R) (L : ℕ) (f g h : ℕ→ℝ) :
    (∑ d∈Ioc 0 W, (μ d:ℝ) * ∑ p∈Ioc (L/d) (R/d), facet W d p g h * f (p*d)) =
      packed L R W f g h := by
  let F (d b j : ℕ) :=
    if d*b ≤ W then ((μ d:ℝ)*g b)*(h j*f (j*(d*b))) else 0
  have he : packed L R W f g h =
      ∑ i∈Ioc 0 R, ∑ j∈Ioc (L/i) (R/i), ∑ x∈i.divisorsAntidiagonal, F x.1 x.2 j := by
    have hs : Ioc 0 W ⊆ Ioc 0 R := fun i hi =>
      mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans hw⟩
    apply Eq.trans _ (sum_subset hs (f:=fun i =>
      ∑ j∈Ioc (L/i) (R/i), ∑ x∈i.divisorsAntidiagonal, F x.1 x.2 j) ?_)
    · apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      unfold F
      rw [(Nat.mem_divisorsAntidiagonal.mp hx).1,ite_eq_left (mem_Ioc.mp hi).2]
    · intro i hi hn
      have hi' : ¬i≤W := fun h => hn (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,h⟩)
      apply sum_eq_zero
      intro j _
      apply sum_eq_zero
      intro x hx
      unfold F
      rw [(Nat.mem_divisorsAntidiagonal.mp hx).1,ite_eq_right hi']
  rw [he,grid3 L R F]
  symm
  rw [shrink hw]
  · apply sum_congr rfl
    intro d hd
    let G (b j : ℕ) := (μ d:ℝ) * ((if d*b ≤ W then g b*h j else 0)*f (b*j*d))
    have ht : (μ d:ℝ) * (∑ p∈Ioc (L/d) (R/d), facet W d p g h * f (p*d)) =
        ∑ p∈Ioc (L/d) (R/d), ∑ x∈p.divisorsAntidiagonal, G x.1 x.2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      rw [facet,sum_mul,mul_sum]
      apply sum_congr rfl
      intro x hx
      unfold G
      rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
    rw [ht,grid2 (Nat.div_le_self R d) G]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro j _
    simp only [row_iff L R (mem_Ioc.mp hd).1,←Nat.mul_assoc]
    unfold F G
    rw [show b*j*d = j*(d*b) by ring]
    split_ifs <;> ring
  · intro d _ hd
    apply sum_eq_zero
    intro b hb
    have hn : ¬ d*b ≤ W := not_le.mpr (hd.trans_le (Nat.le_mul_of_pos_right _ (mem_Ioc.mp hb).1))
    simp [F,hn]

#print axioms log_facets
#print axioms pack
end
end ChenAqRecip
