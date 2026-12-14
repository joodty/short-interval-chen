/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Grouping by positive integral products in the spectral estimate.
All input coefficients are complex. -/
namespace ChenPulse.Spectral
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def box (M : ℕ) := Icc 1 M
def fibre (M R k : ℕ) := ((box M) ×ˢ (box R)).filter fun p => p.1*p.2=k
def cap (M : ℕ) : ℝ := ((box M).sup fun k => k.divisors.card : ℕ)
def mass (M : ℕ) (x : ℕ→ℂ) := ∑ n∈box M,‖x n‖^2

lemma mass_nonneg (M : ℕ) (x : ℕ→ℂ) : 0 ≤ mass M x := sum_nonneg fun _ _ => sq_nonneg _
lemma cap_nonneg (M : ℕ) : 0 ≤ cap M := Nat.cast_nonneg _

theorem multiplicity {M R k : ℕ} (hk : k∈box (M*R)) :
    ((fibre M R k).card:ℝ) ≤ cap (M*R) := by
  have hn : k≠0 := Nat.ne_of_gt (mem_Icc.mp hk).1
  have hi : fibre M R k ⊆ k.divisorsAntidiagonal := by
    intro p hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,hn⟩
  have he : k.divisorsAntidiagonal.card = k.divisors.card := by
    have hx := Nat.sum_divisorsAntidiagonal (n:=k) (fun _ _ => (1:ℕ))
    simpa using hx
  exact Nat.cast_le.mpr (((card_le_card hi).trans_eq he).trans
    (le_sup (f:=fun n : ℕ => n.divisors.card) hk))

lemma collect {α : Type*} [AddCommMonoid α] (M R : ℕ) (f : ℕ×ℕ→α) :
    (∑ k∈box (M*R),∑ p∈fibre M R k,f p) = ∑ i∈box M,∑ j∈box R,f (i,j) := by
  rw [←sum_product' (f:=fun i j => f (i,j))]
  apply sum_fiberwise_of_maps_to
  intro p hp
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  exact mem_Icc.mpr ⟨Nat.mul_pos hi1 hj1,Nat.mul_le_mul hi2 hj2⟩

lemma inflated (D M : ℕ) (x : ℕ→ℂ) :
    (∑ i∈box M,∑ s∈box D,‖x (s*i)‖^2) ≤ cap (D*M)*mass (D*M) x := by
  rw [sum_comm, ←collect D M (fun p => ‖x (p.1*p.2)‖^2), mass, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have he : (∑ p∈fibre D M k,‖x (p.1*p.2)‖^2) =
      ∑ _∈fibre D M k,‖x k‖^2 := by
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  rw [he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (multiplicity hk) (sq_nonneg _)

#print axioms multiplicity
#print axioms inflated
end
end ChenPulse.Spectral
