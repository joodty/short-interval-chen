/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Exact local Type III transform at a prime. All three input variables range
over units. The Fourier sums are unnormalized. -/
namespace ChenAster.Local
open Finset
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 900000

/-- One congruence on units, with its exact mean subtracted. -/
def mask (c t : (ZMod p)ˣ) : ℂ :=
  (if t = c then 1 else 0) - 1 / ((p:ℂ) - 1)

/-- Unnormalized three-dimensional Fourier coefficient on the unit locus. -/
def coeff (ψ : AddChar (ZMod p) ℂ) (c : (ZMod p)ˣ) (h k l : ZMod p) : ℂ :=
  ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ, ∑ z : (ZMod p)ˣ,
    mask c (x*y*z) * ψ (h*x.val + k*y.val + l*z.val)

/-- The rank-three hyper-Kloosterman sum, with no powers of p factored out. -/
def kl3 (ψ : AddChar (ZMod p) ℂ) (a : (ZMod p)ˣ) : ℂ :=
  ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, ψ (u.val + v.val + (a/(u*v)).val)

lemma product_iff (b c z : (ZMod p)ˣ) : b*z=c ↔ z=c/b := by
  rw [eq_div_iff_mul_eq'']

lemma mean_zero (c b : (ZMod p)ˣ) : (∑ z : (ZMod p)ˣ, mask c (b*z)) = 0 := by
  have hp := Fact.out (p := p.Prime)
  have hc : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  simp only [mask,product_iff,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,ZMod.card_units_eq_totient,Nat.totient_prime hp,nsmul_eq_mul]
  rw [Nat.cast_sub hp.one_le,Nat.cast_one,one_div,mul_inv_cancel₀ hc,sub_self]

/-- No condition on ψ is needed for a vanishing frequency. -/
theorem coeff_zero (ψ : AddChar (ZMod p) ℂ) (c : (ZMod p)ˣ) (h k l : ZMod p)
    (hz : h=0 ∨ k=0 ∨ l=0) : coeff ψ c h k l = 0 := by
  unfold coeff
  rcases hz with rfl|rfl|rfl
  · rw [sum_comm]
    apply sum_eq_zero
    intro y _
    rw [sum_comm]
    apply sum_eq_zero
    intro z _
    simp only [zero_mul,zero_add,← sum_mul]
    rw [show (∑ x : (ZMod p)ˣ, mask c (x*y*z)) = 0 from by
      simp_rw [show ∀ x : (ZMod p)ˣ, x*y*z=y*z*x from fun x => by ac_rfl]
      exact mean_zero c (y*z),zero_mul]
  · apply sum_eq_zero
    intro x _
    rw [sum_comm]
    apply sum_eq_zero
    intro z _
    simp only [zero_mul,add_zero,← sum_mul]
    rw [show (∑ y : (ZMod p)ˣ, mask c (x*y*z)) = 0 from by
      simp_rw [show ∀ y : (ZMod p)ˣ, x*y*z=x*z*y from fun y => by ac_rfl]
      exact mean_zero c (x*z),zero_mul]
  · apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    simp only [zero_mul,add_zero,← sum_mul,mean_zero]

/-- Orthogonality with the zero residue removed. -/
lemma punctured {ψ : AddChar (ZMod p) ℂ} (hne : ψ ≠ 1) :
    (∑ x : (ZMod p)ˣ, ψ x.val) = -1 := by
  have hu : (∑ x : (ZMod p)ˣ, ψ x.val) = ∑ x ∈ ({0} : Finset (ZMod p))ᶜ, ψ x := by
    apply sum_bij (fun x _ => x.val)
    · intro x _
      simp [x.ne_zero]
    · intro x _ y _ he
      exact Units.ext he
    · intro y hy
      have hn : y ≠ 0 := by simpa using hy
      exact ⟨Units.mk0 y hn,mem_univ _,rfl⟩
    · intro x _
      rfl
  rw [hu,← add_eq_zero_iff_eq_neg]
  have h := AddChar.sum_eq_zero_of_ne_one hne
  rw [← sum_compl_add_sum (s := {0})] at h
  simpa [AddChar.map_zero_eq_one] using h

lemma punctured_mul {ψ : AddChar (ZMod p) ℂ} (hne : ψ ≠ 1) (u : (ZMod p)ˣ) :
    (∑ x : (ZMod p)ˣ, ψ (u.val*x.val)) = -1 := by
  exact ((Equiv.mulLeft u).bijective.sum_comp (fun x : (ZMod p)ˣ => ψ x.val)).trans
    (punctured hne)

lemma phase_hit (ψ : AddChar (ZMod p) ℂ) (c h k l : (ZMod p)ˣ) :
    (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ, ∑ z : (ZMod p)ˣ,
      (if x*y*z=c then (1:ℂ) else 0) *
        ψ (h.val*x.val+k.val*y.val+l.val*z.val)) = kl3 ψ (c*h*k*l) := by
  simp only [product_iff,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  let F (u v : (ZMod p)ˣ) := ψ (u.val+v.val+(c*h*k*l/(u*v)).val)
  refine Eq.trans ?_ ((Equiv.mulLeft h).bijective.sum_comp
    (fun u : (ZMod p)ˣ => ∑ v : (ZMod p)ˣ, F u v))
  apply sum_congr rfl
  intro x _
  refine Eq.trans ?_ ((Equiv.mulLeft k).bijective.sum_comp (F (h*x)))
  apply sum_congr rfl
  intro y _
  have he : c*h*k*l/(h*x*(k*y))=l*(c/(x*y)) := by
    symm
    rw [eq_div_iff_mul_eq']
    rw [show l*(c/(x*y))*(h*x*(k*y)) = (c/(x*y)*(x*y))*(h*k*l) by ac_rfl,
      div_mul_cancel]
    ac_rfl
  change _ = ψ ((h*x).val+(k*y).val+(c*h*k*l/(h*x*(k*y))).val)
  rw [he,Units.val_mul,Units.val_mul,Units.val_mul]

lemma phase_total {ψ : AddChar (ZMod p) ℂ} (hne : ψ ≠ 1) (h k l : (ZMod p)ˣ) :
    (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ, ∑ z : (ZMod p)ˣ,
      ψ (h.val*x.val+k.val*y.val+l.val*z.val)) = -1 := by
  simp only [AddChar.map_add_eq_mul,← mul_sum,punctured_mul hne,mul_neg_one,
    sum_neg_distrib,neg_neg]

/-- On the three unit frequencies the centering contributes a positive
correction, since the three punctured character sums multiply to -1. -/
theorem coeff_units {ψ : AddChar (ZMod p) ℂ} (hne : ψ ≠ 1) (c h k l : (ZMod p)ˣ) :
    coeff ψ c h.val k.val l.val = kl3 ψ (c*h*k*l) + 1/((p:ℂ)-1) := by
  unfold coeff mask
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  rw [phase_hit,phase_total hne]
  ring

/-- The same formula using field elements and explicit nonvanishing proofs. -/
theorem coeff_nonzero {ψ : AddChar (ZMod p) ℂ} (hne : ψ ≠ 1) (c : (ZMod p)ˣ)
    {h k l : ZMod p} (hh : h ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    coeff ψ c h k l =
    (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
      ψ (u.val + v.val + c.val*h*k*l/(u.val*v.val))) + 1/((p:ℂ)-1) := by
  simpa only [kl3,Units.val_div_eq_div_val,Units.val_mul,Units.val_mk0]
    using coeff_units hne c (Units.mk0 h hh) (Units.mk0 k hk) (Units.mk0 l hl)

#print axioms coeff_zero
#print axioms phase_hit
#print axioms punctured
#print axioms coeff_units
#print axioms coeff_nonzero
end
end ChenAster.Local
