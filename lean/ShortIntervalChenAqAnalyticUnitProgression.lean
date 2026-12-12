/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitBase

namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 620000

lemma progression {q B c k : ℕ} [NeZero q] (hk : k.Coprime q)
    (F : ℕ→ℝ) (G : (ZMod q)ˣ→ℝ)
    (h₀ : ∀ j∈Ioc B (B+q), ¬(c+k*j).Coprime q → F j = 0)
    (h₁ : ∀ j∈Ioc B (B+q), ∀ h : (c+k*j).Coprime q, F j = G (ZMod.unitOfCoprime _ h)) :
    (∑ j∈Ioc B (B+q), F j) = ∑ x : (ZMod q)ˣ, G x := by
  let T := Ioc B (B+q)
  let f (j : ℕ) := ((c+k*j:ℕ):ZMod q)
  have hinj : Set.InjOn f T := by
    intro i hi j hj he
    change ((c+k*i:ℕ):ZMod q) = ((c+k*j:ℕ):ZMod q) at he
    rw [ZMod.natCast_eq_natCast_iff'] at he
    have h : Nat.ModEq q i j := Nat.ModEq.cancel_left_of_coprime hk.symm
      (Nat.ModEq.add_left_cancel' c he)
    obtain ⟨hi1,hi2⟩ := mem_Ioc.mp hi
    obtain ⟨hj1,hj2⟩ := mem_Ioc.mp hj
    rcases lt_trichotomy i j with hl|hl|hl
    · have := Nat.le_of_dvd (show 0<j-i by omega) ((Nat.modEq_iff_dvd' hl.le).mp h)
      omega
    · exact hl
    · have := Nat.le_of_dvd (show 0 < i-j by omega) ((Nat.modEq_iff_dvd' hl.le).mp h.symm)
      omega
  have him : T.image f = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hinj,card_univ,ZMod.card]
    simp [T]
  let S := T.filter (fun j => (c+k*j).Coprime q)
  have hs : S⊆T := filter_subset _ _
  have he : (∑ j∈S, F j) = ∑ j∈T, F j := by
    apply sum_subset hs
    intro j hj h
    exact h₀ j hj (fun u => h (mem_filter.mpr ⟨hj,u⟩))
  rw [←he]
  apply sum_bij (fun j hj => ZMod.unitOfCoprime (c+k*j) (mem_filter.mp hj).2)
  · intro j _
    exact mem_univ _
  · intro j hj i hi h
    apply hinj (hs hj) (hs hi)
    simpa only [ZMod.coe_unitOfCoprime] using congrArg Units.val h
  · intro x _
    have hu : x.val∈T.image f := him.symm ▸ mem_univ _
    obtain ⟨j,hj,hx⟩ := mem_image.mp hu
    have hj' : (c+k*j).Coprime q := (ZMod.isUnit_iff_coprime _ _).mp
      (show IsUnit (f j) by rw [hx];exact x.isUnit)
    exact ⟨j,mem_filter.mpr ⟨hj,hj'⟩,Units.ext hx⟩
  · intro j hj
    exact h₁ j (hs hj) _

lemma vanish {N m p i : ℕ} (hN : N.Coprime m) (h : ¬i.Coprime m) (he : p*i ≤ N) :
    row N m (p*i) = 0 := by
  have h₁ : ¬(p*i).Coprime m := fun t => h (Nat.coprime_mul_iff_left.mp t).2
  have h₂ : ¬m∣N-p*i := by
    intro hd
    exact h₁ (((Nat.modEq_iff_dvd' he).mpr hd).gcd_eq.trans hN)
  rw [row,ite_eq_right h₂,ite_eq_right h₁,sub_zero]

#print axioms progression
#print axioms vanish
end ChenAqUnit.Crt
