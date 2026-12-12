/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPrismDetBase

/-! Distinct rational points can collide only at divisors of their
determinant. For pairwise coprime moduli whose pairwise products
exceed that determinant there is at most one such collision. -/
namespace ChenPrism
open Finset
open scoped Classical
set_option maxHeartbeats 690000

variable {x y : ℤ × ℕ} {K N T : ℕ} {X : Finset (ℤ × ℕ)} {J : Finset ℕ}

theorem collision_moduli (hc : ∀ k∈J, k.Coprime x.2 ∧ k.Coprime y.2) :
    J.filter (fun k => residue k x = residue k y) =
      J.filter (fun k => k ∣ (det x y).natAbs) :=
  filter_congr fun k hk => residue_eq_natAbs (hc k hk).1 (hc k hk).2

theorem collision_pair (hc : ∀ k∈J, k.Coprime x.2 ∧ k.Coprime y.2)
    (hd : det x y ≠ 0) :
    (J.filter (fun k => residue k x = residue k y)).card ≤
      (det x y).natAbs.divisors.card := by
  rw [collision_moduli hc]
  apply card_le_card
  intro k hk
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hk).2,(Int.natAbs_pos.mpr hd).ne'⟩

theorem collision_bound_sharp
    (hc : ∀ k∈J, ∀ x∈X, k.Coprime x.2)
    (hd : ∀ x∈X, ∀ y∈X, x ≠ y → det x y ≠ 0 ∧ (det x y).natAbs ≤ N)
    (hT : ∀ n : ℕ, 0 < n → n ≤ N → n.divisors.card ≤ T) :
    (∑ k∈J, ∑ x∈X, (X.filter (fun y => residue k y = residue k x)).card) ≤
      J.card*X.card + T*X.card*(X.card-1) := by
  apply collision_bound_of_pairs
  intro x hx y hy hxy
  obtain ⟨hd₀,hdN⟩ := hd x hx y hy hxy
  exact (collision_pair (fun k hk => ⟨hc k hk x hx,hc k hk y hy⟩) hd₀).trans
    (hT _ (Int.natAbs_pos.mpr hd₀) hdN)

theorem collision_bound
    (hc : ∀ k∈J, ∀ x∈X, k.Coprime x.2)
    (hd : ∀ x∈X, ∀ y∈X, x ≠ y → det x y ≠ 0 ∧ (det x y).natAbs ≤ N)
    (hT : ∀ n : ℕ, 0 < n → n ≤ N → n.divisors.card ≤ T) :
    (∑ k∈J, ∑ x∈X, (X.filter (fun y => residue k y = residue k x)).card) ≤
      J.card*X.card + T*X.card^2 := by
  apply (collision_bound_sharp hc hd hT).trans
  rw [sq,←Nat.mul_assoc T]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem collision_pair_unique (hc : ∀ k∈J, k.Coprime x.2 ∧ k.Coprime y.2)
    (hd : det x y ≠ 0)
    (hs : ∀ p∈J, ∀ q∈J, p ≠ q → p.Coprime q ∧ (det x y).natAbs < p*q) :
    (J.filter (fun k => residue k x = residue k y)).card ≤ 1 := by
  rw [collision_moduli hc]
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  by_contra hne
  obtain ⟨hco,ht⟩ := hs p hp q hq hne
  exact ht.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (hco.mul_dvd_of_dvd_of_dvd hp' hq'))

theorem prime_collision_bound
    (hc : ∀ k∈J, ∀ x∈X, k.Coprime x.2)
    (hd : ∀ x∈X, ∀ y∈X, x ≠ y → det x y ≠ 0 ∧ (det x y).natAbs < K^2)
    (hp : ∀ p∈J, p.Prime ∧ K < p) :
    (∑ k∈J, ∑ x∈X, (X.filter (fun y => residue k y = residue k x)).card) ≤
      J.card*X.card + X.card*(X.card-1) := by
  have hpair (x : ℤ × ℕ) (hx : x∈X) (y : ℤ × ℕ) (hy : y∈X) (hxy : x ≠ y) :
      (J.filter (fun k => residue k x = residue k y)).card ≤ 1 := by
    obtain ⟨hd₀,ht⟩ := hd x hx y hy hxy
    apply collision_pair_unique (fun k hk=>⟨hc k hk x hx,hc k hk y hy⟩) hd₀
    intro p hp' q hq' hne
    obtain ⟨h₁,h₂⟩ := hp p hp'
    obtain ⟨h₃,h₄⟩ := hp q hq'
    rw [sq] at ht
    exact ⟨(Nat.coprime_primes h₁ h₃).mpr hne,ht.trans_le (Nat.mul_le_mul h₂.le h₄.le)⟩
  simpa only [one_mul] using collision_bound_of_pairs hpair

#print axioms collision_bound_sharp
#print axioms collision_bound
#print axioms collision_pair_unique
#print axioms prime_collision_bound
end ChenPrism
