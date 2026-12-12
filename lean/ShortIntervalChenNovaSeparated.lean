/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
An integral linear combination of reduced fractions forces a divisibility
condition on each coefficient. The argument with the product of pairwise
greatest common divisors works for any finite family.
-/
namespace ChenNovaSeparated
open Finset
set_option maxHeartbeats 600000

section Finite
variable {ι : Type*} [DecidableEq ι]

/-- Strip from each factor all that is coprime to the divisor. -/
theorem dvd_prod_gcd (I : Finset ι) (q : ι → ℕ) (x y : ℕ)
    (h : x ∣ y * (∏ j∈I, q j)) :
    x ∣ y * ∏ j∈I, x.gcd (q j) := by
  induction I using Finset.induction_on generalizing y with
  | empty => simpa using h
  | @insert i I hi ih =>
    rw [prod_insert hi] at h ⊢
    have h' : x ∣ q i * (y * ∏ j∈I, q j) := by rwa [mul_left_comm]
    have hg : x ∣ x.gcd (q i) * (y * ∏ j∈I, q j) := dvd_gcd_mul_of_dvd_mul h'
    rw [mul_left_comm,←mul_assoc] at hg
    rw [←mul_assoc]
    exact ih _ hg

theorem clear_denominators (I : Finset ι) (q a : ι → ℕ) (b : ι → ℤ) (k : ℤ)
    (hq : ∀ i∈I, 0 < q i)
    (h : (∑ i∈I, (b i:ℝ)*a i/q i) = (k:ℝ)) :
    (∑ i∈I, b i*a i*((∏ j∈I.erase i, q j : ℕ):ℤ)) =
      k*((∏ j∈I, q j : ℕ):ℤ) := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [←h,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [←mul_prod_erase I (fun j => (q j:ℝ)) hi]
  have hp : (0:ℝ) < q i := by exact_mod_cast hq i hi
  field_simp

/-- Isolate a single summand modulo its own denominator. -/
theorem coefficient_dvd (I : Finset ι) (q a : ι → ℕ) (b : ι → ℤ) (k : ℤ)
    (h : (∑ i∈I, b i*a i*((∏ j∈I.erase i, q j : ℕ):ℤ)) =
      k*((∏ j∈I, q j : ℕ):ℤ)) (i : ι) (hi : i∈I)
    (ha : (a i).Coprime (q i)) :
    q i ∣ (b i).natAbs * ∏ j∈I.erase i, (q i).gcd (q j) := by
  let term (j : ι) : ℤ := b j*a j*((∏ l∈I.erase j, q l : ℕ):ℤ)
  have hall : (q i:ℤ) ∣ ∑ j∈I, term j := by
    unfold term
    rw [h]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem q hi)) k
  have hrest : (q i:ℤ) ∣ ∑ j∈I.erase i, term j := by
    apply dvd_sum
    intro j hj
    have hj' : i ∈ I.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem q hj')) _
  rw [←sum_erase_add I term hi] at hall
  have ht : (q i:ℤ) ∣ term i := (dvd_add_right hrest).mp hall
  have hd : q i ∣ (b i).natAbs * a i * ∏ j∈I.erase i, q j := by
    simpa only [term,Int.natAbs_mul,Int.natAbs_natCast] using Int.natCast_dvd.mp ht
  rw [mul_comm _ (a i),mul_assoc] at hd
  exact dvd_prod_gcd _ _ _ _ (ha.symm.dvd_of_dvd_mul_left hd)

theorem bound_product (I : Finset ι) (q a : ι → ℕ) (b : ι → ℤ)
    (hq : ∀ i∈I, 0 < q i)
    (ha : ∀ i∈I, (a i).Coprime (q i))
    (h : ∃ k : ℤ, (∑ i∈I, (b i:ℝ)*a i/q i) = (k:ℝ)) :
    ∀ i∈I, b i = 0 ∨ q i ≤ (b i).natAbs * ∏ j∈I.erase i, (q i).gcd (q j) := by
  obtain ⟨k,hk⟩ := h
  have he := clear_denominators I q a b k hq hk
  intro i hi
  by_cases hb : b i = 0
  · exact Or.inl hb
  right
  apply Nat.le_of_dvd _ (coefficient_dvd I q a b k he i hi (ha i hi))
  exact Nat.mul_pos (Int.natAbs_pos.mpr hb)
    (prod_pos fun j _ => Nat.gcd_pos_of_pos_left _ (hq i hi))

end Finite


section Four

/-- Four denominators have at most three common-divisor factors per coordinate. -/
theorem bound (q a : Fin 4 → ℕ) (b : Fin 4 → ℤ) (G : ℕ)
    (hq : ∀ i, 0 < q i) (ha : ∀ i, (a i).Coprime (q i))
    (hg : ∀ i j, i ≠ j → (q i).gcd (q j) ≤ G)
    (h : ∃ k : ℤ, (∑ i, (b i:ℝ)*a i/q i) = (k:ℝ)) :
    ∀ i, b i = 0 ∨ q i ≤ (b i).natAbs * G^3 := by
  intro i
  rcases bound_product univ q a b (fun j _ => hq j) (fun j _ => ha j) h i (mem_univ i) with he|he
  · exact Or.inl he
  right
  apply he.trans
  apply Nat.mul_le_mul_left
  have hcard : (univ.erase i).card = 3 := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  calc
    _ ≤ ∏ _j∈univ.erase i, G := prod_le_prod (fun j hj => hg i j (mem_erase.mp hj).1.symm)
    _ = _ := by rw [prod_const,hcard]

theorem bound_real (q a : Fin 4 → ℕ) (b : Fin 4 → ℤ) (G : ℝ)
    (hq : ∀ i, 0 < q i) (ha : ∀ i, (a i).Coprime (q i))
    (hg : ∀ i j, i ≠ j → ((q i).gcd (q j):ℝ) ≤ G)
    (h : ∃ k : ℤ, (∑ i, (b i:ℝ)*a i/q i) = (k:ℝ)) :
    ∀ i, b i = 0 ∨ (q i:ℝ) ≤ |(b i:ℝ)| * G^3 := by
  have hg0 : 0 ≤ G := (Nat.cast_nonneg _).trans (hg 0 1 (by decide))
  intro i
  rcases bound q a b ⌊G⌋₊ hq ha (fun x y hxy => Nat.le_floor (hg x y hxy)) h i with he|he
  · exact Or.inl he
  right
  have hr : (q i:ℝ) ≤ ((b i).natAbs:ℝ) * (⌊G⌋₊:ℝ)^3 := by exact_mod_cast he
  rw [Nat.cast_natAbs,Int.cast_abs] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hg0) 3) (abs_nonneg _))

/-- General form with a strict lower cutoff Z and a coefficient bound B. -/
theorem zero_of_gap (q a : Fin 4 → ℕ) (b : Fin 4 → ℤ) (Z G B : ℝ)
    (hG : 0 ≤ G) (hgap : B*G^3 ≤ Z)
    (hq : ∀ i, Z < q i) (ha : ∀ i, (a i).Coprime (q i))
    (hg : ∀ i j, i ≠ j → ((q i).gcd (q j):ℝ) ≤ G)
    (hb : ∀ i, |(b i:ℝ)| ≤ B)
    (h : ∃ k : ℤ, (∑ i, (b i:ℝ)*a i/q i) = (k:ℝ)) : ∀ i, b i = 0 := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hZ := le_trans (show 0 ≤ B*G^3 by positivity) hgap
  have hq' (i : Fin 4) : 0 < q i := by exact_mod_cast hZ.trans_lt (hq i)
  intro i
  rcases bound_real q a b G hq' ha hg h i with he|he
  · exact he
  exact False.elim ((hq i).not_ge
    (he.trans ((mul_le_mul_of_nonneg_right (hb i) (by positivity)).trans hgap)))

/-- At the critical exponents 27/100 + 3·3/100 = 36/100, strictness
on the denominators alone rules out every nonzero coefficient. -/
theorem zero_of_small (N : ℕ) (q a : Fin 4 → ℕ) (b : Fin 4 → ℤ)
    (hq : ∀ i, (N:ℝ)^(36/100:ℝ) < q i)
    (ha : ∀ i, (a i).Coprime (q i))
    (hg : ∀ i j, i ≠ j → ((q i).gcd (q j):ℝ) ≤ (N:ℝ)^(3/100:ℝ))
    (hb : ∀ i, |(b i:ℝ)| ≤ (N:ℝ)^(27/100:ℝ))
    (h : ∃ k : ℤ, (∑ i, (b i:ℝ)*a i/q i) = (k:ℝ)) : ∀ i, b i = 0 := by
  refine zero_of_gap q a b _ _ _ (by positivity) ?_ hq ha hg hb h
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg N),
    ←Real.rpow_add_of_nonneg (Nat.cast_nonneg N) (by norm_num) (by norm_num)]
  norm_num

theorem zero_of_small_G (N : ℕ) (q a : Fin 4 → ℕ) (b : Fin 4 → ℤ) (G : ℕ)
    (hq : ∀ i, (N:ℝ)^(36/100:ℝ) < q i)
    (ha : ∀ i, (a i).Coprime (q i))
    (hg : ∀ i j, i ≠ j → (q i).gcd (q j) ≤ G)
    (hG : (G:ℝ) ≤ (N:ℝ)^(3/100:ℝ))
    (hb : ∀ i, |(b i:ℝ)| ≤ (N:ℝ)^(27/100:ℝ))
    (h : ∃ k : ℤ, (∑ i, (b i:ℝ)*a i/q i) = (k:ℝ)) : ∀ i, b i = 0 :=
  zero_of_small N q a b hq ha (fun i j hij => (Nat.cast_le.mpr (hg i j hij)).trans hG) hb h

end Four

#print axioms coefficient_dvd
#print axioms bound_product
#print axioms bound
#print axioms bound_real
#print axioms zero_of_gap
#print axioms zero_of_small
#print axioms zero_of_small_G
end ChenNovaSeparated
