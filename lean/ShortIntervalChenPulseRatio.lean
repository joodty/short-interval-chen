/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! A denominator lemma with no squarefreeness assumption.
The loss is computed separately at each input fraction. -/
namespace ChenPulse.Conductor
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

variable {ι : Type*} [DecidableEq ι]

def cross (J : Finset ι) (r : ι→ℕ) (i : ι) := ∏ j∈J.erase i,r j

def slope (J : Finset ι) (r a v : ι→ℕ) :=
  ∑ i∈J,a i*(v i*cross J r i)

def loss (J : Finset ι) (r v : ι→ℕ) :=
  ∏ i∈J,Nat.gcd (r i) (v i*cross J r i)

lemma one (J : Finset ι) (r a v : ι→ℕ) {i : ι} (hi : i∈J)
    (ha : Nat.Coprime (a i) (r i)) :
    Nat.gcd (r i) (slope J r a v) ∣ Nat.gcd (r i) (v i*cross J r i) := by
  let m := Nat.gcd (r i) (slope J r a v)
  have hm : m∣r i := Nat.gcd_dvd_left _ _
  have ht : m∣slope J r a v := Nat.gcd_dvd_right _ _
  have hs : m ∣ ∑ j∈J.erase i,a j*(v j*cross J r j) := by
    refine dvd_sum fun j hj => dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ?_ _) _
    apply hm.trans
    apply dvd_prod_of_mem
    exact mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
  rw [slope,←sum_erase_add _ _ hi] at ht
  have hd := (Nat.dvd_add_right hs).mp ht
  exact Nat.dvd_gcd hm ((ha.symm.coprime_dvd_left hm).dvd_of_dvd_mul_left hd)

lemma all (J : Finset ι) (r : ι→ℕ) (n : ℕ) :
    Nat.gcd (∏ i∈J,r i) n ∣ ∏ i∈J,Nat.gcd (r i) n := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [prod_insert hi,prod_insert hi,Nat.gcd_comm,Nat.gcd_comm (r i)]
    rw [Nat.gcd_comm] at ih
    exact (gcd_mul_dvd_mul_gcd n _ _).trans (mul_dvd_mul_left _ ih)

theorem cancellation (J : Finset ι) (r a v : ι→ℕ)
    (ha : ∀ i∈J,Nat.Coprime (a i) (r i)) :
    Nat.gcd (∏ i∈J,r i) (slope J r a v) ∣ loss J r v := by
  apply (all J r _).trans
  exact prod_dvd_prod_of_dvd _ _ fun i hi => one J r a v hi (ha i hi)

theorem period (J : Finset ι) (r a v : ι→ℕ) {t : ℕ}
    (ha : ∀ i∈J,Nat.Coprime (a i) (r i)) (ht : (∏ i∈J,r i) ∣ slope J r a v*t) :
    (∏ i∈J,r i) ∣ loss J r v*t :=
  (dvd_gcd_mul_of_dvd_mul ht).trans (mul_dvd_mul_right (cancellation J r a v ha) _)

#print axioms cancellation
#print axioms period
end ChenPulse.Conductor
