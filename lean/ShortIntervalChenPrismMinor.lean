/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! A common divisor of the two diagonal products of a reflected
rectangle divides its determinant. For moduli coprime to the centre
only the two coordinate separations remain. -/
namespace ChenPrism
set_option maxHeartbeats 700000

theorem minor_identity (N r s j k : ℕ) :
    ((N:ℤ)-(r:ℤ)*j)*((N:ℤ)-(s:ℤ)*k) - ((N:ℤ)-(r:ℤ)*k)*((N:ℤ)-(s:ℤ)*j) =
      (N:ℤ)*((r:ℤ)-s)*((k:ℤ)-j) := by
  ring

private lemma abs_dist (x y : ℕ) : ((x:ℤ)-y).natAbs = Nat.dist x y := by
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h, ← Int.natAbs_neg, neg_sub, ← Int.ofNat_sub h]
    rfl
  · rw [Nat.dist_eq_sub_of_le_right h, ← Int.ofNat_sub h]
    rfl

variable {N r s j k t Q : ℕ}

theorem minor_dvd (ht : t.Coprime N) (hrj : r*j<N) (hrk : r*k<N)
    (hsj : s*j<N) (hsk : s*k<N)
    (h₁ : t∣(N-r*j)*(N-s*k)) (h₂ : t∣(N-r*k)*(N-s*j)) :
    t∣Nat.dist r s * Nat.dist j k := by
  have hi := dvd_sub (Int.natCast_dvd_natCast.mpr h₁) (Int.natCast_dvd_natCast.mpr h₂)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrj.le, Nat.cast_sub hsk.le,
    Nat.cast_sub hrk.le, Nat.cast_sub hsj.le] at hi
  simp only [Nat.cast_mul, minor_identity] at hi
  have hh := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hi)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, abs_dist, abs_dist,
    Nat.dist_comm k j, Nat.mul_assoc] at hh
  exact ht.dvd_of_dvd_mul_left hh

lemma minor_dvd_lt (hd : t∣Nat.dist r s * Nat.dist j k)
    (hrs : r≠s) (hjk : j≠k) (hR : Nat.dist r s<Q) (hJ : Nat.dist j k<Q) :
    t<Q^2 := by
  have hr : 0<Nat.dist r s := Nat.pos_of_ne_zero (fun h => hrs (Nat.eq_of_dist_eq_zero h))
  have hj : 0<Nat.dist j k := Nat.pos_of_ne_zero (fun h => hjk (Nat.eq_of_dist_eq_zero h))
  rw [sq]
  exact (Nat.le_of_dvd (Nat.mul_pos hr hj) hd).trans_lt
    ((Nat.mul_lt_mul_of_pos_right hR hj).trans (Nat.mul_lt_mul_of_pos_left hJ (hr.trans hR)))

theorem minor_lt (ht : t.Coprime N) (hrj : r*j<N) (hrk : r*k<N)
    (hsj : s*j<N) (hsk : s*k<N)
    (h₁ : t∣(N-r*j)*(N-s*k)) (h₂ : t∣(N-r*k)*(N-s*j))
    (hrs : r≠s) (hjk : j≠k) (hR : Nat.dist r s<Q) (hJ : Nat.dist j k<Q) :
    t<Q^2 :=
  minor_dvd_lt (minor_dvd ht hrj hrk hsj hsk h₁ h₂) hrs hjk hR hJ

lemma reflected_coprime (ht : t.Coprime N) (hrj : r*j<N) (h : t∣N-r*j) :
    t.Coprime r ∧ t.Coprime j := by
  have hh := (Nat.modEq_iff_dvd' hrj.le).mpr h
  have hc : (r*j).Coprime t := hh.gcd_eq.trans ht.symm
  exact Nat.coprime_mul_iff_right.mp hc.symm

theorem same_row_dvd (ht : t.Coprime N) (hrj : r*j<N) (hrk : r*k<N)
    (h₁ : t∣N-r*j) (h₂ : t∣N-r*k) : t∣Nat.dist j k := by
  have htr := (reflected_coprime ht hrj h₁).1
  have hx := (Nat.modEq_iff_dvd' hrj.le).mpr h₁
  have hy := (Nat.modEq_iff_dvd' hrk.le).mpr h₂
  have hz := Nat.ModEq.cancel_left_of_coprime htr (hx.trans hy.symm)
  rcases le_total j k with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    exact (Nat.modEq_iff_dvd' h).mp hz
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact (Nat.modEq_iff_dvd' h).mp hz.symm

theorem same_column_dvd (ht : t.Coprime N) (hrj : r*j<N) (hsj : s*j<N)
    (h₁ : t∣N-r*j) (h₂ : t∣N-s*j) : t∣Nat.dist r s := by
  rw [Nat.mul_comm r j] at hrj h₁
  rw [Nat.mul_comm s j] at hsj h₂
  exact same_row_dvd ht hrj hsj h₁ h₂

#print axioms minor_identity
#print axioms minor_dvd
#print axioms minor_lt
#print axioms same_row_dvd
#print axioms same_column_dvd
end ChenPrism
