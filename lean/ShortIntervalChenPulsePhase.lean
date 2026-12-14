/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Exact lifting of both inverse phases to a common period, including the
extension where the free variable c has factors in common with B. -/
namespace ChenPulse.Phase

def pole (c k n A D : ℤ) := D*(n+c*k*A)

lemma split {c k n D B m w A a u x : ℤ}
    (hw : B=m*w) (ha : m ∣ A-a)
    (hu : c*B ∣ pole c k n A D*u-1)
    (hx : c*m ∣ pole c k n a D*x-1) :
    c*B ∣ w*(x-u) := by
  have ht : c*m ∣ pole c k n A D*u-1 := by
    apply dvd_trans _ hu
    rw [hw,←mul_assoc]
    exact dvd_mul_right _ _
  have hp : c*m ∣ pole c k n A D - pole c k n a D := by
    obtain ⟨v,hv⟩ := ha
    refine ⟨D*k*v,?_⟩
    unfold pole
    linear_combination c*k*D*hv
  have hz : c*m ∣ x-u := by
    have hs := dvd_mul_of_dvd_left hp (x*u)
    have hr := dvd_mul_of_dvd_left hx u
    have hq := dvd_mul_of_dvd_left ht x
    have h := dvd_sub (dvd_add hs hr) hq
    convert h using 1
    ring
  obtain ⟨v,hv⟩ := hz
  refine ⟨v,?_⟩
  rw [hw,hv]
  ring

theorem combine {c k n D B m₁ m₂ w v A a₁ a₂ u x₁ x₂ : ℤ}
    (hw : B=m₁*w) (hv : B=m₂*v)
    (ha : m₁ ∣ A-a₁) (hb : m₂ ∣ A-a₂)
    (hu : c*B ∣ pole c k n A D*u-1)
    (hx : c*m₁ ∣ pole c k n a₁ D*x₁-1)
    (hy : c*m₂ ∣ pole c k n a₂ D*x₂-1) (N j₁ j₂ : ℤ) :
    c*B ∣ N*(j₁*w*x₁-j₂*v*x₂) - N*(j₁*w-j₂*v)*u := by
  have hp := dvd_mul_of_dvd_left (split hw ha hu hx) (N*j₁)
  have hq := dvd_mul_of_dvd_left (split hv hb hu hy) (N*j₂)
  convert dvd_sub hp hq using 1
  ring

#print axioms combine
end ChenPulse.Phase
