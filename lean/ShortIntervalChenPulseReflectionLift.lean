/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenHourPairsScale

/-!
Integer form of the simultaneous-shift identity L1 and the inverse phase
used in K6. There is no hypothesis that c and B are relatively prime.
An inverse at modulus m is recorded by divisibility of a*u-1 by m.
-/
namespace ChenPulse.ReflectionLift
set_option maxHeartbeats 600000

def inverse (m a u : ℤ) : Prop := m ∣ a*u-1

variable {E F M x y z u u₁ u₂ a b n c k A A₁ A₂ D v w : ℤ}

lemma transfer (h : inverse E x u) (hd : E ∣ y-x) :
    inverse E y u := by
  unfold inverse at *
  have hp := dvd_add h (dvd_mul_of_dvd_left hd u)
  convert hp using 1
  ring

lemma restrict (h : inverse M x u) (hE : E ∣ M) :
    inverse E x u := dvd_trans hE h

lemma unique (h : inverse E x u₁) (k : inverse E x u₂) :
    E ∣ u₁-u₂ := by
  have hp := dvd_sub (dvd_mul_of_dvd_left h u₂) (dvd_mul_of_dvd_left k u₁)
  convert hp using 1
  ring

lemma common (h : inverse E x u₁) (k : inverse F x u₂)
    (hd : M ∣ E*F) :
    inverse M x (u₁+u₂-x*u₁*u₂) := by
  unfold inverse at *
  have hp := dvd_trans hd (mul_dvd_mul h k)
  have hn := dvd_neg.mpr hp
  convert hn using 1
  ring

lemma shift (h : v ∣ A-A₁) :
    c*v ∣ D*(n+c*k*A)-D*(n+c*k*A₁) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨D*k*t,?_⟩
  linear_combination D*c*k*ht

lemma simultaneous (h₁ : v ∣ A-A₁) (h₂ : w ∣ A-A₂)
    (ha : M = (c*v)*a) (hb : M = (c*w)*b) (hd : M ∣ (c*v)*(c*w)) :
    ((∃ v₁, inverse (c*v) (D*(n+c*k*A₁)) v₁) ∧
     (∃ v₂, inverse (c*w) (D*(n+c*k*A₂)) v₂)) ↔
    ∃ v₀, inverse M (D*(n+c*k*A)) v₀ := by
  have hv : c*v ∣ M := ⟨a,ha⟩
  have hw : c*w ∣ M := ⟨b,hb⟩
  constructor
  · rintro ⟨⟨v₁,p₁⟩,⟨v₂,p₂⟩⟩
    exact ⟨_,common (transfer p₁ (shift h₁)) (transfer p₂ (shift h₂)) hd⟩
  · rintro ⟨v₀,p₀⟩
    have h₁' : v ∣ A₁-A := by simpa only [neg_sub] using (dvd_neg.mpr h₁)
    have h₂' : w ∣ A₂-A := by simpa only [neg_sub] using (dvd_neg.mpr h₂)
    exact ⟨⟨v₀,transfer (restrict p₀ hv) (shift h₁')⟩,
      ⟨v₀,transfer (restrict p₀ hw) (shift h₂')⟩⟩

lemma difference {N j₁ j₂ : ℤ} (h₁ : v ∣ A-A₁) (h₂ : w ∣ A-A₂)
    (ha : M = (c*v)*a) (hb : M = (c*w)*b)
    (p₁ : inverse (c*v) (D*(n+c*k*A₁)) u₁)
    (p₂ : inverse (c*w) (D*(n+c*k*A₂)) u₂)
    (p : inverse M (D*(n+c*k*A)) u) :
    M ∣ (a*j₁*N*u₁ - b*j₂*N*u₂) - N*(j₁*a-j₂*b)*u := by
  have hv : c*v ∣ M := ⟨a,ha⟩
  have hw : c*w ∣ M := ⟨b,hb⟩
  obtain ⟨r,hr⟩ := unique (transfer p₁ (shift h₁)) (restrict p hv)
  obtain ⟨s,hs⟩ := unique (transfer p₂ (shift h₂)) (restrict p hw)
  refine ⟨N*(j₁*r-j₂*s),?_⟩
  linear_combination a*j₁*N*hr - b*j₂*N*hs - j₁*N*r*ha + j₂*N*s*hb

#print axioms simultaneous
#print axioms difference
end ChenPulse.ReflectionLift
