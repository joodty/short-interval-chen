/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPulseShear

/-! Integer stopping divisors. Removing a single prime from the chosen
prefix puts that prefix below n/H and costs at most a factor two. -/
namespace ChenPulse
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

lemma cut {n H m : ℕ} (hn : H< n) (hm : n≤H*m) :
    ∃ a p r : ℕ, m = a*p*r ∧ 0<a ∧ 0<p ∧ 0<r ∧
      H*a< n ∧ n≤H*(a*p) ∧ tau p ≤ 2 := by
  let S := m.divisors.filter fun t => n≤H*t
  have hm0 : m≠0 := by intro h;rw [h,mul_zero] at hm;omega
  have hs : S.Nonempty := ⟨m,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hm0⟩,hm⟩⟩
  let d := S.min' hs
  obtain ⟨hd,hu⟩ := mem_filter.mp (S.min'_mem hs)
  change n≤H*d at hu
  have hd0 : 0<d := Nat.pos_of_mem_divisors hd
  have hd1 : d≠1 := by intro h;rw [h,mul_one] at hu;omega
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd1
  obtain ⟨a,ha⟩ := hpd
  have ha0 : 0<a := by rw [ha] at hd0;exact Nat.pos_of_mul_pos_left hd0
  have hdv : d∣m := Nat.dvd_of_mem_divisors hd
  obtain ⟨r,hr⟩ := hdv
  have hr0 : 0<r := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hr;exact hm0 hr
  rw [mul_comm] at ha
  have ht : H*a< n := by
    by_contra! h
    have hv : a∣d := ⟨p,ha⟩
    have hs' : a∈S := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hv.trans (show d∣m from ⟨r,hr⟩),hm0⟩,h⟩
    have hg : d≤a := S.min'_le a hs'
    have ht' : a<a*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt ha0
    omega
  refine ⟨a,p,r,by rw [hr,ha],ha0,hp.pos,hr0,ht,by rwa [←ha],?_⟩
  rw [tau,hp.divisors]
  simp [hp.ne_one.symm]

lemma fit_three {n H a b c : ℕ} (hh : 0<H) (h : n^3 ≤ H^4)
    (ha : H*a≤ n) (hb : H*b≤ n) (hc : H*c≤ n) : a*b*c≤H := by
  apply le_of_mul_le_mul_left _ (by positivity : 0<H^3)
  calc
    _ = H*a*(H*b)*(H*c) := by ring
    _ ≤ n*n*n := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = n^3 := by ring
    _ ≤ H^4 := h
    _ = _ := by ring

lemma shrink {n H t r : ℕ} (ht : 0<t) (hd : n=t*r) (h : n≤H*t) : r≤H := by
  rw [hd,mul_comm H] at h
  exact Nat.le_of_mul_le_mul_left h ht

#print axioms cut
#print axioms fit_three
end ChenPulse
