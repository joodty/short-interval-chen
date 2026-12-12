/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenLiftSplitPower

/-! Beyond W² the prime term depends only on the integer n=p*d, provided
d is at most W. It is supported on products u*j with u≤W and j prime,
and this description is unique. -/
namespace ChenLift
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

variable {W d p u v j k : ℕ}

lemma large_of_product (hu : u≤W) (hn : W*W<u*j) : W<j := by
  by_contra! h
  exact hn.not_ge (Nat.mul_le_mul hu h)

theorem lift_unique (hu : u≤W) (hv : v≤W) (hj : j.Prime) (hk : k.Prime)
    (hn : W*W<u*j) (he : u*j=v*k) : u=v ∧ j=k := by
  have hl := large_of_product hu hn
  have hv₀ : 0<v := Nat.pos_of_ne_zero (by
    intro h
    rw [he,h,zero_mul] at hn
    omega)
  have hd : j∣v*k := by rw [←he]; exact dvd_mul_left _ _
  have h : j∣k := (hj.dvd_mul.mp hd).resolve_left
    (Nat.not_dvd_of_pos_of_lt hv₀ (hv.trans_lt hl))
  have h' : j=k := (Nat.dvd_prime hk).mp h |>.resolve_left hj.ne_one
  rw [h'] at he
  exact ⟨Nat.mul_right_cancel hk.pos he,h'⟩

lemma prime_source (hd : 0<d) (he : onlyPrime W d p ≠ 0) :
    ∃ u j : ℕ, u≤W ∧ j.Prime ∧ p*d=u*j := by
  obtain ⟨b,hb,hv⟩ := exists_ne_zero_of_sum_ne_zero he
  have hh : b∣p ∧ W<d*(p/b) ∧ (p/b).Prime := by
    by_contra h
    exact hv (ite_eq_right h)
  refine ⟨b*d,p/b,(Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp hb).2,hh.2.2,?_⟩
  rw [show b*d*(p/b)=b*(p/b)*d by ring,Nat.mul_div_cancel' hh.1]

theorem onlyPrime_of_large (hd : d∈Ioc 0 W) (hn : W*W<p*d)
    (hu : u≤W) (hj : j.Prime) (he : p*d=u*j) :
    onlyPrime W d p = Real.log j := by
  obtain ⟨hd₀,hdw⟩ := mem_Ioc.mp hd
  have hn' : W*W<u*j := he ▸ hn
  have hl := large_of_product hu hn'
  have hc : j.Coprime d := hj.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hd₀ (hdw.trans_lt hl))
  have hdu : d∣u := hc.symm.dvd_of_dvd_mul_right (show d∣u*j by
    rw [←he]
    exact dvd_mul_left _ _)
  obtain ⟨b,rfl⟩ := hdu
  have hb : 0<b := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero,zero_mul] at hn'
    omega)
  have hb' : b∈Ioc 0 (W/d) := mem_Ioc.mpr
    ⟨hb,(Nat.le_div_iff_mul_le hd₀).mpr (by rw [Nat.mul_comm]; exact hu)⟩
  have hp : p=b*j := Nat.mul_right_cancel hd₀
    (he.trans (show d*b*j=b*j*d by ring))
  have hj' : p/b=j := by rw [hp,Nat.mul_div_cancel_left _ hb]
  rw [onlyPrime,sum_eq_single_of_mem b hb']
  · rw [hj',if_pos ⟨by rw [hp]; exact dvd_mul_right _ _,
      hl.trans_le (Nat.le_mul_of_pos_left _ hd₀),hj⟩]
  intro c hc' hcb
  apply if_neg
  rintro ⟨hdiv,_,hpr⟩
  have hc'' : d*c≤W := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd₀).mp (mem_Ioc.mp hc').2
  have he' : d*b*j=d*c*(p/c) := by
    rw [←he,show d*c*(p/c)=c*(p/c)*d by ring,Nat.mul_div_cancel' hdiv]
  exact hcb (Nat.mul_left_cancel hd₀ (lift_unique hu hc'' hj hpr hn' he').1.symm)

theorem onlyPrime_fixed (hd : d∈Ioc 0 W) (hn : W*W<p*d) :
    onlyPrime W d p = onlyPrime W 1 (p*d) := by
  have h₁ : 1∈Ioc 0 W := mem_Ioc.mpr
    ⟨Nat.one_pos,(mem_Ioc.mp hd).1.trans_le (mem_Ioc.mp hd).2⟩
  by_cases he : ∃ u j : ℕ, u≤W ∧ j.Prime ∧ p*d=u*j
  · obtain ⟨u,j,hu,hj,he⟩ := he
    rw [onlyPrime_of_large hd hn hu hj he,
      onlyPrime_of_large (p:=p*d) h₁ (by simpa using hn) hu hj (by simpa using he)]
  have ha : onlyPrime W d p = 0 := by
    by_contra h
    exact he (prime_source (mem_Ioc.mp hd).1 h)
  have hb : onlyPrime W 1 (p*d) = 0 := by
    by_contra h
    apply he
    simpa using prime_source Nat.one_pos h
  rw [ha,hb]

#print axioms lift_unique
#print axioms onlyPrime_of_large
#print axioms onlyPrime_fixed
end
end ChenLift
