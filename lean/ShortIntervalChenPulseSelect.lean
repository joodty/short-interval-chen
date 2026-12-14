/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPulseCut

/-!
Select a small divisor with large divisor count by three stopping
divisors and the product inequality. Everything is integral.
-/
namespace ChenPulse
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

lemma envelope {n H M : ℕ} (_hn : 0 < n) (hh : 0<H) (h : n^3 ≤ H^4)
    (hm : ∀ d : ℕ,d∣n → d≤H → tau d≤M) :
    tau n^3 ≤ 16*M^4 := by
  have hm1 : 1≤M := (tau_pos (by decide : 0<1)).trans (hm 1 (one_dvd _) hh)
  have pow3 : M^3 ≤ M^4 := Nat.pow_le_pow_right hm1 (by decide)
  by_cases hs : n≤H
  · exact (Nat.pow_le_pow_left (hm n (dvd_refl _) hs) 3).trans
      (pow3.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have h1 := cut (lt_of_not_ge hs) (show n≤H*n from Nat.le_mul_of_pos_left _ hh)
  obtain ⟨a,p,u,hu,ha,hp,hu0,hat,hap,hp'⟩ := h1
  have huH := shrink (Nat.mul_pos ha hp) hu hap
  have huM := hm u ⟨a*p,by rw [hu,mul_comm]⟩ huH
  by_cases h2 : n≤H*u
  · obtain ⟨b,q,v,hv,hb,hq,hv0,hbt,hbq,hq'⟩ := cut (lt_of_not_ge hs) h2
    have hn2 : n = a*p*(b*q)*v := by rw [hu,hv];ring
    have hAp : a*p≤H := shrink hu0 (by rw [hu,mul_comm]) h2
    have hapM := hm (a*p) ⟨u,hu⟩ hAp
    by_cases h3 : n≤H*v
    · obtain ⟨c,r,w,hw,hc,hr,hw0,hct,hcr,hr'⟩ := cut (lt_of_not_ge hs) h3
      have hn3 : n = a*p*(b*q)*(c*r)*w := by rw [hn2,hw];ring
      have hB : n = b*q*(a*p*(c*r)*w) := by rw [hn3];ring
      have hC : n = c*r*(a*p*(b*q)*w) := by rw [hn3];ring
      have hD : n = a*b*c*(p*q*r)*w := by rw [hn3];ring
      have hM1 := hm (a*b*c) ⟨p*q*r*w,by rw [hD,mul_assoc]⟩
        (fit_three hh h hat.le hbt.le hct.le)
      have hM2 := hm _ ⟨c*r,hC.trans (mul_comm ..)⟩ (shrink (Nat.mul_pos hc hr) hC hcr)
      have hM3 := hm _ ⟨b*q,hB.trans (mul_comm ..)⟩ (shrink (Nat.mul_pos hb hq) hB hbq)
      have hM4 : tau (b*q*(c*r)*w) ≤ M := by rw [hv,hw,←mul_assoc] at huM;exact huM
      have hM : tau (a*p*(b*q)*(c*r)) ≤ M*(2*2*2) := by
        rw [show a*p*(b*q)*(c*r) = a*b*c*(p*q*r) by ring]
        exact (ChenNovaRect.tau_mul _ _).trans (Nat.mul_le_mul hM1
          ((ChenNovaRect.tau_mul _ _).trans (Nat.mul_le_mul
            ((ChenNovaRect.tau_mul _ _).trans (Nat.mul_le_mul hp' hq')) hr')))
      rw [hn3]
      apply (fourth (Nat.mul_pos ha hp) (Nat.mul_pos hb hq) (Nat.mul_pos hc hr) hw0).trans
      apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM hM2) hM3) hM4).trans
      rw [show M*(2*2*2)*M*M*M=8*M^4 by ring]
      exact Nat.mul_le_mul_right _ (by decide)
    · have hV := fit_three hh h hat.le hbt.le (le_of_not_ge h3)
      have hZ : n = a*b*v*(p*q) := by rw [hn2];ring
      have hM := hm (a*b*v) ⟨p*q,hZ⟩ hV
      have h4 : tau n ≤ M*(2*2) := by
        rw [hZ]
        exact (ChenNovaRect.tau_mul _ _).trans (Nat.mul_le_mul hM
          ((ChenNovaRect.tau_mul _ _).trans (Nat.mul_le_mul hp' hq')))
      have h5 : tau n ≤ M*M := by
        rw [hu]
        exact (ChenNovaRect.tau_mul _ _).trans (Nat.mul_le_mul hapM huM)
      rw [pow_succ]
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left h4 2) h5).trans_eq (by ring)
  · have hV := fit_three hh h hat.le (le_of_not_ge h2) (show H*1≤ n by omega)
    rw [mul_one] at hV
    have hZ : n = a*u*p := by rw [hu];ring
    have hM := hm (a*u) ⟨p,hZ⟩ hV
    have h4 : tau n ≤ M*2 := by
      rw [hZ]
      exact (ChenNovaRect.tau_mul _ _).trans (Nat.mul_le_mul hM hp')
    apply (Nat.pow_le_pow_left h4 3).trans
    rw [show (M*2)^3=8*M^3 by ring]
    exact Nat.mul_le_mul (by decide) pow3

theorem pick {n H : ℕ} (hn : 0< n) (hh : 0<H) (h : n^3 ≤ H^4) :
    ∃ d∈Icc 1 H,d∣n ∧ tau n^3 ≤ 16*tau d^4 := by
  let S := (Icc 1 H).filter (fun d => d∣n)
  have hs : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hh⟩,one_dvd _⟩⟩
  obtain ⟨d,hd,hm⟩ := exists_max_image S tau hs
  refine ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2,envelope hn hh h ?_⟩
  exact fun t ht ht' => hm t (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ht hn,ht'⟩,ht⟩)

#print axioms envelope
#print axioms pick
end ChenPulse
