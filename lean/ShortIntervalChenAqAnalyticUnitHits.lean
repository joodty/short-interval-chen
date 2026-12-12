/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitBase
import ShortIntervalChenAqAnalyticHits

/-! Four positive terms suffice for the unit-centered rows, even when
the two conductors agree or are not squarefree. -/
namespace ChenAqUnit
open Finset Real ChenAqAnalytic
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable def atom (N d y : ℕ) : ℝ :=
  if Nat.ModEq d y N then (d:ℝ) else 0

lemma atom_one (N y : ℕ) : atom N 1 y = 1 := by
  have ht : Nat.ModEq 1 y N := by unfold Nat.ModEq;omega
  simp [atom,ht]

lemma atom_nn (N d y : ℕ) : 0 ≤ atom N d y := by
  unfold atom
  split <;> positivity

lemma atom_support {N m y : ℕ} (hm : 0 < m) (hy : y≤N) :
    (m.totient:ℝ)*|row N m y| ≤ atom N m y + atom N 1 y := by
  have hφ : (m.totient:ℝ)≤ m := by exact_mod_cast Nat.totient_le m
  have hφp : (0:ℝ)< m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  rw [atom_one,row]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hφp.le).trans
  rw [mul_add]
  apply add_le_add
  · unfold atom
    simp only [Nat.modEq_iff_dvd' hy]
    split <;> simp [hφ]
  · split
    · rw [abs_of_nonneg (by positivity : (0:ℝ)≤1/m.totient),mul_div_cancel₀ _ hφp.ne']
    · simp

lemma product_count (T : Finset ℕ) (N a b c k d e : ℕ) :
    (∑ j∈T, atom N d (a*(c+k*j))*atom N e (b*(c+k*j))) =
      ((hits T N a b c k d e).card:ℝ) * ((d*e:ℕ):ℝ) := by
  unfold hits
  rw [←nsmul_eq_mul,←sum_const,sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hr : Nat.ModEq d (a*(c+k*j)) N <;>
    by_cases hs : Nat.ModEq e (b*(c+k*j)) N <;> simp [atom,hr,hs]

lemma exact_hit {N q d e a c k B t i : ℕ} {T : Finset ℕ}
    (hq : 0<q) (hd : d∣q) (he : e∣q) (hN : N.Coprime (d*e)) (hk : k.Coprime (d*e))
    (ht : t.Coprime (Nat.gcd d e)) (hT : T⊆Ioc B (B+q)) :
    (hits T N a (a+t*i) c k d e).card * (d*e) ≤
      if Nat.gcd d e ∣ i then q*Nat.gcd d e else 0 := by
  split
  · let S := hits T N a (a+t*i) c k d e
    have hl := Nat.lcm_dvd hd he
    have hw : S.card ≤ q/(Nat.lcm d e) := by
      apply cardinal_one_class hq hl ((filter_subset _ _).trans hT)
      intro i hi j hj
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
      obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hj
      exact Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨same_class
        (Nat.coprime_mul_iff_right.mp hN).1 (Nat.coprime_mul_iff_right.mp hk).1 h₁ h₃,
        same_class (Nat.coprime_mul_iff_right.mp hN).2 (Nat.coprime_mul_iff_right.mp hk).2 h₂ h₄⟩
    calc
      _ = (S.card*Nat.lcm d e)*Nat.gcd d e := by
        rw [mul_assoc,mul_comm (Nat.lcm d e),Nat.gcd_mul_lcm]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hw).trans_eq
        (Nat.div_mul_cancel hl))
  · rename_i hbad
    have hx : hits T N a (a+t*i) c k d e = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hj
      have hi := shared_hit (Nat.coprime_mul_iff_right.mp hN).1 (dvd_refl d) (dvd_refl e) h1 h2
      have hd' := hi.trans (Nat.gcd_dvd_right _ _)
      have he' : Nat.dist a (a+t*i) = t*i := by unfold Nat.dist; omega
      rw [he'] at hd'
      exact hbad (ht.symm.dvd_of_dvd_mul_left hd')
    rw [hx,card_empty,zero_mul]

theorem shift_count {N q d e k t K : ℕ} (hq : 0<q) (hd : d∣q) (he : e∣q)
    (hN : N.Coprime (d*e)) (hk : k.Coprime (d*e)) (ht : t.Coprime (Nat.gcd d e))
    (T : ℕ → Finset ℕ) (a c B : ℕ → ℕ)
    (hT : ∀ i∈Ioc 0 K, T i ⊆ Ioc (B i) (B i+q)) :
    (∑ i∈Ioc 0 K, ∑ j∈T i, atom N d (a i*(c i+k*j))*
        atom N e ((a i+t*i)*(c i+k*j))) ≤ (q:ℝ)*K := by
  simp_rw [product_count]
  have hh : (∑ i∈Ioc 0 K, (hits (T i) N (a i) (a i+t*i) (c i) k d e).card * (d*e))
      ≤ q*K := by
    apply (sum_le_sum fun i hi => exact_hit (a:=a i) (c:=c i) hq hd he hN hk ht (hT i hi)).trans
    rw [←sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,smul_eq_mul,
      mul_left_comm,mul_comm (K / Nat.gcd d e)]
    exact Nat.mul_le_mul_left q (Nat.mul_div_le _ _)
  exact_mod_cast hh

#print axioms shift_count
end ChenAqUnit
