/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! A row count for pairs sharing a large divisor coprime to the target.
For each possible common divisor, all surviving indices lie in a single
residue class. The product window restricts the length of this class. -/

namespace ChenNovaRect
open Finset
open scoped Classical
set_option maxHeartbeats 700000

def shared (G N t u : ℕ) : Prop :=
  ∃ d : ℕ, G ≤ d ∧ d.Coprime N ∧ d ∣ N-t ∧ d ∣ N-u

lemma shared_symm {G N t u : ℕ} : shared G N t u ↔ shared G N u t := by
  unfold shared
  exact exists_congr fun _ => by tauto

/-- The presence of even one index forces coprimality with its multiplier. -/
lemma shared_coprime {N a d k : ℕ} (hc : d.Coprime N) (hk : a*k ≤ N)
    (hd : d ∣ N-a*k) : d.Coprime a := by
  have hg : Nat.gcd d a ∣ N := by
    have hl := dvd_add ((Nat.gcd_dvd_left d a).trans hd)
      ((Nat.gcd_dvd_right d a).trans (dvd_mul_right a k))
    rwa [Nat.sub_add_cancel hk] at hl
  exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left d a) hg)

/-- Count a single residue class relative to its least element. -/
lemma shared_row {G N L R i a d : ℕ} {s : Finset ℕ}
    (hi : 0 < i) (hG : 1 ≤ G) (hd : G ≤ d) (hc : d.Coprime N)
    (hs : ∀ k∈s, i*k∈Ioc L R ∧ a*k < N ∧ d ∣ N-a*k) :
    s.card*i*G ≤ R-L+i*G := by
  by_cases hne : s.Nonempty
  · let m := s.min' hne
    have hm : m∈s := min'_mem s hne
    have hmin : ∀ k∈s, m ≤ k := fun k hk => min'_le s k hk
    obtain ⟨hmw,hmn,hmd⟩ := hs m hm
    have hca := shared_coprime hc hmn.le hmd
    have hdiv (k : ℕ) (hk : k∈s) : d ∣ k-m := by
      obtain ⟨_,hkn,hkd⟩ := hs k hk
      have hdiff := Nat.dvd_sub hmd hkd
      apply hca.dvd_of_dvd_mul_left
      rw [Nat.mul_sub,show a*k-a*m=(N-a*m)-(N-a*k) by omega]
      exact hdiff
    let B := (R-L)/(i*G)
    have hcard : s.card ≤ (Icc 0 B).card := by
      apply card_le_card_of_injOn (fun k => (k-m)/d)
      · intro k hk
        refine mem_Icc.mpr ⟨Nat.zero_le _,?_⟩
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos hi hG)).mpr
        calc
          (k-m)/d*(i*G) ≤ (k-m)/d*(i*d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left i hd)
          _ = i*((k-m)/d*d) := by ring
          _ = i*k-i*m := by rw [Nat.div_mul_cancel (hdiv k hk),Nat.mul_sub]
          _ ≤ R-L := by
            have hupper := (mem_Ioc.mp (hs k hk).1).2
            have hlower := (mem_Ioc.mp hmw).1
            omega
      · intro k hk l hl heq
        have he := congrArg (fun x : ℕ => x*d) heq
        dsimp only at he
        rw [Nat.div_mul_cancel (hdiv k hk),Nat.div_mul_cancel (hdiv l hl)] at he
        have hk' := hmin k hk
        have hl' := hmin l hl
        omega
    rw [Nat.card_Icc,Nat.sub_zero] at hcard
    rw [mul_assoc]
    apply (Nat.mul_le_mul_right (i*G) hcard).trans
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self (R-L) (i*G)) _
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,zero_mul,zero_mul]
    exact Nat.zero_le _

theorem shared_count_core {G N L R V i a t : ℕ}
    (hG : 1 ≤ G) (hi : 0 < i) (ht : t < N) :
    ((Ioc V R).filter (fun k => i*k∈Ioc L R ∧ a*k < N ∧ shared G N t (a*k))).card*i*G ≤
      (N-t).divisors.card*(R-L+i*G) := by
  let T := (Ioc V R).filter (fun k => i*k∈Ioc L R ∧ a*k < N ∧ shared G N t (a*k))
  let D := (N-t).divisors.filter (fun d => G ≤ d ∧ d.Coprime N)
  let S := fun d : ℕ => (Ioc V R).filter (fun k => i*k∈Ioc L R ∧ a*k < N ∧ d ∣ N-a*k)
  have hsub : T ⊆ D.biUnion S := by
    intro k hk
    obtain ⟨hk,hw,ha,d,hgd,hc,hdt,hdk⟩ := mem_filter.mp hk
    have hd : d∈D := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdt,(Nat.sub_pos_of_lt ht).ne'⟩,hgd,hc⟩
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hk,hw,ha,hdk⟩⟩
  have hcount : T.card ≤ ∑ d∈D, (S d).card :=
    (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ (∑ d∈D, (S d).card)*i*G := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcount)
    _ = ∑ d∈D, (S d).card*i*G := by rw [sum_mul,sum_mul]
    _ ≤ ∑ _d∈D, (R-L+i*G) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨_,hgd,hc⟩ := mem_filter.mp hd
      exact shared_row (a:=a) hi hG hgd hc (fun _ hk => (mem_filter.mp hk).2)
    _ = D.card*(R-L+i*G) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

set_option linter.unusedVariables false in
/-- The bound in the ambient window notation. The count itself only uses
positivity of the row index, positivity of G and the upper bound on t. -/
theorem shared_count {G N L R V i a t : ℕ} (hL : L ≤ R) (hR : R < N)
    (hv : R ≤ (R-L)*V) (hG : 1 ≤ G) (hi : i∈Ioc V R) (ht : t < N) (ha : 0 < a) :
    ((Ioc V R).filter (fun k => i*k∈Ioc L R ∧ a*k < N ∧ shared G N t (a*k))).card*i*G ≤
      (N-t).divisors.card*(R-L+i*G) := by
  exact shared_count_core hG ((Nat.zero_le V).trans_lt (mem_Ioc.mp hi).1) ht

#print axioms shared_symm
#print axioms shared_row
#print axioms shared_count_core
#print axioms shared_count
end ChenNovaRect
