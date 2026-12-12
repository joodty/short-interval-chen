/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenNovaTypeI
open Finset Real
open scoped Classical
set_option maxHeartbeats 900000

lemma translate (N a d : ℕ) (hd : 0<d) (hc : d.Coprime a) :
    ∃ k : ℕ, ∀ b : ℕ, a*b≤N → (d ∣ N-a*b ↔ d ∣ b+k) := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime a d).mpr hc.symm
  let z : ZMod d := -((a:ZMod d)⁻¹*N)
  refine ⟨z.val,?_⟩
  intro b hb
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff,Nat.cast_sub hb,Nat.cast_mul,
    Nat.cast_add,ZMod.natCast_zmod_val]
  have he : (a:ZMod d)*(b+z) = -(N-(a:ZMod d)*b) := by
    dsimp only [z]
    rw [mul_add,mul_neg,←mul_assoc,ZMod.mul_inv_of_unit _ hu]
    ring
  rw [←neg_eq_zero,←he]
  conv_lhs => rw [←mul_zero (a:ZMod d)]
  exact hu.mul_right_inj

lemma counts (L R d : ℕ) (h : L≤R) :
    ((Ioc L R).filter (d∣·)).card + L/d = R/d := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div L d,← Nat.Ioc_filter_dvd_card_eq_div R d,add_comm,
    ←card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) (Ioc_disjoint_Ioc_of_le le_rfl)),
    ←filter_union,Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) h]

lemma shifted (L R k d : ℕ) :
    ((Ioc L R).filter (fun b => d ∣ b+k)).card =
      ((Ioc (L+k) (R+k)).filter (d∣·)).card := by
  apply card_bij' (fun b _ => b+k) (fun c _ => c-k)
  · intro b hb
    simp only [mem_filter,mem_Ioc] at *
    exact ⟨⟨by omega,by omega⟩,hb.2⟩
  · intro c hc
    simp only [mem_filter,mem_Ioc] at *
    rw [Nat.sub_add_cancel (show k≤c by omega)]
    exact ⟨⟨by omega,by omega⟩,hc.2⟩
  · intro b _
    omega
  · intro c hc
    simp only [mem_filter,mem_Ioc] at hc
    omega

lemma count_err (L R k d : ℕ) (hd : 0<d) (hle : L≤R) :
    |(((Ioc L R).filter (fun b => d ∣ b+k)).card:ℝ) - ((R-L:ℕ):ℝ)/d| ≤ 1 := by
  rw [shifted]
  let c := ((Ioc (L+k) (R+k)).filter (d∣·)).card
  have hh : (c:ℝ)+(((L+k)/d:ℕ):ℝ)=(((R+k)/d:ℕ):ℝ) := by
    exact_mod_cast counts (L+k) (R+k) d (by omega)
  have hf (u : ℕ) : (((u+k)/d:ℕ):ℝ)*d ≤ (u:ℝ)+k ∧
      (u:ℝ)+k < ((((u+k)/d:ℕ):ℝ)+1)*d := by
    exact ⟨by exact_mod_cast Nat.div_mul_le_self (u+k) d,
      by exact_mod_cast (show u+k<((u+k)/d+1)*d by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hd)⟩
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  rw [Nat.cast_sub hle,abs_le]
  change -1≤(c:ℝ)-((R:ℝ)-L)/d ∧ (c:ℝ)-((R:ℝ)-L)/d≤1
  constructor <;> field_simp <;> nlinarith only [congrArg (fun x : ℝ => x*d) hh,
    (hf L).1,(hf L).2,(hf R).1,(hf R).2]

theorem progression_err (N a d L R : ℕ) (hd : 0<d) (hc : d.Coprime N) (hle : L≤R)
    (he : a*R ≤ N) :
    |(((Ioc L R).filter (fun b => d ∣ N-a*b)).card:ℝ) -
      ((R-L:ℕ):ℝ)*(if d.Coprime a then 1/(d:ℝ) else 0)| ≤ 1 := by
  by_cases h : d.Coprime a
  · obtain ⟨k,hk⟩ := translate N a d hd h
    have hs : (Ioc L R).filter (fun b => d ∣ N-a*b) =
        (Ioc L R).filter (fun b => d ∣ b+k) := by
      apply filter_congr
      exact fun b hb => hk b ((Nat.mul_le_mul_left a (mem_Ioc.mp hb).2).trans he)
    rw [if_pos h,mul_one_div,hs]
    exact count_err L R k d hd hle
  · have hs : (Ioc L R).filter (fun b => d ∣ N-a*b) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      obtain ⟨hi,hb⟩ := mem_filter.mp hb
      have ht := (Nat.mul_le_mul_left a (mem_Ioc.mp hi).2).trans he
      have hg : Nat.gcd d a ∣ N := by
        have hl := dvd_add ((Nat.gcd_dvd_left d a).trans hb)
          ((Nat.gcd_dvd_right d a).trans (dvd_mul_right a b))
        rwa [Nat.sub_add_cancel ht] at hl
      exact h (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left d a) hg))
    simp [h,hs]

#print axioms progression_err
end ChenNovaTypeI
