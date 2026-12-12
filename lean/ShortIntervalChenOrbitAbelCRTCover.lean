/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTShort

namespace ChenOrbitAbel.CRT
open Finset ChenAqSaw
open scoped Classical
set_option maxHeartbeats 620000

/-- Number of intervals of length q that cover X consecutive integers. -/
def cover (X q : ℕ) : ℕ := (X+q-1)/q

lemma cover_le (X : ℕ) {q : ℕ} (hq : 0 < q) : X ≤ cover X q*q := by
  have h := Nat.div_add_mod (X+q-1) q
  have hm := Nat.mod_lt (X+q-1) hq
  unfold cover
  rw [Nat.mul_comm q] at h
  omega

lemma cover_cost (X : ℕ) {q : ℕ} (hq : 0 < q) :
    (cover X q:ℝ) ≤ X/(q:ℝ)+1 := by
  have h := Nat.div_mul_le_self (X+q-1) q
  have hq' : (0:ℝ) < q := by positivity
  rw [show (X:ℝ)/q+1 = (X+q:ℝ)/q by field_simp,le_div_iff₀ hq']
  unfold cover
  exact_mod_cast h.trans (Nat.sub_le _ _)

variable {N m q k a b A X : ℕ} {S : Finset ℕ}

theorem mass_bound (hm : 0 < m) (hq : 0 < q)
    (hc : m.Coprime q) (hn : N.Coprime m) (hN : N.Coprime q)
    (hk : k.Coprime (m*q)) (hs : S ⊆ Ico A (A+X)) :
    (∑ j∈S,mass N m q (a*(b+k*j))) ≤ 2*(cover X (m*q):ℝ) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hp := Nat.mul_pos hm hq
  rw [←bin_sum hp (cover_le X hp) hs (fun j => mass N m q (a*(b+k*j)))]
  exact (sum_le_sum (fun j (_ : j∈range (cover X (m*q))) =>
    short_mass (a:=a) (b:=b) hc hn hN hk (bin_bound hp hs j))).trans_eq
      (by rw [sum_const,nsmul_eq_mul,card_range,mul_comm])

theorem amp_bound (hq : 0 < q) (hN : N.Coprime q)
    (hk : k.Coprime q) (hs : S ⊆ Ico A (A+X)) :
    (∑ j∈S,amp N q (a*(b+k*j))) ≤ 2*(cover X q:ℝ) := by
  have hu (i : ℕ) : Nat.ModEq 1 i N := by unfold Nat.ModEq;omega
  simpa only [mass,hu,ite_true,Nat.one_mul] using
    mass_bound (a:=a) (b:=b) (by decide : 0 < 1) hq (Nat.coprime_one_left q)
      (Nat.coprime_one_right N) hN (show k.Coprime (1*q) by simpa using hk) hs

lemma mass_plain (hm : 0 < m) (hq : 0 < q) (hc : m.Coprime q)
    (hn : N.Coprime m) (hN : N.Coprime q) (hs : S ⊆ Ico A (A+X)) :
    (∑ j∈S,mass N m q (a*j)) ≤ 2*(cover X (m*q):ℝ) := by
  simpa only [Nat.one_mul,Nat.zero_add] using
    mass_bound (a:=a) (b:=0) hm hq hc hn hN (Nat.coprime_one_left _) hs

#print axioms mass_bound
#print axioms amp_bound
end ChenOrbitAbel.CRT
