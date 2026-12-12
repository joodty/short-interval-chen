/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenHalfMark
open Finset
open scoped Classical

noncomputable def score (y : ℕ) (l : List ℕ) : ℝ :=
  1-((l.filter (fun p => p≤y)).length:ℝ)/2

noncomputable def triple (y : ℕ) : List ℕ→ℝ
  | [a,b,_] => ((if y<a then (1:ℝ) else 0)+(if y<b then (1:ℝ) else 0))/2
  | _ => 0

lemma four {a b c d z y : ℕ} {t : List ℕ} (hz : 1≤z) (ha : z≤a) (hbc : b≤c) (hbd : b≤d)
    (hpos : ∀ p∈t,0<p) (hsize : (a::b::c::d::t).prod < z*(y+1)^3) : b≤y := by
  by_contra! h
  have ht : 1≤t.prod := List.prod_pos hpos
  have hb' : y+1≤b := by omega
  have hmain := Nat.mul_le_mul ha (Nat.mul_le_mul hb' (Nat.mul_le_mul (hb'.trans hbc)
    (Nat.mul_le_mul (hb'.trans hbd) ht)))
  simp only [List.prod_cons] at hsize
  have hsmall : z*(y+1)^3 = z*((y+1)*((y+1)*((y+1)*1))) := by ring
  omega

theorem list_bound (y z : ℕ) (l : List ℕ) (hz : 1≤z) (hrough : ∀ p∈l,z≤p)
    (hs : l.Pairwise (·≤·)) (hprod : l.prod<z*(y+1)^3) :
    score y l ≤ (if l.length≤2 then (1:ℝ) else 0)+triple y l := by
  match l with
  | [] => simp [score,triple]
  | [a] => by_cases ha : a≤y <;> simp [score,triple,ha] <;> norm_num
  | [a,b] => by_cases ha : a≤y <;> by_cases hb : b≤y <;> simp [score,triple,ha,hb] <;> norm_num
  | [a,b,c] =>
    by_cases ha : a≤y <;> by_cases hb : b≤y <;> by_cases hc : c≤y <;>
      simp [score,triple,ha,hb,hc,lt_iff_not_ge] <;> norm_num
  | a::b::c::d::t =>
    have hpair := List.pairwise_cons.mp hs
    have htail := List.pairwise_cons.mp hpair.2
    have hab : a≤b := hpair.1 b (by simp)
    have hb := four hz (hrough a (by simp)) (htail.1 c (by simp)) (htail.1 d (by simp))
      (fun p hp => lt_of_lt_of_le (by omega : 0<z) (hrough p (by simp [hp]))) hprod
    have ha := hab.trans hb
    have hc : 2≤((a::b::c::d::t).filter (fun p => decide (p≤y))).length := by
      rw [show (a::b::c::d::t).filter (fun p => decide (p≤y)) =
        a::b::((c::d::t).filter (fun p => decide (p≤y))) by simp [List.filter_cons,ha,hb] ]
      simp
    have hc' : (2:ℝ)≤(((a::b::c::d::t).filter (fun p => decide (p≤y))).length:ℝ) := by exact_mod_cast hc
    have hn : ¬(a::b::c::d::t).length≤2 := by simp
    simp only [score,triple,if_neg hn,zero_add]
    linarith

theorem factor_bound (n z y : ℕ) (hn : 0<n) (hz : 1≤z)
    (hrough : ∀ p∈n.primeFactorsList,z≤p) (hsize : n<z*(y+1)^3) :
    score y n.primeFactorsList ≤ (if n.primeFactorsList.length≤2 then (1:ℝ) else 0)+triple y n.primeFactorsList := by
  apply list_bound y z _ hz hrough (Nat.primeFactorsList_sorted n).pairwise
  simpa only [Nat.prod_primeFactorsList hn.ne'] using hsize

end ChenHalfMark
#print axioms ChenHalfMark.factor_bound
