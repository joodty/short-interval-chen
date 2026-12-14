/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterPeel

/-! Guaranteed divisor windows, including the gap between the strict
lower cutoff and the classical square-root exponent. -/
namespace ChenAster.Peel
open Real ChenAster.Window
variable {N p d : ℕ}

lemma gate {a d y : ℝ} (hy : 0<y) (hu : y<d) (hx : d-y<a) (hr : a≤d+y)
    (hc : 7*d+5*y<8*a) : feasible a a d y := by
  refine ⟨hy,hu,by simpa using hx,?_⟩
  rw [cost,max_eq_right (by linarith : 0≤d-y+2*y-a)]
  linarith

theorem near (hd : Squarefree d) (hp : p∈d.primeFactors)
    (hlo : 40849/100000≤wt N d) (hhi : wt N d≤425/1000)
    (hm : 31/100≤wt N p) (hu : wt N p≤1/3)
    (hc : ∀ r∈d.primeFactors, r≠p → wt N p + 3*wt N r ≤ 49999/100000) :
    ∃ y : ℕ, y∣d ∧ 18/1000≤wt N y ∧ wt N y≤58/1000 ∧
      feasible (817/2000) (817/2000) (wt N d) (wt N y) := by
  have hr : ∀ r∈d.primeFactors, r≠p → 58/1000<wt N r →
      18/1000≤wt N d-wt N p-wt N r := by
    intro r h he _
    linarith only [hc r h he,hlo,hu]
  obtain ⟨y,hdiv,hl,hh⟩ := peel hd hp (lo:=18/1000) (hi:=58/1000)
    (by norm_num) (by norm_num) (by linarith) (Or.inl (by linarith)) hr
  refine ⟨y,hdiv,hl,hh,?_⟩
  apply gate <;> linarith

theorem far (hd : Squarefree d) (hp : p∈d.primeFactors)
    (hlo : 37124/100000≤wt N d) (hhi : wt N d≤382/1000)
    (hm : 325/1000≤wt N p) (hu : wt N p≤1/3)
    (hc : ∀ r∈d.primeFactors, r≠p → wt N p + 3*wt N r ≤ 49999/100000) :
    ∃ y : ℕ, y∣d ∧ 15/1000≤wt N y ∧ wt N y≤585/10000 ∧
      feasible (297/800) (297/800) (wt N d) (wt N y) := by
  have hr : ∀ r∈d.primeFactors, r≠p → wt N r ≤ 585/10000 := by
    intro r h he
    linarith only [hc r h he,hm]
  obtain ⟨y,hdiv,hl,hh⟩ := peel hd hp (lo:=15/1000) (hi:=585/10000)
    (by norm_num) (by norm_num) (by linarith) (Or.inr hr)
    (fun r h he hh => ((not_lt.mpr (hr r h he)) hh).elim)
  refine ⟨y,hdiv,hl,hh,?_⟩
  apply gate <;> linarith

#print axioms near
#print axioms far
end ChenAster.Peel
