/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasFit

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

noncomputable def lo (N : ℕ) (v : ℝ) := ⌊(N:ℝ)^v⌋₊
noncomputable def bot (N : ℕ) := ⌈(N:ℝ)^(458/1000:ℝ)⌉₊
noncomputable def top (N : ℕ) := lo N (49999/100000)+1
noncomputable def saving (N : ℕ) := (N:ℝ)^(4/100:ℝ)

lemma gap {x y : ℝ} (h : x<y) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,C*(N:ℝ)^x ≤ (N:ℝ)^y := by
  have hg := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C
  filter_upwards [hg,eventually_gt_atTop (0:ℕ)] with N ht hn
  have hp : (0:ℝ)<N := by positivity
  have hq : C ≤ (N:ℝ)^(y-x) := ht
  apply (mul_le_mul_of_nonneg_right hq (Real.rpow_pos_of_pos hp x).le).trans_eq
  rw [←Real.rpow_add hp,sub_add_cancel]

lemma lo_le (N : ℕ) (v : ℝ) : (lo N v:ℝ) ≤ (N:ℝ)^v := Nat.floor_le (by positivity)

lemma le_lo {N : ℕ} (hn : 1≤N) {v : ℝ} (hv : 0≤v) : (N:ℝ)^v ≤ 2*lo N v := by
  have hp := Real.one_le_rpow (show (1:ℝ)≤N by exact_mod_cast hn) hv
  have ht : (1:ℝ)≤lo N v := by exact_mod_cast (Nat.le_floor (by simpa using hp : ((1:ℕ):ℝ)≤(N:ℝ)^v))
  have hl : (N:ℝ)^v < (lo N v:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

lemma top_hi {N : ℕ} (hn : 1≤N) : (top N:ℝ) ≤ 2*(N:ℝ)^(49999/100000:ℝ) := by
  have hp := Real.one_le_rpow (show (1:ℝ)≤N by exact_mod_cast hn) (by norm_num : (0:ℝ)≤49999/100000)
  unfold top
  rw [Nat.cast_add,Nat.cast_one]
  linarith [lo_le N (49999/100000)]

lemma bot_hi {N : ℕ} (hn : 1≤N) : (bot N:ℝ) ≤ 2*(N:ℝ)^(458/1000:ℝ) := by
  have hp := Real.one_le_rpow (show (1:ℝ)≤N by exact_mod_cast hn) (by norm_num : (0:ℝ)≤458/1000)
  unfold bot
  linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ)≤(N:ℝ)^(458/1000:ℝ))]

structure Scope (v w t : ℝ) : Prop where
  low : 3/10≤v
  high : w<41/100
  order : v≤w
  spread : w<v+4/100
  start : v+49999/100000<t
  gain : w+49999/100000-4/100<t

lemma near_scope : Scope (317/1000) (355/1000) (817/1000) := by constructor <;> norm_num
lemma wide_scope : Scope (37125/100000) (40925/100000) (87125/100000) := by constructor <;> norm_num

#print axioms near_scope
#print axioms wide_scope
end ChenAtlasWeil
