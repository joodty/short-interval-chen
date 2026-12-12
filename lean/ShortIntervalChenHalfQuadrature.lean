/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib
namespace ChenHalfQuadrature
open Finset Real
def bits (i j : ℕ) := (if 281 ≤ i then 1 else 0)+(if 281 ≤ j then 1 else 0)
def den (i j : ℕ) := 2*i*j*(960-i-j-2)
def ticket (i j : ℕ) := (bits i j*960*10^9+den i j-1)/den i j
def rowAux (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => rowAux i j + ticket i (i+j)
def row (i : ℕ) := rowAux i ((960-i)/2+1-i)
def table : ℕ → ℕ
  | 0 => 0
  | i+1 => table i+row (117+i)

lemma table_add (a b : ℕ) : table (a+b)=table a+∑ i∈range b,row (117+a+i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    change table (a+b+1)=table a+∑ i∈range (b+1),row (117+a+i)
    rw [table,ih,sum_range_succ]
    simp only [←Nat.add_assoc]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem block0 : (∑ i∈range 12,row (117+i))=38775575 := by decide +kernel
theorem block1 : (∑ i∈range 12,row (129+i))=34692599 := by decide +kernel
theorem block2 : (∑ i∈range 12,row (141+i))=31239372 := by decide +kernel
theorem block3 : (∑ i∈range 12,row (153+i))=28269814 := by decide +kernel
theorem block4 : (∑ i∈range 12,row (165+i))=25678875 := by decide +kernel
theorem block5 : (∑ i∈range 12,row (177+i))=23388993 := by decide +kernel
theorem block6 : (∑ i∈range 12,row (189+i))=21341565 := by decide +kernel
theorem block7 : (∑ i∈range 12,row (201+i))=19491307 := by decide +kernel
theorem block8 : (∑ i∈range 12,row (213+i))=17802713 := by decide +kernel
theorem block9 : (∑ i∈range 12,row (225+i))=16247358 := by decide +kernel
theorem block10 : (∑ i∈range 12,row (237+i))=14802166 := by decide +kernel
theorem block11 : (∑ i∈range 12,row (249+i))=13448143 := by decide +kernel
theorem block12 : (∑ i∈range 12,row (261+i))=12169318 := by decide +kernel
theorem block13 : (∑ i∈range 12,row (273+i))=14287149 := by decide +kernel
theorem block14 : (∑ i∈range 12,row (285+i))=16118929 := by decide +kernel
theorem block15 : (∑ i∈range 12,row (297+i))=9595769 := by decide +kernel
theorem block16 : (∑ i∈range 12,row (309+i))=3186491 := by decide +kernel
theorem table_exact : table 204=340536136 := by
  rw [show 204=192+12 by decide,table_add,show 117+192=309 by decide,block16]
  rw [show 192=180+12 by decide,table_add,show 117+180=297 by decide,block15]
  rw [show 180=168+12 by decide,table_add,show 117+168=285 by decide,block14]
  rw [show 168=156+12 by decide,table_add,show 117+156=273 by decide,block13]
  rw [show 156=144+12 by decide,table_add,show 117+144=261 by decide,block12]
  rw [show 144=132+12 by decide,table_add,show 117+132=249 by decide,block11]
  rw [show 132=120+12 by decide,table_add,show 117+120=237 by decide,block10]
  rw [show 120=108+12 by decide,table_add,show 117+108=225 by decide,block9]
  rw [show 108=96+12 by decide,table_add,show 117+96=213 by decide,block8]
  rw [show 96=84+12 by decide,table_add,show 117+84=201 by decide,block7]
  rw [show 84=72+12 by decide,table_add,show 117+72=189 by decide,block6]
  rw [show 72=60+12 by decide,table_add,show 117+60=177 by decide,block5]
  rw [show 60=48+12 by decide,table_add,show 117+48=165 by decide,block4]
  rw [show 48=36+12 by decide,table_add,show 117+36=153 by decide,block3]
  rw [show 36=24+12 by decide,table_add,show 117+24=141 by decide,block2]
  rw [show 24=12+12 by decide,table_add,show 117+12=129 by decide,block1]
  rw [show 12=0+12 by decide,table_add,show 117+0=117 by decide,block0]
  rfl

theorem ticket_ceiling {i j : ℕ} (hd : 0 < den i j) :
    (bits i j:ℝ)*960*10^9 ≤ (ticket i j:ℝ)*(den i j:ℝ) := by
  have hh := Nat.lt_mul_div_succ (bits i j*960*10^9+den i j-1) hd
  rw [Nat.mul_add,Nat.mul_one] at hh
  have hc := Nat.mul_comm (den i j) (ticket i j)
  unfold ticket at hc ⊢
  exact_mod_cast (show bits i j*960*10^9 ≤ ((bits i j*960*10^9+den i j-1)/den i j)*den i j by omega)

theorem coefficient_margin :
    (1/50:ℝ) ≤ (160/39:ℝ)*Real.log (561/281) -
      (981/1000:ℝ)*(8422/1000)*(1+1/10000)^4*(340536136/10^9) := by
  have hl := Real.sum_range_le_log_div (x:=(140/421:ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at hl
  linarith only [hl]

end ChenHalfQuadrature
#print axioms ChenHalfQuadrature.table_exact
#print axioms ChenHalfQuadrature.coefficient_margin
