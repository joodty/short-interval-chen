/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib
namespace Chen970Quadrature
open Finset Real
def bits (i j : ℕ) := (if 284 ≤ i then 1 else 0)+(if 284 ≤ j then 1 else 0)
def den (i j : ℕ) := 2*i*j*(960-i-j-2)
def ticket (i j : ℕ) := (bits i j*960*10^9+den i j-1)/den i j
def rowAux (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => rowAux i j + ticket i (i+j)
def row (i : ℕ) := rowAux i ((960-i)/2+1-i)
def table : ℕ → ℕ
  | 0 => 0
  | i+1 => table i+row (108+i)

lemma table_add (a b : ℕ) : table (a+b)=table a+∑ i∈range b,row (108+a+i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    change table (a+b+1)=table a+∑ i∈range (b+1),row (108+a+i)
    rw [table,ih,sum_range_succ]
    simp only [←Nat.add_assoc]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem block0 : (∑ i∈range 12,row (108+i))=41413587 := by decide +kernel
theorem block1 : (∑ i∈range 12,row (120+i))=36798571 := by decide +kernel
theorem block2 : (∑ i∈range 12,row (132+i))=32949111 := by decide +kernel
theorem block3 : (∑ i∈range 12,row (144+i))=29677715 := by decide +kernel
theorem block4 : (∑ i∈range 12,row (156+i))=26852472 := by decide +kernel
theorem block5 : (∑ i∈range 12,row (168+i))=24377837 := by decide +kernel
theorem block6 : (∑ i∈range 12,row (180+i))=22182848 := by decide +kernel
theorem block7 : (∑ i∈range 12,row (192+i))=20213593 := by decide +kernel
theorem block8 : (∑ i∈range 12,row (204+i))=18428194 := by decide +kernel
theorem block9 : (∑ i∈range 12,row (216+i))=16793636 := by decide +kernel
theorem block10 : (∑ i∈range 12,row (228+i))=15283427 := by decide +kernel
theorem block11 : (∑ i∈range 12,row (240+i))=13875945 := by decide +kernel
theorem block12 : (∑ i∈range 12,row (252+i))=12553280 := by decide +kernel
theorem block13 : (∑ i∈range 12,row (264+i))=11300330 := by decide +kernel
theorem block14 : (∑ i∈range 12,row (276+i))=13159743 := by decide +kernel
theorem block15 : (∑ i∈range 12,row (288+i))=14473149 := by decide +kernel
theorem block16 : (∑ i∈range 12,row (300+i))=7985882 := by decide +kernel
theorem block17 : (∑ i∈range 9,row (312+i))=1799080 := by decide +kernel
theorem table_exact : table 213=360118400 := by
  rw [show 213=204+9 by decide,table_add,show 108+204=312 by decide,block17]
  rw [show 204=192+12 by decide,table_add,show 108+192=300 by decide,block16]
  rw [show 192=180+12 by decide,table_add,show 108+180=288 by decide,block15]
  rw [show 180=168+12 by decide,table_add,show 108+168=276 by decide,block14]
  rw [show 168=156+12 by decide,table_add,show 108+156=264 by decide,block13]
  rw [show 156=144+12 by decide,table_add,show 108+144=252 by decide,block12]
  rw [show 144=132+12 by decide,table_add,show 108+132=240 by decide,block11]
  rw [show 132=120+12 by decide,table_add,show 108+120=228 by decide,block10]
  rw [show 120=108+12 by decide,table_add,show 108+108=216 by decide,block9]
  rw [show 108=96+12 by decide,table_add,show 108+96=204 by decide,block8]
  rw [show 96=84+12 by decide,table_add,show 108+84=192 by decide,block7]
  rw [show 84=72+12 by decide,table_add,show 108+72=180 by decide,block6]
  rw [show 72=60+12 by decide,table_add,show 108+60=168 by decide,block5]
  rw [show 60=48+12 by decide,table_add,show 108+48=156 by decide,block4]
  rw [show 48=36+12 by decide,table_add,show 108+36=144 by decide,block3]
  rw [show 36=24+12 by decide,table_add,show 108+24=132 by decide,block2]
  rw [show 24=12+12 by decide,table_add,show 108+12=120 by decide,block1]
  rw [show 12=0+12 by decide,table_add,show 108+0=108 by decide,block0]
  rfl

theorem ticket_ceiling {i j : ℕ} (hd : 0 < den i j) :
    (bits i j:ℝ)*960*10^9 ≤ (ticket i j:ℝ)*(den i j:ℝ) := by
  have hh := Nat.lt_mul_div_succ (bits i j*960*10^9+den i j-1) hd
  rw [Nat.mul_add,Nat.mul_one] at hh
  have hc := Nat.mul_comm (den i j) (ticket i j)
  unfold ticket at hc ⊢
  exact_mod_cast (show bits i j*960*10^9 ≤ ((bits i j*960*10^9+den i j-1)/den i j)*den i j by omega)


end Chen970Quadrature
#print axioms Chen970Quadrature.table_exact
