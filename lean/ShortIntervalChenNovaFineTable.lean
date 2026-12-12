/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
A certificate for the one-dimensional quadrature at 19/200 and 181/600.
Only row totals are evaluated in the kernel. Each row is rounded upwards.
-/
namespace ChenNovaFineGrid
open Finset

def marks (i : ℕ) : ℕ := if 36200 ≤ i then 2 else 1
def base (i : ℕ) : ℕ := max 36199 (i-1)
def poly (p q : ℕ) : ℕ :=
  p*(315*q^10+105*p^2*q^8+63*p^4*q^6+45*p^6*q^4+35*p^8*q^2+378*p^10)
def num (i : ℕ) : ℕ := 120000*40000*marks i*poly (120000-i-2*base i) (120000-i)*10^12
def den (i : ℕ) : ℕ := 315*(120000-i)^11*i*(120000-i+1)*(40000-3)
def row (i : ℕ) : ℕ := (num i + den i - 1)/den i

def table : ℕ → ℕ
  | 0 => 0
  | i+1 => table i + row (11400+i)

lemma table_add (a b : ℕ) : table (a+b) = table a + ∑ i ∈ range b, row (11400+a+i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    change table (a+b+1) = table a + ∑ i ∈ range (b+1), row (11400+a+i)
    rw [table, ih, sum_range_succ]
    simp only [← Nat.add_assoc]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

lemma block0 : (∑ i ∈ range 400, row (11400+i)) = 13180839347 := by decide +kernel
lemma block1 : (∑ i ∈ range 400, row (11800+i)) = 12685646543 := by decide +kernel
lemma block2 : (∑ i ∈ range 400, row (12200+i)) = 12221453197 := by decide +kernel
lemma block3 : (∑ i ∈ range 400, row (12600+i)) = 11785335452 := by decide +kernel
lemma block4 : (∑ i ∈ range 400, row (13000+i)) = 11374723670 := by decide +kernel
lemma block5 : (∑ i ∈ range 400, row (13400+i)) = 10987350320 := by decide +kernel
lemma block6 : (∑ i ∈ range 400, row (13800+i)) = 10621206793 := by decide +kernel
lemma block7 : (∑ i ∈ range 400, row (14200+i)) = 10274507404 := by decide +kernel
lemma block8 : (∑ i ∈ range 400, row (14600+i)) = 9945659214 := by decide +kernel
lemma block9 : (∑ i ∈ range 400, row (15000+i)) = 9633236720 := by decide +kernel
lemma block10 : (∑ i ∈ range 400, row (15400+i)) = 9335960372 := by decide +kernel
lemma block11 : (∑ i ∈ range 400, row (15800+i)) = 9052678186 := by decide +kernel
lemma block12 : (∑ i ∈ range 400, row (16200+i)) = 8782350322 := by decide +kernel
lemma block13 : (∑ i ∈ range 400, row (16600+i)) = 8524035664 := by decide +kernel
lemma block14 : (∑ i ∈ range 400, row (17000+i)) = 8276880335 := by decide +kernel
lemma block15 : (∑ i ∈ range 400, row (17400+i)) = 8040107719 := by decide +kernel
lemma block16 : (∑ i ∈ range 400, row (17800+i)) = 7813009953 := by decide +kernel
lemma block17 : (∑ i ∈ range 400, row (18200+i)) = 7594940405 := by decide +kernel
lemma block18 : (∑ i ∈ range 400, row (18600+i)) = 7385307094 := by decide +kernel
lemma block19 : (∑ i ∈ range 400, row (19000+i)) = 7183567098 := by decide +kernel
lemma block20 : (∑ i ∈ range 400, row (19400+i)) = 6989221433 := by decide +kernel
lemma block21 : (∑ i ∈ range 400, row (19800+i)) = 6801810715 := by decide +kernel
lemma block22 : (∑ i ∈ range 400, row (20200+i)) = 6620911232 := by decide +kernel
lemma block23 : (∑ i ∈ range 400, row (20600+i)) = 6446131504 := by decide +kernel
lemma block24 : (∑ i ∈ range 400, row (21000+i)) = 6277109282 := by decide +kernel
lemma block25 : (∑ i ∈ range 400, row (21400+i)) = 6113508771 := by decide +kernel
lemma block26 : (∑ i ∈ range 400, row (21800+i)) = 5955018232 := by decide +kernel
lemma block27 : (∑ i ∈ range 400, row (22200+i)) = 5801347820 := by decide +kernel
lemma block28 : (∑ i ∈ range 400, row (22600+i)) = 5652227680 := by decide +kernel
lemma block29 : (∑ i ∈ range 400, row (23000+i)) = 5507406171 := by decide +kernel
lemma block30 : (∑ i ∈ range 400, row (23400+i)) = 5366648381 := by decide +kernel
lemma block31 : (∑ i ∈ range 400, row (23800+i)) = 5229734607 := by decide +kernel
lemma block32 : (∑ i ∈ range 400, row (24200+i)) = 5096459219 := by decide +kernel
lemma block33 : (∑ i ∈ range 400, row (24600+i)) = 4966629439 := by decide +kernel
lemma block34 : (∑ i ∈ range 400, row (25000+i)) = 4840064319 := by decide +kernel
lemma block35 : (∑ i ∈ range 400, row (25400+i)) = 4716593815 := by decide +kernel
lemma block36 : (∑ i ∈ range 400, row (25800+i)) = 4596057970 := by decide +kernel
lemma block37 : (∑ i ∈ range 400, row (26200+i)) = 4478306077 := by decide +kernel
lemma block38 : (∑ i ∈ range 400, row (26600+i)) = 4363195996 := by decide +kernel
lemma block39 : (∑ i ∈ range 400, row (27000+i)) = 4250593537 := by decide +kernel
lemma block40 : (∑ i ∈ range 400, row (27400+i)) = 4140371847 := by decide +kernel
lemma block41 : (∑ i ∈ range 400, row (27800+i)) = 4032410870 := by decide +kernel
lemma block42 : (∑ i ∈ range 400, row (28200+i)) = 3926596874 := by decide +kernel
lemma block43 : (∑ i ∈ range 400, row (28600+i)) = 3822821975 := by decide +kernel
lemma block44 : (∑ i ∈ range 400, row (29000+i)) = 3720983743 := by decide +kernel
lemma block45 : (∑ i ∈ range 400, row (29400+i)) = 3620984796 := by decide +kernel
lemma block46 : (∑ i ∈ range 400, row (29800+i)) = 3522732497 := by decide +kernel
lemma block47 : (∑ i ∈ range 400, row (30200+i)) = 3426138536 := by decide +kernel
lemma block48 : (∑ i ∈ range 400, row (30600+i)) = 3331118755 := by decide +kernel
lemma block49 : (∑ i ∈ range 400, row (31000+i)) = 3237592734 := by decide +kernel
lemma block50 : (∑ i ∈ range 400, row (31400+i)) = 3145483644 := by decide +kernel
lemma block51 : (∑ i ∈ range 400, row (31800+i)) = 3054717966 := by decide +kernel
lemma block52 : (∑ i ∈ range 400, row (32200+i)) = 2965225256 := by decide +kernel
lemma block53 : (∑ i ∈ range 400, row (32600+i)) = 2876937950 := by decide +kernel
lemma block54 : (∑ i ∈ range 400, row (33000+i)) = 2789791191 := by decide +kernel
lemma block55 : (∑ i ∈ range 400, row (33400+i)) = 2703722628 := by decide +kernel
lemma block56 : (∑ i ∈ range 400, row (33800+i)) = 2618672235 := by decide +kernel
lemma block57 : (∑ i ∈ range 400, row (34200+i)) = 2534582199 := by decide +kernel
lemma block58 : (∑ i ∈ range 400, row (34600+i)) = 2451396734 := by decide +kernel
lemma block59 : (∑ i ∈ range 400, row (35000+i)) = 2369061998 := by decide +kernel
lemma block60 : (∑ i ∈ range 400, row (35400+i)) = 2287525851 := by decide +kernel
lemma block61 : (∑ i ∈ range 400, row (35800+i)) = 2206737879 := by decide +kernel
lemma block62 : (∑ i ∈ range 400, row (36200+i)) = 4100161867 := by decide +kernel
lemma block63 : (∑ i ∈ range 400, row (36600+i)) = 3635717697 := by decide +kernel
lemma block64 : (∑ i ∈ range 400, row (37000+i)) = 3174457092 := by decide +kernel
lemma block65 : (∑ i ∈ range 400, row (37400+i)) = 2715978138 := by decide +kernel
lemma block66 : (∑ i ∈ range 400, row (37800+i)) = 2259882508 := by decide +kernel
lemma block67 : (∑ i ∈ range 400, row (38200+i)) = 1805774341 := by decide +kernel
lemma block68 : (∑ i ∈ range 400, row (38600+i)) = 1353258853 := by decide +kernel
lemma block69 : (∑ i ∈ range 400, row (39000+i)) = 901941277 := by decide +kernel
lemma block70 : (∑ i ∈ range 400, row (39400+i)) = 451425515 := by decide +kernel
lemma block71 : (∑ i ∈ range 201, row (39800+i)) = 56912857 := by decide +kernel

lemma total0 : table 0 = 0 := rfl

lemma total1 : table 400 = 13180839347 := by
  rw [show (400:ℕ)=0+400 by decide, table_add, total0,
    show (11400:ℕ)+0=11400 by decide, block0]

lemma total2 : table 800 = 25866485890 := by
  rw [show (800:ℕ)=400+400 by decide, table_add, total1,
    show (11400:ℕ)+400=11800 by decide, block1]

lemma total3 : table 1200 = 38087939087 := by
  rw [show (1200:ℕ)=800+400 by decide, table_add, total2,
    show (11400:ℕ)+800=12200 by decide, block2]

lemma total4 : table 1600 = 49873274539 := by
  rw [show (1600:ℕ)=1200+400 by decide, table_add, total3,
    show (11400:ℕ)+1200=12600 by decide, block3]

lemma total5 : table 2000 = 61247998209 := by
  rw [show (2000:ℕ)=1600+400 by decide, table_add, total4,
    show (11400:ℕ)+1600=13000 by decide, block4]

lemma total6 : table 2400 = 72235348529 := by
  rw [show (2400:ℕ)=2000+400 by decide, table_add, total5,
    show (11400:ℕ)+2000=13400 by decide, block5]

lemma total7 : table 2800 = 82856555322 := by
  rw [show (2800:ℕ)=2400+400 by decide, table_add, total6,
    show (11400:ℕ)+2400=13800 by decide, block6]

lemma total8 : table 3200 = 93131062726 := by
  rw [show (3200:ℕ)=2800+400 by decide, table_add, total7,
    show (11400:ℕ)+2800=14200 by decide, block7]

lemma total9 : table 3600 = 103076721940 := by
  rw [show (3600:ℕ)=3200+400 by decide, table_add, total8,
    show (11400:ℕ)+3200=14600 by decide, block8]

lemma total10 : table 4000 = 112709958660 := by
  rw [show (4000:ℕ)=3600+400 by decide, table_add, total9,
    show (11400:ℕ)+3600=15000 by decide, block9]

lemma total11 : table 4400 = 122045919032 := by
  rw [show (4400:ℕ)=4000+400 by decide, table_add, total10,
    show (11400:ℕ)+4000=15400 by decide, block10]

lemma total12 : table 4800 = 131098597218 := by
  rw [show (4800:ℕ)=4400+400 by decide, table_add, total11,
    show (11400:ℕ)+4400=15800 by decide, block11]

lemma total13 : table 5200 = 139880947540 := by
  rw [show (5200:ℕ)=4800+400 by decide, table_add, total12,
    show (11400:ℕ)+4800=16200 by decide, block12]

lemma total14 : table 5600 = 148404983204 := by
  rw [show (5600:ℕ)=5200+400 by decide, table_add, total13,
    show (11400:ℕ)+5200=16600 by decide, block13]

lemma total15 : table 6000 = 156681863539 := by
  rw [show (6000:ℕ)=5600+400 by decide, table_add, total14,
    show (11400:ℕ)+5600=17000 by decide, block14]

lemma total16 : table 6400 = 164721971258 := by
  rw [show (6400:ℕ)=6000+400 by decide, table_add, total15,
    show (11400:ℕ)+6000=17400 by decide, block15]

lemma total17 : table 6800 = 172534981211 := by
  rw [show (6800:ℕ)=6400+400 by decide, table_add, total16,
    show (11400:ℕ)+6400=17800 by decide, block16]

lemma total18 : table 7200 = 180129921616 := by
  rw [show (7200:ℕ)=6800+400 by decide, table_add, total17,
    show (11400:ℕ)+6800=18200 by decide, block17]

lemma total19 : table 7600 = 187515228710 := by
  rw [show (7600:ℕ)=7200+400 by decide, table_add, total18,
    show (11400:ℕ)+7200=18600 by decide, block18]

lemma total20 : table 8000 = 194698795808 := by
  rw [show (8000:ℕ)=7600+400 by decide, table_add, total19,
    show (11400:ℕ)+7600=19000 by decide, block19]

lemma total21 : table 8400 = 201688017241 := by
  rw [show (8400:ℕ)=8000+400 by decide, table_add, total20,
    show (11400:ℕ)+8000=19400 by decide, block20]

lemma total22 : table 8800 = 208489827956 := by
  rw [show (8800:ℕ)=8400+400 by decide, table_add, total21,
    show (11400:ℕ)+8400=19800 by decide, block21]

lemma total23 : table 9200 = 215110739188 := by
  rw [show (9200:ℕ)=8800+400 by decide, table_add, total22,
    show (11400:ℕ)+8800=20200 by decide, block22]

lemma total24 : table 9600 = 221556870692 := by
  rw [show (9600:ℕ)=9200+400 by decide, table_add, total23,
    show (11400:ℕ)+9200=20600 by decide, block23]

lemma total25 : table 10000 = 227833979974 := by
  rw [show (10000:ℕ)=9600+400 by decide, table_add, total24,
    show (11400:ℕ)+9600=21000 by decide, block24]

lemma total26 : table 10400 = 233947488745 := by
  rw [show (10400:ℕ)=10000+400 by decide, table_add, total25,
    show (11400:ℕ)+10000=21400 by decide, block25]

lemma total27 : table 10800 = 239902506977 := by
  rw [show (10800:ℕ)=10400+400 by decide, table_add, total26,
    show (11400:ℕ)+10400=21800 by decide, block26]

lemma total28 : table 11200 = 245703854797 := by
  rw [show (11200:ℕ)=10800+400 by decide, table_add, total27,
    show (11400:ℕ)+10800=22200 by decide, block27]

lemma total29 : table 11600 = 251356082477 := by
  rw [show (11600:ℕ)=11200+400 by decide, table_add, total28,
    show (11400:ℕ)+11200=22600 by decide, block28]

lemma total30 : table 12000 = 256863488648 := by
  rw [show (12000:ℕ)=11600+400 by decide, table_add, total29,
    show (11400:ℕ)+11600=23000 by decide, block29]

lemma total31 : table 12400 = 262230137029 := by
  rw [show (12400:ℕ)=12000+400 by decide, table_add, total30,
    show (11400:ℕ)+12000=23400 by decide, block30]

lemma total32 : table 12800 = 267459871636 := by
  rw [show (12800:ℕ)=12400+400 by decide, table_add, total31,
    show (11400:ℕ)+12400=23800 by decide, block31]

lemma total33 : table 13200 = 272556330855 := by
  rw [show (13200:ℕ)=12800+400 by decide, table_add, total32,
    show (11400:ℕ)+12800=24200 by decide, block32]

lemma total34 : table 13600 = 277522960294 := by
  rw [show (13600:ℕ)=13200+400 by decide, table_add, total33,
    show (11400:ℕ)+13200=24600 by decide, block33]

lemma total35 : table 14000 = 282363024613 := by
  rw [show (14000:ℕ)=13600+400 by decide, table_add, total34,
    show (11400:ℕ)+13600=25000 by decide, block34]

lemma total36 : table 14400 = 287079618428 := by
  rw [show (14400:ℕ)=14000+400 by decide, table_add, total35,
    show (11400:ℕ)+14000=25400 by decide, block35]

lemma total37 : table 14800 = 291675676398 := by
  rw [show (14800:ℕ)=14400+400 by decide, table_add, total36,
    show (11400:ℕ)+14400=25800 by decide, block36]

lemma total38 : table 15200 = 296153982475 := by
  rw [show (15200:ℕ)=14800+400 by decide, table_add, total37,
    show (11400:ℕ)+14800=26200 by decide, block37]

lemma total39 : table 15600 = 300517178471 := by
  rw [show (15600:ℕ)=15200+400 by decide, table_add, total38,
    show (11400:ℕ)+15200=26600 by decide, block38]

lemma total40 : table 16000 = 304767772008 := by
  rw [show (16000:ℕ)=15600+400 by decide, table_add, total39,
    show (11400:ℕ)+15600=27000 by decide, block39]

lemma total41 : table 16400 = 308908143855 := by
  rw [show (16400:ℕ)=16000+400 by decide, table_add, total40,
    show (11400:ℕ)+16000=27400 by decide, block40]

lemma total42 : table 16800 = 312940554725 := by
  rw [show (16800:ℕ)=16400+400 by decide, table_add, total41,
    show (11400:ℕ)+16400=27800 by decide, block41]

lemma total43 : table 17200 = 316867151599 := by
  rw [show (17200:ℕ)=16800+400 by decide, table_add, total42,
    show (11400:ℕ)+16800=28200 by decide, block42]

lemma total44 : table 17600 = 320689973574 := by
  rw [show (17600:ℕ)=17200+400 by decide, table_add, total43,
    show (11400:ℕ)+17200=28600 by decide, block43]

lemma total45 : table 18000 = 324410957317 := by
  rw [show (18000:ℕ)=17600+400 by decide, table_add, total44,
    show (11400:ℕ)+17600=29000 by decide, block44]

lemma total46 : table 18400 = 328031942113 := by
  rw [show (18400:ℕ)=18000+400 by decide, table_add, total45,
    show (11400:ℕ)+18000=29400 by decide, block45]

lemma total47 : table 18800 = 331554674610 := by
  rw [show (18800:ℕ)=18400+400 by decide, table_add, total46,
    show (11400:ℕ)+18400=29800 by decide, block46]

lemma total48 : table 19200 = 334980813146 := by
  rw [show (19200:ℕ)=18800+400 by decide, table_add, total47,
    show (11400:ℕ)+18800=30200 by decide, block47]

lemma total49 : table 19600 = 338311931901 := by
  rw [show (19600:ℕ)=19200+400 by decide, table_add, total48,
    show (11400:ℕ)+19200=30600 by decide, block48]

lemma total50 : table 20000 = 341549524635 := by
  rw [show (20000:ℕ)=19600+400 by decide, table_add, total49,
    show (11400:ℕ)+19600=31000 by decide, block49]

lemma total51 : table 20400 = 344695008279 := by
  rw [show (20400:ℕ)=20000+400 by decide, table_add, total50,
    show (11400:ℕ)+20000=31400 by decide, block50]

lemma total52 : table 20800 = 347749726245 := by
  rw [show (20800:ℕ)=20400+400 by decide, table_add, total51,
    show (11400:ℕ)+20400=31800 by decide, block51]

lemma total53 : table 21200 = 350714951501 := by
  rw [show (21200:ℕ)=20800+400 by decide, table_add, total52,
    show (11400:ℕ)+20800=32200 by decide, block52]

lemma total54 : table 21600 = 353591889451 := by
  rw [show (21600:ℕ)=21200+400 by decide, table_add, total53,
    show (11400:ℕ)+21200=32600 by decide, block53]

lemma total55 : table 22000 = 356381680642 := by
  rw [show (22000:ℕ)=21600+400 by decide, table_add, total54,
    show (11400:ℕ)+21600=33000 by decide, block54]

lemma total56 : table 22400 = 359085403270 := by
  rw [show (22400:ℕ)=22000+400 by decide, table_add, total55,
    show (11400:ℕ)+22000=33400 by decide, block55]

lemma total57 : table 22800 = 361704075505 := by
  rw [show (22800:ℕ)=22400+400 by decide, table_add, total56,
    show (11400:ℕ)+22400=33800 by decide, block56]

lemma total58 : table 23200 = 364238657704 := by
  rw [show (23200:ℕ)=22800+400 by decide, table_add, total57,
    show (11400:ℕ)+22800=34200 by decide, block57]

lemma total59 : table 23600 = 366690054438 := by
  rw [show (23600:ℕ)=23200+400 by decide, table_add, total58,
    show (11400:ℕ)+23200=34600 by decide, block58]

lemma total60 : table 24000 = 369059116436 := by
  rw [show (24000:ℕ)=23600+400 by decide, table_add, total59,
    show (11400:ℕ)+23600=35000 by decide, block59]

lemma total61 : table 24400 = 371346642287 := by
  rw [show (24400:ℕ)=24000+400 by decide, table_add, total60,
    show (11400:ℕ)+24000=35400 by decide, block60]

lemma total62 : table 24800 = 373553380166 := by
  rw [show (24800:ℕ)=24400+400 by decide, table_add, total61,
    show (11400:ℕ)+24400=35800 by decide, block61]

lemma total63 : table 25200 = 377653542033 := by
  rw [show (25200:ℕ)=24800+400 by decide, table_add, total62,
    show (11400:ℕ)+24800=36200 by decide, block62]

lemma total64 : table 25600 = 381289259730 := by
  rw [show (25600:ℕ)=25200+400 by decide, table_add, total63,
    show (11400:ℕ)+25200=36600 by decide, block63]

lemma total65 : table 26000 = 384463716822 := by
  rw [show (26000:ℕ)=25600+400 by decide, table_add, total64,
    show (11400:ℕ)+25600=37000 by decide, block64]

lemma total66 : table 26400 = 387179694960 := by
  rw [show (26400:ℕ)=26000+400 by decide, table_add, total65,
    show (11400:ℕ)+26000=37400 by decide, block65]

lemma total67 : table 26800 = 389439577468 := by
  rw [show (26800:ℕ)=26400+400 by decide, table_add, total66,
    show (11400:ℕ)+26400=37800 by decide, block66]

lemma total68 : table 27200 = 391245351809 := by
  rw [show (27200:ℕ)=26800+400 by decide, table_add, total67,
    show (11400:ℕ)+26800=38200 by decide, block67]

lemma total69 : table 27600 = 392598610662 := by
  rw [show (27600:ℕ)=27200+400 by decide, table_add, total68,
    show (11400:ℕ)+27200=38600 by decide, block68]

lemma total70 : table 28000 = 393500551939 := by
  rw [show (28000:ℕ)=27600+400 by decide, table_add, total69,
    show (11400:ℕ)+27600=39000 by decide, block69]

lemma total71 : table 28400 = 393951977454 := by
  rw [show (28400:ℕ)=28000+400 by decide, table_add, total70,
    show (11400:ℕ)+28000=39400 by decide, block70]

lemma total72 : table 28601 = 394008890311 := by
  rw [show (28601:ℕ)=28400+201 by decide, table_add, total71,
    show (11400:ℕ)+28400=39800 by decide, block71]

theorem table_exact : table 28601 = 394008890311 := total72
#print axioms table_exact
end ChenNovaFineGrid
