/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! One-dimensional quadrature of the switched three-prime contribution. -/
namespace ChenNovaHalfGrid
open Finset

def poly (p q : ℕ) := p*(840*q^8+280*p^2*q^6+168*p^4*q^4+120*p^6*q^2+945*p^8)
def num (i : ℕ) := 120000*40000*poly (40002-i) (120000-i)*10^12
def den (i : ℕ) := 840*(120000-i)^9*i*(120000-i+1)*(40000-3)
def row (i : ℕ) := (num i + den i - 1)/den i

def table : ℕ → ℕ
  | 0 => 0
  | i+1 => table i + row (12000+i)

lemma table_add (a b : ℕ) : table (a+b) = table a + ∑ i ∈ range b, row (12000+a+i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    change table (a+b+1) = table a + ∑ i ∈ range (b+1), row (12000+a+i)
    rw [table, ih, sum_range_succ]
    simp only [← Nat.add_assoc]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
lemma block0 : (∑ i ∈ range 400, row (12000+i)) = 9632579813 := by decide +kernel
lemma block1 : (∑ i ∈ range 400, row (12400+i)) = 9256474654 := by decide +kernel
lemma block2 : (∑ i ∈ range 400, row (12800+i)) = 8902405302 := by decide +kernel
lemma block3 : (∑ i ∈ range 400, row (13200+i)) = 8568378345 := by decide +kernel
lemma block4 : (∑ i ∈ range 400, row (13600+i)) = 8252631204 := by decide +kernel
lemma block5 : (∑ i ∈ range 400, row (14000+i)) = 7953599571 := by decide +kernel
lemma block6 : (∑ i ∈ range 400, row (14400+i)) = 7669890229 := by decide +kernel
lemma block7 : (∑ i ∈ range 400, row (14800+i)) = 7400258219 := by decide +kernel
lemma block8 : (∑ i ∈ range 400, row (15200+i)) = 7143587582 := by decide +kernel
lemma block9 : (∑ i ∈ range 400, row (15600+i)) = 6898874960 := by decide +kernel
lemma block10 : (∑ i ∈ range 400, row (16000+i)) = 6665215754 := by decide +kernel
lemma block11 : (∑ i ∈ range 400, row (16400+i)) = 6441792158 := by decide +kernel
lemma block12 : (∑ i ∈ range 400, row (16800+i)) = 6227862964 := by decide +kernel
lemma block13 : (∑ i ∈ range 400, row (17200+i)) = 6022754701 := by decide +kernel
lemma block14 : (∑ i ∈ range 400, row (17600+i)) = 5825854072 := by decide +kernel
lemma block15 : (∑ i ∈ range 400, row (18000+i)) = 5636601285 := by decide +kernel
lemma block16 : (∑ i ∈ range 400, row (18400+i)) = 5454484285 := by decide +kernel
lemma block17 : (∑ i ∈ range 400, row (18800+i)) = 5279033746 := by decide +kernel
lemma block18 : (∑ i ∈ range 400, row (19200+i)) = 5109818638 := by decide +kernel
lemma block19 : (∑ i ∈ range 400, row (19600+i)) = 4946442323 := by decide +kernel
lemma block20 : (∑ i ∈ range 400, row (20000+i)) = 4788539188 := by decide +kernel
lemma block21 : (∑ i ∈ range 400, row (20400+i)) = 4635771552 := by decide +kernel
lemma block22 : (∑ i ∈ range 400, row (20800+i)) = 4487827096 := by decide +kernel
lemma block23 : (∑ i ∈ range 400, row (21200+i)) = 4344416343 := by decide +kernel
lemma block24 : (∑ i ∈ range 400, row (21600+i)) = 4205270671 := by decide +kernel
lemma block25 : (∑ i ∈ range 400, row (22000+i)) = 4070140352 := by decide +kernel
lemma block26 : (∑ i ∈ range 400, row (22400+i)) = 3938792882 := by decide +kernel
lemma block27 : (∑ i ∈ range 400, row (22800+i)) = 3811011517 := by decide +kernel
lemma block28 : (∑ i ∈ range 400, row (23200+i)) = 3686593802 := by decide +kernel
lemma block29 : (∑ i ∈ range 400, row (23600+i)) = 3565350469 := by decide +kernel
lemma block30 : (∑ i ∈ range 400, row (24000+i)) = 3447104280 := by decide +kernel
lemma block31 : (∑ i ∈ range 400, row (24400+i)) = 3331689032 := by decide +kernel
lemma block32 : (∑ i ∈ range 400, row (24800+i)) = 3218948708 := by decide +kernel
lemma block33 : (∑ i ∈ range 400, row (25200+i)) = 3108736564 := by decide +kernel
lemma block34 : (∑ i ∈ range 400, row (25600+i)) = 3000914474 := by decide +kernel
lemma block35 : (∑ i ∈ range 400, row (26000+i)) = 2895352273 := by decide +kernel
lemma block36 : (∑ i ∈ range 400, row (26400+i)) = 2791927049 := by decide +kernel
lemma block37 : (∑ i ∈ range 400, row (26800+i)) = 2690522683 := by decide +kernel
lemma block38 : (∑ i ∈ range 400, row (27200+i)) = 2591029279 := by decide +kernel
lemma block39 : (∑ i ∈ range 400, row (27600+i)) = 2493342739 := by decide +kernel
lemma block40 : (∑ i ∈ range 400, row (28000+i)) = 2397364297 := by decide +kernel
lemma block41 : (∑ i ∈ range 400, row (28400+i)) = 2303000159 := by decide +kernel
lemma block42 : (∑ i ∈ range 400, row (28800+i)) = 2210161088 := by decide +kernel
lemma block43 : (∑ i ∈ range 400, row (29200+i)) = 2118762188 := by decide +kernel
lemma block44 : (∑ i ∈ range 400, row (29600+i)) = 2028722472 := by decide +kernel
lemma block45 : (∑ i ∈ range 400, row (30000+i)) = 1939964643 := by decide +kernel
lemma block46 : (∑ i ∈ range 400, row (30400+i)) = 1852414828 := by decide +kernel
lemma block47 : (∑ i ∈ range 400, row (30800+i)) = 1766002306 := by decide +kernel
lemma block48 : (∑ i ∈ range 400, row (31200+i)) = 1680659360 := by decide +kernel
lemma block49 : (∑ i ∈ range 400, row (31600+i)) = 1596320960 := by decide +kernel
lemma block50 : (∑ i ∈ range 400, row (32000+i)) = 1512924693 := by decide +kernel
lemma block51 : (∑ i ∈ range 400, row (32400+i)) = 1430410467 := by decide +kernel
lemma block52 : (∑ i ∈ range 400, row (32800+i)) = 1348720410 := by decide +kernel
lemma block53 : (∑ i ∈ range 400, row (33200+i)) = 1267798697 := by decide +kernel
lemma block54 : (∑ i ∈ range 400, row (33600+i)) = 1187591432 := by decide +kernel
lemma block55 : (∑ i ∈ range 400, row (34000+i)) = 1108046456 := by decide +kernel
lemma block56 : (∑ i ∈ range 400, row (34400+i)) = 1029113254 := by decide +kernel
lemma block57 : (∑ i ∈ range 400, row (34800+i)) = 950742827 := by decide +kernel
lemma block58 : (∑ i ∈ range 400, row (35200+i)) = 872887574 := by decide +kernel
lemma block59 : (∑ i ∈ range 400, row (35600+i)) = 795501184 := by decide +kernel
lemma block60 : (∑ i ∈ range 400, row (36000+i)) = 718538539 := by decide +kernel
lemma block61 : (∑ i ∈ range 400, row (36400+i)) = 641955642 := by decide +kernel
lemma block62 : (∑ i ∈ range 400, row (36800+i)) = 565709469 := by decide +kernel
lemma block63 : (∑ i ∈ range 400, row (37200+i)) = 489757900 := by decide +kernel
lemma block64 : (∑ i ∈ range 400, row (37600+i)) = 414059670 := by decide +kernel
lemma block65 : (∑ i ∈ range 400, row (38000+i)) = 338574295 := by decide +kernel
lemma block66 : (∑ i ∈ range 400, row (38400+i)) = 263261901 := by decide +kernel
lemma block67 : (∑ i ∈ range 400, row (38800+i)) = 188083268 := by decide +kernel
lemma block68 : (∑ i ∈ range 400, row (39200+i)) = 112999698 := by decide +kernel
lemma block69 : (∑ i ∈ range 400, row (39600+i)) = 37972914 := by decide +kernel
lemma block70 : (∑ i ∈ range 1, row (40000+i)) = 938 := by decide +kernel
lemma total0 : table 400 = 9632579813 := by
  rw [show (400:ℕ)=0+400 by decide,table_add,show table 0=0 by rfl,show (12000:ℕ)+0=12000 by decide,block0] <;> rfl

lemma total1 : table 800 = 18889054467 := by
  rw [show (800:ℕ)=400+400 by decide,table_add,total0,show (12000:ℕ)+400=12400 by decide,block1] <;> rfl

lemma total2 : table 1200 = 27791459769 := by
  rw [show (1200:ℕ)=800+400 by decide,table_add,total1,show (12000:ℕ)+800=12800 by decide,block2] <;> rfl

lemma total3 : table 1600 = 36359838114 := by
  rw [show (1600:ℕ)=1200+400 by decide,table_add,total2,show (12000:ℕ)+1200=13200 by decide,block3] <;> rfl

lemma total4 : table 2000 = 44612469318 := by
  rw [show (2000:ℕ)=1600+400 by decide,table_add,total3,show (12000:ℕ)+1600=13600 by decide,block4] <;> rfl

lemma total5 : table 2400 = 52566068889 := by
  rw [show (2400:ℕ)=2000+400 by decide,table_add,total4,show (12000:ℕ)+2000=14000 by decide,block5] <;> rfl

lemma total6 : table 2800 = 60235959118 := by
  rw [show (2800:ℕ)=2400+400 by decide,table_add,total5,show (12000:ℕ)+2400=14400 by decide,block6] <;> rfl

lemma total7 : table 3200 = 67636217337 := by
  rw [show (3200:ℕ)=2800+400 by decide,table_add,total6,show (12000:ℕ)+2800=14800 by decide,block7] <;> rfl

lemma total8 : table 3600 = 74779804919 := by
  rw [show (3600:ℕ)=3200+400 by decide,table_add,total7,show (12000:ℕ)+3200=15200 by decide,block8] <;> rfl

lemma total9 : table 4000 = 81678679879 := by
  rw [show (4000:ℕ)=3600+400 by decide,table_add,total8,show (12000:ℕ)+3600=15600 by decide,block9] <;> rfl

lemma total10 : table 4400 = 88343895633 := by
  rw [show (4400:ℕ)=4000+400 by decide,table_add,total9,show (12000:ℕ)+4000=16000 by decide,block10] <;> rfl

lemma total11 : table 4800 = 94785687791 := by
  rw [show (4800:ℕ)=4400+400 by decide,table_add,total10,show (12000:ℕ)+4400=16400 by decide,block11] <;> rfl

lemma total12 : table 5200 = 101013550755 := by
  rw [show (5200:ℕ)=4800+400 by decide,table_add,total11,show (12000:ℕ)+4800=16800 by decide,block12] <;> rfl

lemma total13 : table 5600 = 107036305456 := by
  rw [show (5600:ℕ)=5200+400 by decide,table_add,total12,show (12000:ℕ)+5200=17200 by decide,block13] <;> rfl

lemma total14 : table 6000 = 112862159528 := by
  rw [show (6000:ℕ)=5600+400 by decide,table_add,total13,show (12000:ℕ)+5600=17600 by decide,block14] <;> rfl

lemma total15 : table 6400 = 118498760813 := by
  rw [show (6400:ℕ)=6000+400 by decide,table_add,total14,show (12000:ℕ)+6000=18000 by decide,block15] <;> rfl

lemma total16 : table 6800 = 123953245098 := by
  rw [show (6800:ℕ)=6400+400 by decide,table_add,total15,show (12000:ℕ)+6400=18400 by decide,block16] <;> rfl

lemma total17 : table 7200 = 129232278844 := by
  rw [show (7200:ℕ)=6800+400 by decide,table_add,total16,show (12000:ℕ)+6800=18800 by decide,block17] <;> rfl

lemma total18 : table 7600 = 134342097482 := by
  rw [show (7600:ℕ)=7200+400 by decide,table_add,total17,show (12000:ℕ)+7200=19200 by decide,block18] <;> rfl

lemma total19 : table 8000 = 139288539805 := by
  rw [show (8000:ℕ)=7600+400 by decide,table_add,total18,show (12000:ℕ)+7600=19600 by decide,block19] <;> rfl

lemma total20 : table 8400 = 144077078993 := by
  rw [show (8400:ℕ)=8000+400 by decide,table_add,total19,show (12000:ℕ)+8000=20000 by decide,block20] <;> rfl

lemma total21 : table 8800 = 148712850545 := by
  rw [show (8800:ℕ)=8400+400 by decide,table_add,total20,show (12000:ℕ)+8400=20400 by decide,block21] <;> rfl

lemma total22 : table 9200 = 153200677641 := by
  rw [show (9200:ℕ)=8800+400 by decide,table_add,total21,show (12000:ℕ)+8800=20800 by decide,block22] <;> rfl

lemma total23 : table 9600 = 157545093984 := by
  rw [show (9600:ℕ)=9200+400 by decide,table_add,total22,show (12000:ℕ)+9200=21200 by decide,block23] <;> rfl

lemma total24 : table 10000 = 161750364655 := by
  rw [show (10000:ℕ)=9600+400 by decide,table_add,total23,show (12000:ℕ)+9600=21600 by decide,block24] <;> rfl

lemma total25 : table 10400 = 165820505007 := by
  rw [show (10400:ℕ)=10000+400 by decide,table_add,total24,show (12000:ℕ)+10000=22000 by decide,block25] <;> rfl

lemma total26 : table 10800 = 169759297889 := by
  rw [show (10800:ℕ)=10400+400 by decide,table_add,total25,show (12000:ℕ)+10400=22400 by decide,block26] <;> rfl

lemma total27 : table 11200 = 173570309406 := by
  rw [show (11200:ℕ)=10800+400 by decide,table_add,total26,show (12000:ℕ)+10800=22800 by decide,block27] <;> rfl

lemma total28 : table 11600 = 177256903208 := by
  rw [show (11600:ℕ)=11200+400 by decide,table_add,total27,show (12000:ℕ)+11200=23200 by decide,block28] <;> rfl

lemma total29 : table 12000 = 180822253677 := by
  rw [show (12000:ℕ)=11600+400 by decide,table_add,total28,show (12000:ℕ)+11600=23600 by decide,block29] <;> rfl

lemma total30 : table 12400 = 184269357957 := by
  rw [show (12400:ℕ)=12000+400 by decide,table_add,total29,show (12000:ℕ)+12000=24000 by decide,block30] <;> rfl

lemma total31 : table 12800 = 187601046989 := by
  rw [show (12800:ℕ)=12400+400 by decide,table_add,total30,show (12000:ℕ)+12400=24400 by decide,block31] <;> rfl

lemma total32 : table 13200 = 190819995697 := by
  rw [show (13200:ℕ)=12800+400 by decide,table_add,total31,show (12000:ℕ)+12800=24800 by decide,block32] <;> rfl

lemma total33 : table 13600 = 193928732261 := by
  rw [show (13600:ℕ)=13200+400 by decide,table_add,total32,show (12000:ℕ)+13200=25200 by decide,block33] <;> rfl

lemma total34 : table 14000 = 196929646735 := by
  rw [show (14000:ℕ)=13600+400 by decide,table_add,total33,show (12000:ℕ)+13600=25600 by decide,block34] <;> rfl

lemma total35 : table 14400 = 199824999008 := by
  rw [show (14400:ℕ)=14000+400 by decide,table_add,total34,show (12000:ℕ)+14000=26000 by decide,block35] <;> rfl

lemma total36 : table 14800 = 202616926057 := by
  rw [show (14800:ℕ)=14400+400 by decide,table_add,total35,show (12000:ℕ)+14400=26400 by decide,block36] <;> rfl

lemma total37 : table 15200 = 205307448740 := by
  rw [show (15200:ℕ)=14800+400 by decide,table_add,total36,show (12000:ℕ)+14800=26800 by decide,block37] <;> rfl

lemma total38 : table 15600 = 207898478019 := by
  rw [show (15600:ℕ)=15200+400 by decide,table_add,total37,show (12000:ℕ)+15200=27200 by decide,block38] <;> rfl

lemma total39 : table 16000 = 210391820758 := by
  rw [show (16000:ℕ)=15600+400 by decide,table_add,total38,show (12000:ℕ)+15600=27600 by decide,block39] <;> rfl

lemma total40 : table 16400 = 212789185055 := by
  rw [show (16400:ℕ)=16000+400 by decide,table_add,total39,show (12000:ℕ)+16000=28000 by decide,block40] <;> rfl

lemma total41 : table 16800 = 215092185214 := by
  rw [show (16800:ℕ)=16400+400 by decide,table_add,total40,show (12000:ℕ)+16400=28400 by decide,block41] <;> rfl

lemma total42 : table 17200 = 217302346302 := by
  rw [show (17200:ℕ)=16800+400 by decide,table_add,total41,show (12000:ℕ)+16800=28800 by decide,block42] <;> rfl

lemma total43 : table 17600 = 219421108490 := by
  rw [show (17600:ℕ)=17200+400 by decide,table_add,total42,show (12000:ℕ)+17200=29200 by decide,block43] <;> rfl

lemma total44 : table 18000 = 221449830962 := by
  rw [show (18000:ℕ)=17600+400 by decide,table_add,total43,show (12000:ℕ)+17600=29600 by decide,block44] <;> rfl

lemma total45 : table 18400 = 223389795605 := by
  rw [show (18400:ℕ)=18000+400 by decide,table_add,total44,show (12000:ℕ)+18000=30000 by decide,block45] <;> rfl

lemma total46 : table 18800 = 225242210433 := by
  rw [show (18800:ℕ)=18400+400 by decide,table_add,total45,show (12000:ℕ)+18400=30400 by decide,block46] <;> rfl

lemma total47 : table 19200 = 227008212739 := by
  rw [show (19200:ℕ)=18800+400 by decide,table_add,total46,show (12000:ℕ)+18800=30800 by decide,block47] <;> rfl

lemma total48 : table 19600 = 228688872099 := by
  rw [show (19600:ℕ)=19200+400 by decide,table_add,total47,show (12000:ℕ)+19200=31200 by decide,block48] <;> rfl

lemma total49 : table 20000 = 230285193059 := by
  rw [show (20000:ℕ)=19600+400 by decide,table_add,total48,show (12000:ℕ)+19600=31600 by decide,block49] <;> rfl

lemma total50 : table 20400 = 231798117752 := by
  rw [show (20400:ℕ)=20000+400 by decide,table_add,total49,show (12000:ℕ)+20000=32000 by decide,block50] <;> rfl

lemma total51 : table 20800 = 233228528219 := by
  rw [show (20800:ℕ)=20400+400 by decide,table_add,total50,show (12000:ℕ)+20400=32400 by decide,block51] <;> rfl

lemma total52 : table 21200 = 234577248629 := by
  rw [show (21200:ℕ)=20800+400 by decide,table_add,total51,show (12000:ℕ)+20800=32800 by decide,block52] <;> rfl

lemma total53 : table 21600 = 235845047326 := by
  rw [show (21600:ℕ)=21200+400 by decide,table_add,total52,show (12000:ℕ)+21200=33200 by decide,block53] <;> rfl

lemma total54 : table 22000 = 237032638758 := by
  rw [show (22000:ℕ)=21600+400 by decide,table_add,total53,show (12000:ℕ)+21600=33600 by decide,block54] <;> rfl

lemma total55 : table 22400 = 238140685214 := by
  rw [show (22400:ℕ)=22000+400 by decide,table_add,total54,show (12000:ℕ)+22000=34000 by decide,block55] <;> rfl

lemma total56 : table 22800 = 239169798468 := by
  rw [show (22800:ℕ)=22400+400 by decide,table_add,total55,show (12000:ℕ)+22400=34400 by decide,block56] <;> rfl

lemma total57 : table 23200 = 240120541295 := by
  rw [show (23200:ℕ)=22800+400 by decide,table_add,total56,show (12000:ℕ)+22800=34800 by decide,block57] <;> rfl

lemma total58 : table 23600 = 240993428869 := by
  rw [show (23600:ℕ)=23200+400 by decide,table_add,total57,show (12000:ℕ)+23200=35200 by decide,block58] <;> rfl

lemma total59 : table 24000 = 241788930053 := by
  rw [show (24000:ℕ)=23600+400 by decide,table_add,total58,show (12000:ℕ)+23600=35600 by decide,block59] <;> rfl

lemma total60 : table 24400 = 242507468592 := by
  rw [show (24400:ℕ)=24000+400 by decide,table_add,total59,show (12000:ℕ)+24000=36000 by decide,block60] <;> rfl

lemma total61 : table 24800 = 243149424234 := by
  rw [show (24800:ℕ)=24400+400 by decide,table_add,total60,show (12000:ℕ)+24400=36400 by decide,block61] <;> rfl

lemma total62 : table 25200 = 243715133703 := by
  rw [show (25200:ℕ)=24800+400 by decide,table_add,total61,show (12000:ℕ)+24800=36800 by decide,block62] <;> rfl

lemma total63 : table 25600 = 244204891603 := by
  rw [show (25600:ℕ)=25200+400 by decide,table_add,total62,show (12000:ℕ)+25200=37200 by decide,block63] <;> rfl

lemma total64 : table 26000 = 244618951273 := by
  rw [show (26000:ℕ)=25600+400 by decide,table_add,total63,show (12000:ℕ)+25600=37600 by decide,block64] <;> rfl

lemma total65 : table 26400 = 244957525568 := by
  rw [show (26400:ℕ)=26000+400 by decide,table_add,total64,show (12000:ℕ)+26000=38000 by decide,block65] <;> rfl

lemma total66 : table 26800 = 245220787469 := by
  rw [show (26800:ℕ)=26400+400 by decide,table_add,total65,show (12000:ℕ)+26400=38400 by decide,block66] <;> rfl

lemma total67 : table 27200 = 245408870737 := by
  rw [show (27200:ℕ)=26800+400 by decide,table_add,total66,show (12000:ℕ)+26800=38800 by decide,block67] <;> rfl

lemma total68 : table 27600 = 245521870435 := by
  rw [show (27600:ℕ)=27200+400 by decide,table_add,total67,show (12000:ℕ)+27200=39200 by decide,block68] <;> rfl

lemma total69 : table 28000 = 245559843349 := by
  rw [show (28000:ℕ)=27600+400 by decide,table_add,total68,show (12000:ℕ)+27600=39600 by decide,block69] <;> rfl

lemma total70 : table 28001 = 245559844287 := by
  rw [show (28001:ℕ)=28000+1 by decide,table_add,total69,show (12000:ℕ)+28000=40000 by decide,block70] <;> rfl

theorem table_exact : table 28001 = 245559844287 := total70
#print axioms table_exact
end ChenNovaHalfGrid
