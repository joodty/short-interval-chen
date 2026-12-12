/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! One-dimensional quadrature of the switched three-prime contribution. -/
namespace ChenNovaWideGrid
open Finset

def poly (p q : ℕ) := p*(840*q^8+280*p^2*q^6+168*p^4*q^4+120*p^6*q^2+945*p^8)
def num (i : ℕ) := 120000*40000*poly (if i≤36960 then 36962-i else 0) (120000-i)*10^12
def den (i : ℕ) := 840*(120000-i)^9*i*(120000-i+1)*(40000-3)
def row (i : ℕ) := (num i + den i - 1)/den i

lemma row_zero (i : ℕ) (hi : 36960 < i) : row i = 0 := by
  have hn : num i = 0 := by simp [num,poly,not_le.mpr hi]
  unfold row
  rw [hn,zero_add]
  by_cases h : den i = 0
  · rw [h,Nat.div_zero]
  · exact Nat.div_eq_of_lt (by omega)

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
lemma block0 : (∑ i ∈ range 400, row (12000+i)) = 8537884560 := by decide +kernel
lemma block1 : (∑ i ∈ range 400, row (12400+i)) = 8190186506 := by decide +kernel
lemma block2 : (∑ i ∈ range 400, row (12800+i)) = 7862700555 := by decide +kernel
lemma block3 : (∑ i ∈ range 400, row (13200+i)) = 7553595427 := by decide +kernel
lemma block4 : (∑ i ∈ range 400, row (13600+i)) = 7261251733 := by decide +kernel
lemma block5 : (∑ i ∈ range 400, row (14000+i)) = 6984232296 := by decide +kernel
lemma block6 : (∑ i ∈ range 400, row (14400+i)) = 6721256961 := by decide +kernel
lemma block7 : (∑ i ∈ range 400, row (14800+i)) = 6471181795 := by decide +kernel
lemma block8 : (∑ i ∈ range 400, row (15200+i)) = 6232981292 := by decide +kernel
lemma block9 : (∑ i ∈ range 400, row (15600+i)) = 6005733404 := by decide +kernel
lemma block10 : (∑ i ∈ range 400, row (16000+i)) = 5788606720 := by decide +kernel
lemma block11 : (∑ i ∈ range 400, row (16400+i)) = 5580849566 := by decide +kernel
lemma block12 : (∑ i ∈ range 400, row (16800+i)) = 5381780613 := by decide +kernel
lemma block13 : (∑ i ∈ range 400, row (17200+i)) = 5190780709 := by decide +kernel
lemma block14 : (∑ i ∈ range 400, row (17600+i)) = 5007285967 := by decide +kernel
lemma block15 : (∑ i ∈ range 400, row (18000+i)) = 4830781615 := by decide +kernel
lemma block16 : (∑ i ∈ range 400, row (18400+i)) = 4660796738 := by decide +kernel
lemma block17 : (∑ i ∈ range 400, row (18800+i)) = 4496899615 := by decide +kernel
lemma block18 : (∑ i ∈ range 400, row (19200+i)) = 4338693722 := by decide +kernel
lemma block19 : (∑ i ∈ range 400, row (19600+i)) = 4185814065 := by decide +kernel
lemma block20 : (∑ i ∈ range 400, row (20000+i)) = 4037924142 := by decide +kernel
lemma block21 : (∑ i ∈ range 400, row (20400+i)) = 3894713141 := by decide +kernel
lemma block22 : (∑ i ∈ range 400, row (20800+i)) = 3755893411 := by decide +kernel
lemma block23 : (∑ i ∈ range 400, row (21200+i)) = 3621198378 := by decide +kernel
lemma block24 : (∑ i ∈ range 400, row (21600+i)) = 3490380529 := by decide +kernel
lemma block25 : (∑ i ∈ range 400, row (22000+i)) = 3363209726 := by decide +kernel
lemma block26 : (∑ i ∈ range 400, row (22400+i)) = 3239471620 := by decide +kernel
lemma block27 : (∑ i ∈ range 400, row (22800+i)) = 3118966269 := by decide +kernel
lemma block28 : (∑ i ∈ range 400, row (23200+i)) = 3001506927 := by decide +kernel
lemma block29 : (∑ i ∈ range 400, row (23600+i)) = 2886918853 := by decide +kernel
lemma block30 : (∑ i ∈ range 400, row (24000+i)) = 2775038372 := by decide +kernel
lemma block31 : (∑ i ∈ range 400, row (24400+i)) = 2665711933 := by decide +kernel
lemma block32 : (∑ i ∈ range 400, row (24800+i)) = 2558795228 := by decide +kernel
lemma block33 : (∑ i ∈ range 400, row (25200+i)) = 2454152557 := by decide +kernel
lemma block34 : (∑ i ∈ range 400, row (25600+i)) = 2351656072 := by decide +kernel
lemma block35 : (∑ i ∈ range 400, row (26000+i)) = 2251185143 := by decide +kernel
lemma block36 : (∑ i ∈ range 400, row (26400+i)) = 2152625881 := by decide +kernel
lemma block37 : (∑ i ∈ range 400, row (26800+i)) = 2055870510 := by decide +kernel
lemma block38 : (∑ i ∈ range 400, row (27200+i)) = 1960817006 := by decide +kernel
lemma block39 : (∑ i ∈ range 400, row (27600+i)) = 1867368592 := by decide +kernel
lemma block40 : (∑ i ∈ range 400, row (28000+i)) = 1775433366 := by decide +kernel
lemma block41 : (∑ i ∈ range 400, row (28400+i)) = 1684923994 := by decide +kernel
lemma block42 : (∑ i ∈ range 400, row (28800+i)) = 1595757267 := by decide +kernel
lemma block43 : (∑ i ∈ range 400, row (29200+i)) = 1507853923 := by decide +kernel
lemma block44 : (∑ i ∈ range 400, row (29600+i)) = 1421138235 := by decide +kernel
lemma block45 : (∑ i ∈ range 400, row (30000+i)) = 1335537859 := by decide +kernel
lemma block46 : (∑ i ∈ range 400, row (30400+i)) = 1250983556 := by decide +kernel
lemma block47 : (∑ i ∈ range 400, row (30800+i)) = 1167408923 := by decide +kernel
lemma block48 : (∑ i ∈ range 400, row (31200+i)) = 1084750255 := by decide +kernel
lemma block49 : (∑ i ∈ range 400, row (31600+i)) = 1002946343 := by decide +kernel
lemma block50 : (∑ i ∈ range 400, row (32000+i)) = 921938207 := by decide +kernel
lemma block51 : (∑ i ∈ range 400, row (32400+i)) = 841669087 := by decide +kernel
lemma block52 : (∑ i ∈ range 400, row (32800+i)) = 762084107 := by decide +kernel
lemma block53 : (∑ i ∈ range 400, row (33200+i)) = 683130290 := by decide +kernel
lemma block54 : (∑ i ∈ range 400, row (33600+i)) = 604756336 := by decide +kernel
lemma block55 : (∑ i ∈ range 400, row (34000+i)) = 526912486 := by decide +kernel
lemma block56 : (∑ i ∈ range 400, row (34400+i)) = 449550417 := by decide +kernel
lemma block57 : (∑ i ∈ range 400, row (34800+i)) = 372623196 := by decide +kernel
lemma block58 : (∑ i ∈ range 400, row (35200+i)) = 296085015 := by decide +kernel
lemma block59 : (∑ i ∈ range 400, row (35600+i)) = 219891320 := by decide +kernel
lemma block60 : (∑ i ∈ range 400, row (36000+i)) = 143998415 := by decide +kernel
lemma block61 : (∑ i ∈ range 400, row (36400+i)) = 68363677 := by decide +kernel
lemma block62 : (∑ i ∈ range 400, row (36800+i)) = 6218529 := by decide +kernel
lemma block63 : (∑ i ∈ range 400, row (37200+i)) = 0 := by decide +kernel
lemma block64 : (∑ i ∈ range 400, row (37600+i)) = 0 := by decide +kernel
lemma block65 : (∑ i ∈ range 400, row (38000+i)) = 0 := by decide +kernel
lemma block66 : (∑ i ∈ range 400, row (38400+i)) = 0 := by decide +kernel
lemma block67 : (∑ i ∈ range 400, row (38800+i)) = 0 := by decide +kernel
lemma block68 : (∑ i ∈ range 400, row (39200+i)) = 0 := by decide +kernel
lemma block69 : (∑ i ∈ range 400, row (39600+i)) = 0 := by decide +kernel
lemma block70 : (∑ i ∈ range 1, row (40000+i)) = 0 := by decide +kernel
lemma total0 : table 400 = 8537884560 := by
  rw [show (400:ℕ)=0+400 by decide,table_add,show table 0=0 by rfl,show (12000:ℕ)+0=12000 by decide,block0]

lemma total1 : table 800 = 16728071066 := by
  rw [show (800:ℕ)=400+400 by decide,table_add,total0,show (12000:ℕ)+400=12400 by decide,block1]

lemma total2 : table 1200 = 24590771621 := by
  rw [show (1200:ℕ)=800+400 by decide,table_add,total1,show (12000:ℕ)+800=12800 by decide,block2]

lemma total3 : table 1600 = 32144367048 := by
  rw [show (1600:ℕ)=1200+400 by decide,table_add,total2,show (12000:ℕ)+1200=13200 by decide,block3]

lemma total4 : table 2000 = 39405618781 := by
  rw [show (2000:ℕ)=1600+400 by decide,table_add,total3,show (12000:ℕ)+1600=13600 by decide,block4]

lemma total5 : table 2400 = 46389851077 := by
  rw [show (2400:ℕ)=2000+400 by decide,table_add,total4,show (12000:ℕ)+2000=14000 by decide,block5]

lemma total6 : table 2800 = 53111108038 := by
  rw [show (2800:ℕ)=2400+400 by decide,table_add,total5,show (12000:ℕ)+2400=14400 by decide,block6]

lemma total7 : table 3200 = 59582289833 := by
  rw [show (3200:ℕ)=2800+400 by decide,table_add,total6,show (12000:ℕ)+2800=14800 by decide,block7]

lemma total8 : table 3600 = 65815271125 := by
  rw [show (3600:ℕ)=3200+400 by decide,table_add,total7,show (12000:ℕ)+3200=15200 by decide,block8]

lemma total9 : table 4000 = 71821004529 := by
  rw [show (4000:ℕ)=3600+400 by decide,table_add,total8,show (12000:ℕ)+3600=15600 by decide,block9]

lemma total10 : table 4400 = 77609611249 := by
  rw [show (4400:ℕ)=4000+400 by decide,table_add,total9,show (12000:ℕ)+4000=16000 by decide,block10]

lemma total11 : table 4800 = 83190460815 := by
  rw [show (4800:ℕ)=4400+400 by decide,table_add,total10,show (12000:ℕ)+4400=16400 by decide,block11]

lemma total12 : table 5200 = 88572241428 := by
  rw [show (5200:ℕ)=4800+400 by decide,table_add,total11,show (12000:ℕ)+4800=16800 by decide,block12]

lemma total13 : table 5600 = 93763022137 := by
  rw [show (5600:ℕ)=5200+400 by decide,table_add,total12,show (12000:ℕ)+5200=17200 by decide,block13]

lemma total14 : table 6000 = 98770308104 := by
  rw [show (6000:ℕ)=5600+400 by decide,table_add,total13,show (12000:ℕ)+5600=17600 by decide,block14]

lemma total15 : table 6400 = 103601089719 := by
  rw [show (6400:ℕ)=6000+400 by decide,table_add,total14,show (12000:ℕ)+6000=18000 by decide,block15]

lemma total16 : table 6800 = 108261886457 := by
  rw [show (6800:ℕ)=6400+400 by decide,table_add,total15,show (12000:ℕ)+6400=18400 by decide,block16]

lemma total17 : table 7200 = 112758786072 := by
  rw [show (7200:ℕ)=6800+400 by decide,table_add,total16,show (12000:ℕ)+6800=18800 by decide,block17]

lemma total18 : table 7600 = 117097479794 := by
  rw [show (7600:ℕ)=7200+400 by decide,table_add,total17,show (12000:ℕ)+7200=19200 by decide,block18]

lemma total19 : table 8000 = 121283293859 := by
  rw [show (8000:ℕ)=7600+400 by decide,table_add,total18,show (12000:ℕ)+7600=19600 by decide,block19]

lemma total20 : table 8400 = 125321218001 := by
  rw [show (8400:ℕ)=8000+400 by decide,table_add,total19,show (12000:ℕ)+8000=20000 by decide,block20]

lemma total21 : table 8800 = 129215931142 := by
  rw [show (8800:ℕ)=8400+400 by decide,table_add,total20,show (12000:ℕ)+8400=20400 by decide,block21]

lemma total22 : table 9200 = 132971824553 := by
  rw [show (9200:ℕ)=8800+400 by decide,table_add,total21,show (12000:ℕ)+8800=20800 by decide,block22]

lemma total23 : table 9600 = 136593022931 := by
  rw [show (9600:ℕ)=9200+400 by decide,table_add,total22,show (12000:ℕ)+9200=21200 by decide,block23]

lemma total24 : table 10000 = 140083403460 := by
  rw [show (10000:ℕ)=9600+400 by decide,table_add,total23,show (12000:ℕ)+9600=21600 by decide,block24]

lemma total25 : table 10400 = 143446613186 := by
  rw [show (10400:ℕ)=10000+400 by decide,table_add,total24,show (12000:ℕ)+10000=22000 by decide,block25]

lemma total26 : table 10800 = 146686084806 := by
  rw [show (10800:ℕ)=10400+400 by decide,table_add,total25,show (12000:ℕ)+10400=22400 by decide,block26]

lemma total27 : table 11200 = 149805051075 := by
  rw [show (11200:ℕ)=10800+400 by decide,table_add,total26,show (12000:ℕ)+10800=22800 by decide,block27]

lemma total28 : table 11600 = 152806558002 := by
  rw [show (11600:ℕ)=11200+400 by decide,table_add,total27,show (12000:ℕ)+11200=23200 by decide,block28]

lemma total29 : table 12000 = 155693476855 := by
  rw [show (12000:ℕ)=11600+400 by decide,table_add,total28,show (12000:ℕ)+11600=23600 by decide,block29]

lemma total30 : table 12400 = 158468515227 := by
  rw [show (12400:ℕ)=12000+400 by decide,table_add,total29,show (12000:ℕ)+12000=24000 by decide,block30]

lemma total31 : table 12800 = 161134227160 := by
  rw [show (12800:ℕ)=12400+400 by decide,table_add,total30,show (12000:ℕ)+12400=24400 by decide,block31]

lemma total32 : table 13200 = 163693022388 := by
  rw [show (13200:ℕ)=12800+400 by decide,table_add,total31,show (12000:ℕ)+12800=24800 by decide,block32]

lemma total33 : table 13600 = 166147174945 := by
  rw [show (13600:ℕ)=13200+400 by decide,table_add,total32,show (12000:ℕ)+13200=25200 by decide,block33]

lemma total34 : table 14000 = 168498831017 := by
  rw [show (14000:ℕ)=13600+400 by decide,table_add,total33,show (12000:ℕ)+13600=25600 by decide,block34]

lemma total35 : table 14400 = 170750016160 := by
  rw [show (14400:ℕ)=14000+400 by decide,table_add,total34,show (12000:ℕ)+14000=26000 by decide,block35]

lemma total36 : table 14800 = 172902642041 := by
  rw [show (14800:ℕ)=14400+400 by decide,table_add,total35,show (12000:ℕ)+14400=26400 by decide,block36]

lemma total37 : table 15200 = 174958512551 := by
  rw [show (15200:ℕ)=14800+400 by decide,table_add,total36,show (12000:ℕ)+14800=26800 by decide,block37]

lemma total38 : table 15600 = 176919329557 := by
  rw [show (15600:ℕ)=15200+400 by decide,table_add,total37,show (12000:ℕ)+15200=27200 by decide,block38]

lemma total39 : table 16000 = 178786698149 := by
  rw [show (16000:ℕ)=15600+400 by decide,table_add,total38,show (12000:ℕ)+15600=27600 by decide,block39]

lemma total40 : table 16400 = 180562131515 := by
  rw [show (16400:ℕ)=16000+400 by decide,table_add,total39,show (12000:ℕ)+16000=28000 by decide,block40]

lemma total41 : table 16800 = 182247055509 := by
  rw [show (16800:ℕ)=16400+400 by decide,table_add,total40,show (12000:ℕ)+16400=28400 by decide,block41]

lemma total42 : table 17200 = 183842812776 := by
  rw [show (17200:ℕ)=16800+400 by decide,table_add,total41,show (12000:ℕ)+16800=28800 by decide,block42]

lemma total43 : table 17600 = 185350666699 := by
  rw [show (17600:ℕ)=17200+400 by decide,table_add,total42,show (12000:ℕ)+17200=29200 by decide,block43]

lemma total44 : table 18000 = 186771804934 := by
  rw [show (18000:ℕ)=17600+400 by decide,table_add,total43,show (12000:ℕ)+17600=29600 by decide,block44]

lemma total45 : table 18400 = 188107342793 := by
  rw [show (18400:ℕ)=18000+400 by decide,table_add,total44,show (12000:ℕ)+18000=30000 by decide,block45]

lemma total46 : table 18800 = 189358326349 := by
  rw [show (18800:ℕ)=18400+400 by decide,table_add,total45,show (12000:ℕ)+18400=30400 by decide,block46]

lemma total47 : table 19200 = 190525735272 := by
  rw [show (19200:ℕ)=18800+400 by decide,table_add,total46,show (12000:ℕ)+18800=30800 by decide,block47]

lemma total48 : table 19600 = 191610485527 := by
  rw [show (19600:ℕ)=19200+400 by decide,table_add,total47,show (12000:ℕ)+19200=31200 by decide,block48]

lemma total49 : table 20000 = 192613431870 := by
  rw [show (20000:ℕ)=19600+400 by decide,table_add,total48,show (12000:ℕ)+19600=31600 by decide,block49]

lemma total50 : table 20400 = 193535370077 := by
  rw [show (20400:ℕ)=20000+400 by decide,table_add,total49,show (12000:ℕ)+20000=32000 by decide,block50]

lemma total51 : table 20800 = 194377039164 := by
  rw [show (20800:ℕ)=20400+400 by decide,table_add,total50,show (12000:ℕ)+20400=32400 by decide,block51]

lemma total52 : table 21200 = 195139123271 := by
  rw [show (21200:ℕ)=20800+400 by decide,table_add,total51,show (12000:ℕ)+20800=32800 by decide,block52]

lemma total53 : table 21600 = 195822253561 := by
  rw [show (21600:ℕ)=21200+400 by decide,table_add,total52,show (12000:ℕ)+21200=33200 by decide,block53]

lemma total54 : table 22000 = 196427009897 := by
  rw [show (22000:ℕ)=21600+400 by decide,table_add,total53,show (12000:ℕ)+21600=33600 by decide,block54]

lemma total55 : table 22400 = 196953922383 := by
  rw [show (22400:ℕ)=22000+400 by decide,table_add,total54,show (12000:ℕ)+22000=34000 by decide,block55]

lemma total56 : table 22800 = 197403472800 := by
  rw [show (22800:ℕ)=22400+400 by decide,table_add,total55,show (12000:ℕ)+22400=34400 by decide,block56]

lemma total57 : table 23200 = 197776095996 := by
  rw [show (23200:ℕ)=22800+400 by decide,table_add,total56,show (12000:ℕ)+22800=34800 by decide,block57]

lemma total58 : table 23600 = 198072181011 := by
  rw [show (23600:ℕ)=23200+400 by decide,table_add,total57,show (12000:ℕ)+23200=35200 by decide,block58]

lemma total59 : table 24000 = 198292072331 := by
  rw [show (24000:ℕ)=23600+400 by decide,table_add,total58,show (12000:ℕ)+23600=35600 by decide,block59]

lemma total60 : table 24400 = 198436070746 := by
  rw [show (24400:ℕ)=24000+400 by decide,table_add,total59,show (12000:ℕ)+24000=36000 by decide,block60]

lemma total61 : table 24800 = 198504434423 := by
  rw [show (24800:ℕ)=24400+400 by decide,table_add,total60,show (12000:ℕ)+24400=36400 by decide,block61]

lemma total62 : table 25200 = 198510652952 := by
  rw [show (25200:ℕ)=24800+400 by decide,table_add,total61,show (12000:ℕ)+24800=36800 by decide,block62]

lemma total63 : table 25600 = 198510652952 := by
  rw [show (25600:ℕ)=25200+400 by decide,table_add,total62,show (12000:ℕ)+25200=37200 by decide,block63]

lemma total64 : table 26000 = 198510652952 := by
  rw [show (26000:ℕ)=25600+400 by decide,table_add,total63,show (12000:ℕ)+25600=37600 by decide,block64]

lemma total65 : table 26400 = 198510652952 := by
  rw [show (26400:ℕ)=26000+400 by decide,table_add,total64,show (12000:ℕ)+26000=38000 by decide,block65]

lemma total66 : table 26800 = 198510652952 := by
  rw [show (26800:ℕ)=26400+400 by decide,table_add,total65,show (12000:ℕ)+26400=38400 by decide,block66]

lemma total67 : table 27200 = 198510652952 := by
  rw [show (27200:ℕ)=26800+400 by decide,table_add,total66,show (12000:ℕ)+26800=38800 by decide,block67]

lemma total68 : table 27600 = 198510652952 := by
  rw [show (27600:ℕ)=27200+400 by decide,table_add,total67,show (12000:ℕ)+27200=39200 by decide,block68]

lemma total69 : table 28000 = 198510652952 := by
  rw [show (28000:ℕ)=27600+400 by decide,table_add,total68,show (12000:ℕ)+27600=39600 by decide,block69]

lemma total70 : table 28001 = 198510652952 := by
  rw [show (28001:ℕ)=28000+1 by decide,table_add,total69,show (12000:ℕ)+28000=40000 by decide,block70]

theorem table_exact : table 28001 = 198510652952 := total70
#print axioms table_exact
end ChenNovaWideGrid
