/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! A kernel-checked upper quadrature on the new factor range. -/

namespace ChenNovaGrid
open Finset Real

def bits (i j : ℕ) := (if 2896 ≤ i then 1 else 0) + (if 2896 ≤ j then 1 else 0)
def den (i j : ℕ) := 2*i*j*(9600-i-j-2)
def ticket (i j : ℕ) := (bits i j*9600*10^12+den i j-1)/den i j

def rowAux (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => rowAux i j + ticket i (max 2896 i + j)

def row (i : ℕ) := rowAux i (((9600-i)/2+1-i)-(2896-i))

def table : ℕ → ℕ
  | 0 => 0
  | i+1 => table i + row (912+i)

lemma table_add (a b : ℕ) : table (a+b) = table a + ∑ i ∈ range b, row (912+a+i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    change table (a+b+1) = table a + ∑ i ∈ range (b+1), row (912+a+i)
    rw [table, ih, sum_range_succ]
    simp only [← Nat.add_assoc]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem block0 : (∑ i ∈ range 12, row (912+i)) = 5009748520 := by decide +kernel
theorem block1 : (∑ i ∈ range 12, row (924+i)) = 4937076814 := by decide +kernel
theorem block2 : (∑ i ∈ range 12, row (936+i)) = 4866205274 := by decide +kernel
theorem block3 : (∑ i ∈ range 12, row (948+i)) = 4797065755 := by decide +kernel
theorem block4 : (∑ i ∈ range 12, row (960+i)) = 4729592921 := by decide +kernel
theorem block5 : (∑ i ∈ range 12, row (972+i)) = 4663725488 := by decide +kernel
theorem block6 : (∑ i ∈ range 12, row (984+i)) = 4599404384 := by decide +kernel
theorem block7 : (∑ i ∈ range 12, row (996+i)) = 4536573833 := by decide +kernel
theorem block8 : (∑ i ∈ range 12, row (1008+i)) = 4475180574 := by decide +kernel
theorem block9 : (∑ i ∈ range 12, row (1020+i)) = 4415173789 := by decide +kernel
theorem block10 : (∑ i ∈ range 12, row (1032+i)) = 4356504974 := by decide +kernel
theorem block11 : (∑ i ∈ range 12, row (1044+i)) = 4299128053 := by decide +kernel
theorem block12 : (∑ i ∈ range 12, row (1056+i)) = 4242998647 := by decide +kernel
theorem block13 : (∑ i ∈ range 12, row (1068+i)) = 4188074920 := by decide +kernel
theorem block14 : (∑ i ∈ range 12, row (1080+i)) = 4134316213 := by decide +kernel
theorem block15 : (∑ i ∈ range 12, row (1092+i)) = 4081684087 := by decide +kernel
theorem block16 : (∑ i ∈ range 12, row (1104+i)) = 4030141792 := by decide +kernel
theorem block17 : (∑ i ∈ range 12, row (1116+i)) = 3979654006 := by decide +kernel
theorem block18 : (∑ i ∈ range 12, row (1128+i)) = 3930186761 := by decide +kernel
theorem block19 : (∑ i ∈ range 12, row (1140+i)) = 3881707647 := by decide +kernel
theorem block20 : (∑ i ∈ range 12, row (1152+i)) = 3834185874 := by decide +kernel
theorem block21 : (∑ i ∈ range 12, row (1164+i)) = 3787591451 := by decide +kernel
theorem block22 : (∑ i ∈ range 12, row (1176+i)) = 3741895738 := by decide +kernel
theorem block23 : (∑ i ∈ range 12, row (1188+i)) = 3697071465 := by decide +kernel
theorem block24 : (∑ i ∈ range 12, row (1200+i)) = 3653092194 := by decide +kernel
theorem block25 : (∑ i ∈ range 12, row (1212+i)) = 3609932681 := by decide +kernel
theorem block26 : (∑ i ∈ range 12, row (1224+i)) = 3567568520 := by decide +kernel
theorem block27 : (∑ i ∈ range 12, row (1236+i)) = 3525976500 := by decide +kernel
theorem block28 : (∑ i ∈ range 12, row (1248+i)) = 3485133856 := by decide +kernel
theorem block29 : (∑ i ∈ range 12, row (1260+i)) = 3445019150 := by decide +kernel
theorem block30 : (∑ i ∈ range 12, row (1272+i)) = 3405611525 := by decide +kernel
theorem block31 : (∑ i ∈ range 12, row (1284+i)) = 3366890878 := by decide +kernel
theorem block32 : (∑ i ∈ range 12, row (1296+i)) = 3328837884 := by decide +kernel
theorem block33 : (∑ i ∈ range 12, row (1308+i)) = 3291434053 := by decide +kernel
theorem block34 : (∑ i ∈ range 12, row (1320+i)) = 3254661363 := by decide +kernel
theorem block35 : (∑ i ∈ range 12, row (1332+i)) = 3218502467 := by decide +kernel
theorem block36 : (∑ i ∈ range 12, row (1344+i)) = 3182940647 := by decide +kernel
theorem block37 : (∑ i ∈ range 12, row (1356+i)) = 3147959984 := by decide +kernel
theorem block38 : (∑ i ∈ range 12, row (1368+i)) = 3113544600 := by decide +kernel
theorem block39 : (∑ i ∈ range 12, row (1380+i)) = 3079679853 := by decide +kernel
theorem block40 : (∑ i ∈ range 12, row (1392+i)) = 3046351062 := by decide +kernel
theorem block41 : (∑ i ∈ range 12, row (1404+i)) = 3013544263 := by decide +kernel
theorem block42 : (∑ i ∈ range 12, row (1416+i)) = 2981245922 := by decide +kernel
theorem block43 : (∑ i ∈ range 12, row (1428+i)) = 2949442901 := by decide +kernel
theorem block44 : (∑ i ∈ range 12, row (1440+i)) = 2918122633 := by decide +kernel
theorem block45 : (∑ i ∈ range 12, row (1452+i)) = 2887272773 := by decide +kernel
theorem block46 : (∑ i ∈ range 12, row (1464+i)) = 2856881632 := by decide +kernel
theorem block47 : (∑ i ∈ range 12, row (1476+i)) = 2826937626 := by decide +kernel
theorem block48 : (∑ i ∈ range 12, row (1488+i)) = 2797429700 := by decide +kernel
theorem block49 : (∑ i ∈ range 12, row (1500+i)) = 2768347209 := by decide +kernel
theorem block50 : (∑ i ∈ range 12, row (1512+i)) = 2739679583 := by decide +kernel
theorem block51 : (∑ i ∈ range 12, row (1524+i)) = 2711416781 := by decide +kernel
theorem block52 : (∑ i ∈ range 12, row (1536+i)) = 2683549074 := by decide +kernel
theorem block53 : (∑ i ∈ range 12, row (1548+i)) = 2656066982 := by decide +kernel
theorem block54 : (∑ i ∈ range 12, row (1560+i)) = 2628961357 := by decide +kernel
theorem block55 : (∑ i ∈ range 12, row (1572+i)) = 2602223292 := by decide +kernel
theorem block56 : (∑ i ∈ range 12, row (1584+i)) = 2575844071 := by decide +kernel
theorem block57 : (∑ i ∈ range 12, row (1596+i)) = 2549815344 := by decide +kernel
theorem block58 : (∑ i ∈ range 12, row (1608+i)) = 2524128994 := by decide +kernel
theorem block59 : (∑ i ∈ range 12, row (1620+i)) = 2498777069 := by decide +kernel
theorem block60 : (∑ i ∈ range 12, row (1632+i)) = 2473751997 := by decide +kernel
theorem block61 : (∑ i ∈ range 12, row (1644+i)) = 2449046209 := by decide +kernel
theorem block62 : (∑ i ∈ range 12, row (1656+i)) = 2424652587 := by decide +kernel
theorem block63 : (∑ i ∈ range 12, row (1668+i)) = 2400564028 := by decide +kernel
theorem block64 : (∑ i ∈ range 12, row (1680+i)) = 2376773681 := by decide +kernel
theorem block65 : (∑ i ∈ range 12, row (1692+i)) = 2353274899 := by decide +kernel
theorem block66 : (∑ i ∈ range 12, row (1704+i)) = 2330061433 := by decide +kernel
theorem block67 : (∑ i ∈ range 12, row (1716+i)) = 2307126608 := by decide +kernel
theorem block68 : (∑ i ∈ range 12, row (1728+i)) = 2284464632 := by decide +kernel
theorem block69 : (∑ i ∈ range 12, row (1740+i)) = 2262069357 := by decide +kernel
theorem block70 : (∑ i ∈ range 12, row (1752+i)) = 2239935178 := by decide +kernel
theorem block71 : (∑ i ∈ range 12, row (1764+i)) = 2218056374 := by decide +kernel
theorem block72 : (∑ i ∈ range 12, row (1776+i)) = 2196427398 := by decide +kernel
theorem block73 : (∑ i ∈ range 12, row (1788+i)) = 2175042960 := by decide +kernel
theorem block74 : (∑ i ∈ range 12, row (1800+i)) = 2153897910 := by decide +kernel
theorem block75 : (∑ i ∈ range 12, row (1812+i)) = 2132987133 := by decide +kernel
theorem block76 : (∑ i ∈ range 12, row (1824+i)) = 2112305793 := by decide +kernel
theorem block77 : (∑ i ∈ range 12, row (1836+i)) = 2091848784 := by decide +kernel
theorem block78 : (∑ i ∈ range 12, row (1848+i)) = 2071611650 := by decide +kernel
theorem block79 : (∑ i ∈ range 12, row (1860+i)) = 2051589915 := by decide +kernel
theorem block80 : (∑ i ∈ range 12, row (1872+i)) = 2031778958 := by decide +kernel
theorem block81 : (∑ i ∈ range 12, row (1884+i)) = 2012174429 := by decide +kernel
theorem block82 : (∑ i ∈ range 12, row (1896+i)) = 1992772129 := by decide +kernel
theorem block83 : (∑ i ∈ range 12, row (1908+i)) = 1973567904 := by decide +kernel
theorem block84 : (∑ i ∈ range 12, row (1920+i)) = 1954557777 := by decide +kernel
theorem block85 : (∑ i ∈ range 12, row (1932+i)) = 1935737670 := by decide +kernel
theorem block86 : (∑ i ∈ range 12, row (1944+i)) = 1917103974 := by decide +kernel
theorem block87 : (∑ i ∈ range 12, row (1956+i)) = 1898652691 := by decide +kernel
theorem block88 : (∑ i ∈ range 12, row (1968+i)) = 1880380190 := by decide +kernel
theorem block89 : (∑ i ∈ range 12, row (1980+i)) = 1862283041 := by decide +kernel
theorem block90 : (∑ i ∈ range 12, row (1992+i)) = 1844357654 := by decide +kernel
theorem block91 : (∑ i ∈ range 12, row (2004+i)) = 1826600656 := by decide +kernel
theorem block92 : (∑ i ∈ range 12, row (2016+i)) = 1809008599 := by decide +kernel
theorem block93 : (∑ i ∈ range 12, row (2028+i)) = 1791578353 := by decide +kernel
theorem block94 : (∑ i ∈ range 12, row (2040+i)) = 1774306626 := by decide +kernel
theorem block95 : (∑ i ∈ range 12, row (2052+i)) = 1757190279 := by decide +kernel
theorem block96 : (∑ i ∈ range 12, row (2064+i)) = 1740226339 := by decide +kernel
theorem block97 : (∑ i ∈ range 12, row (2076+i)) = 1723411866 := by decide +kernel
theorem block98 : (∑ i ∈ range 12, row (2088+i)) = 1706743849 := by decide +kernel
theorem block99 : (∑ i ∈ range 12, row (2100+i)) = 1690219478 := by decide +kernel
theorem block100 : (∑ i ∈ range 12, row (2112+i)) = 1673835889 := by decide +kernel
theorem block101 : (∑ i ∈ range 12, row (2124+i)) = 1657590537 := by decide +kernel
theorem block102 : (∑ i ∈ range 12, row (2136+i)) = 1641480495 := by decide +kernel
theorem block103 : (∑ i ∈ range 12, row (2148+i)) = 1625503237 := by decide +kernel
theorem block104 : (∑ i ∈ range 12, row (2160+i)) = 1609656335 := by decide +kernel
theorem block105 : (∑ i ∈ range 12, row (2172+i)) = 1593937152 := by decide +kernel
theorem block106 : (∑ i ∈ range 12, row (2184+i)) = 1578343238 := by decide +kernel
theorem block107 : (∑ i ∈ range 12, row (2196+i)) = 1562872146 := by decide +kernel
theorem block108 : (∑ i ∈ range 12, row (2208+i)) = 1547521630 := by decide +kernel
theorem block109 : (∑ i ∈ range 12, row (2220+i)) = 1532289314 := by decide +kernel
theorem block110 : (∑ i ∈ range 12, row (2232+i)) = 1517172872 := by decide +kernel
theorem block111 : (∑ i ∈ range 12, row (2244+i)) = 1502170214 := by decide +kernel
theorem block112 : (∑ i ∈ range 12, row (2256+i)) = 1487279114 := by decide +kernel
theorem block113 : (∑ i ∈ range 12, row (2268+i)) = 1472497275 := by decide +kernel
theorem block114 : (∑ i ∈ range 12, row (2280+i)) = 1457822822 := by decide +kernel
theorem block115 : (∑ i ∈ range 12, row (2292+i)) = 1443253620 := by decide +kernel
theorem block116 : (∑ i ∈ range 12, row (2304+i)) = 1428787661 := by decide +kernel
theorem block117 : (∑ i ∈ range 12, row (2316+i)) = 1414422921 := by decide +kernel
theorem block118 : (∑ i ∈ range 12, row (2328+i)) = 1400157554 := by decide +kernel
theorem block119 : (∑ i ∈ range 12, row (2340+i)) = 1385989614 := by decide +kernel
theorem block120 : (∑ i ∈ range 12, row (2352+i)) = 1371917201 := by decide +kernel
theorem block121 : (∑ i ∈ range 12, row (2364+i)) = 1357938491 := by decide +kernel
theorem block122 : (∑ i ∈ range 12, row (2376+i)) = 1344051699 := by decide +kernel
theorem block123 : (∑ i ∈ range 12, row (2388+i)) = 1330255057 := by decide +kernel
theorem block124 : (∑ i ∈ range 12, row (2400+i)) = 1316546838 := by decide +kernel
theorem block125 : (∑ i ∈ range 12, row (2412+i)) = 1302925340 := by decide +kernel
theorem block126 : (∑ i ∈ range 12, row (2424+i)) = 1289388819 := by decide +kernel
theorem block127 : (∑ i ∈ range 12, row (2436+i)) = 1275935679 := by decide +kernel
theorem block128 : (∑ i ∈ range 12, row (2448+i)) = 1262564377 := by decide +kernel
theorem block129 : (∑ i ∈ range 12, row (2460+i)) = 1249273192 := by decide +kernel
theorem block130 : (∑ i ∈ range 12, row (2472+i)) = 1236060646 := by decide +kernel
theorem block131 : (∑ i ∈ range 12, row (2484+i)) = 1222925085 := by decide +kernel
theorem block132 : (∑ i ∈ range 12, row (2496+i)) = 1209865175 := by decide +kernel
theorem block133 : (∑ i ∈ range 12, row (2508+i)) = 1196879313 := by decide +kernel
theorem block134 : (∑ i ∈ range 12, row (2520+i)) = 1183966016 := by decide +kernel
theorem block135 : (∑ i ∈ range 12, row (2532+i)) = 1171123966 := by decide +kernel
theorem block136 : (∑ i ∈ range 12, row (2544+i)) = 1158351604 := by decide +kernel
theorem block137 : (∑ i ∈ range 12, row (2556+i)) = 1145647553 := by decide +kernel
theorem block138 : (∑ i ∈ range 12, row (2568+i)) = 1133010562 := by decide +kernel
theorem block139 : (∑ i ∈ range 12, row (2580+i)) = 1120439188 := by decide +kernel
theorem block140 : (∑ i ∈ range 12, row (2592+i)) = 1107932112 := by decide +kernel
theorem block141 : (∑ i ∈ range 12, row (2604+i)) = 1095488052 := by decide +kernel
theorem block142 : (∑ i ∈ range 12, row (2616+i)) = 1083105633 := by decide +kernel
theorem block143 : (∑ i ∈ range 12, row (2628+i)) = 1070783684 := by decide +kernel
theorem block144 : (∑ i ∈ range 12, row (2640+i)) = 1058520935 := by decide +kernel
theorem block145 : (∑ i ∈ range 12, row (2652+i)) = 1046316130 := by decide +kernel
theorem block146 : (∑ i ∈ range 12, row (2664+i)) = 1034168014 := by decide +kernel
theorem block147 : (∑ i ∈ range 12, row (2676+i)) = 1022075392 := by decide +kernel
theorem block148 : (∑ i ∈ range 12, row (2688+i)) = 1010037220 := by decide +kernel
theorem block149 : (∑ i ∈ range 12, row (2700+i)) = 998052102 := by decide +kernel
theorem block150 : (∑ i ∈ range 12, row (2712+i)) = 986119111 := by decide +kernel
theorem block151 : (∑ i ∈ range 12, row (2724+i)) = 974237028 := by decide +kernel
theorem block152 : (∑ i ∈ range 12, row (2736+i)) = 962404676 := by decide +kernel
theorem block153 : (∑ i ∈ range 12, row (2748+i)) = 950621028 := by decide +kernel
theorem block154 : (∑ i ∈ range 12, row (2760+i)) = 938884914 := by decide +kernel
theorem block155 : (∑ i ∈ range 12, row (2772+i)) = 927195370 := by decide +kernel
theorem block156 : (∑ i ∈ range 12, row (2784+i)) = 915551213 := by decide +kernel
theorem block157 : (∑ i ∈ range 12, row (2796+i)) = 903951506 := by decide +kernel
theorem block158 : (∑ i ∈ range 12, row (2808+i)) = 892395162 := by decide +kernel
theorem block159 : (∑ i ∈ range 12, row (2820+i)) = 880881106 := by decide +kernel
theorem block160 : (∑ i ∈ range 12, row (2832+i)) = 869408450 := by decide +kernel
theorem block161 : (∑ i ∈ range 12, row (2844+i)) = 857976113 := by decide +kernel
theorem block162 : (∑ i ∈ range 12, row (2856+i)) = 846583100 := by decide +kernel
theorem block163 : (∑ i ∈ range 12, row (2868+i)) = 835228417 := by decide +kernel
theorem block164 : (∑ i ∈ range 12, row (2880+i)) = 823911178 := by decide +kernel
theorem block165 : (∑ i ∈ range 12, row (2892+i)) = 1344714385 := by decide +kernel
theorem block166 : (∑ i ∈ range 12, row (2904+i)) = 1554129116 := by decide +kernel
theorem block167 : (∑ i ∈ range 12, row (2916+i)) = 1488598450 := by decide +kernel
theorem block168 : (∑ i ∈ range 12, row (2928+i)) = 1423250590 := by decide +kernel
theorem block169 : (∑ i ∈ range 12, row (2940+i)) = 1358077615 := by decide +kernel
theorem block170 : (∑ i ∈ range 12, row (2952+i)) = 1293071271 := by decide +kernel
theorem block171 : (∑ i ∈ range 12, row (2964+i)) = 1228223742 := by decide +kernel
theorem block172 : (∑ i ∈ range 12, row (2976+i)) = 1163527112 := by decide +kernel
theorem block173 : (∑ i ∈ range 12, row (2988+i)) = 1098973370 := by decide +kernel
theorem block174 : (∑ i ∈ range 12, row (3000+i)) = 1034554759 := by decide +kernel
theorem block175 : (∑ i ∈ range 12, row (3012+i)) = 970263295 := by decide +kernel
theorem block176 : (∑ i ∈ range 12, row (3024+i)) = 906091143 := by decide +kernel
theorem block177 : (∑ i ∈ range 12, row (3036+i)) = 842030473 := by decide +kernel
theorem block178 : (∑ i ∈ range 12, row (3048+i)) = 778073519 := by decide +kernel
theorem block179 : (∑ i ∈ range 12, row (3060+i)) = 714212403 := by decide +kernel
theorem block180 : (∑ i ∈ range 12, row (3072+i)) = 650439379 := by decide +kernel
theorem block181 : (∑ i ∈ range 12, row (3084+i)) = 586746576 := by decide +kernel
theorem block182 : (∑ i ∈ range 12, row (3096+i)) = 523126216 := by decide +kernel
theorem block183 : (∑ i ∈ range 12, row (3108+i)) = 459570443 := by decide +kernel
theorem block184 : (∑ i ∈ range 12, row (3120+i)) = 396071502 := by decide +kernel
theorem block185 : (∑ i ∈ range 12, row (3132+i)) = 332621540 := by decide +kernel
theorem block186 : (∑ i ∈ range 12, row (3144+i)) = 269212626 := by decide +kernel
theorem block187 : (∑ i ∈ range 12, row (3156+i)) = 205836988 := by decide +kernel
theorem block188 : (∑ i ∈ range 12, row (3168+i)) = 142486656 := by decide +kernel
theorem block189 : (∑ i ∈ range 12, row (3180+i)) = 79153761 := by decide +kernel
theorem block190 : (∑ i ∈ range 9, row (3192+i)) = 17882370 := by decide +kernel

theorem sumStep0 : table 384 = 131274114284 := by
  rw [show 384 = 372+12 by decide, table_add, show 912+372 = 1284 by decide, block31]
  rw [show 372 = 360+12 by decide, table_add, show 912+360 = 1272 by decide, block30]
  rw [show 360 = 348+12 by decide, table_add, show 912+348 = 1260 by decide, block29]
  rw [show 348 = 336+12 by decide, table_add, show 912+336 = 1248 by decide, block28]
  rw [show 336 = 324+12 by decide, table_add, show 912+324 = 1236 by decide, block27]
  rw [show 324 = 312+12 by decide, table_add, show 912+312 = 1224 by decide, block26]
  rw [show 312 = 300+12 by decide, table_add, show 912+300 = 1212 by decide, block25]
  rw [show 300 = 288+12 by decide, table_add, show 912+288 = 1200 by decide, block24]
  rw [show 288 = 276+12 by decide, table_add, show 912+276 = 1188 by decide, block23]
  rw [show 276 = 264+12 by decide, table_add, show 912+264 = 1176 by decide, block22]
  rw [show 264 = 252+12 by decide, table_add, show 912+252 = 1164 by decide, block21]
  rw [show 252 = 240+12 by decide, table_add, show 912+240 = 1152 by decide, block20]
  rw [show 240 = 228+12 by decide, table_add, show 912+228 = 1140 by decide, block19]
  rw [show 228 = 216+12 by decide, table_add, show 912+216 = 1128 by decide, block18]
  rw [show 216 = 204+12 by decide, table_add, show 912+204 = 1116 by decide, block17]
  rw [show 204 = 192+12 by decide, table_add, show 912+192 = 1104 by decide, block16]
  rw [show 192 = 180+12 by decide, table_add, show 912+180 = 1092 by decide, block15]
  rw [show 180 = 168+12 by decide, table_add, show 912+168 = 1080 by decide, block14]
  rw [show 168 = 156+12 by decide, table_add, show 912+156 = 1068 by decide, block13]
  rw [show 156 = 144+12 by decide, table_add, show 912+144 = 1056 by decide, block12]
  rw [show 144 = 132+12 by decide, table_add, show 912+132 = 1044 by decide, block11]
  rw [show 132 = 120+12 by decide, table_add, show 912+120 = 1032 by decide, block10]
  rw [show 120 = 108+12 by decide, table_add, show 912+108 = 1020 by decide, block9]
  rw [show 108 = 96+12 by decide, table_add, show 912+96 = 1008 by decide, block8]
  rw [show 96 = 84+12 by decide, table_add, show 912+84 = 996 by decide, block7]
  rw [show 84 = 72+12 by decide, table_add, show 912+72 = 984 by decide, block6]
  rw [show 72 = 60+12 by decide, table_add, show 912+60 = 972 by decide, block5]
  rw [show 60 = 48+12 by decide, table_add, show 912+48 = 960 by decide, block4]
  rw [show 48 = 36+12 by decide, table_add, show 912+36 = 948 by decide, block3]
  rw [show 36 = 24+12 by decide, table_add, show 912+24 = 936 by decide, block2]
  rw [show 24 = 12+12 by decide, table_add, show 912+12 = 924 by decide, block1]
  rw [show 12 = 0+12 by decide, table_add, show 912+0 = 912 by decide, block0]
  rfl

theorem sumStep1 : table 768 = 221855728224 := by
  rw [show 768 = 756+12 by decide, table_add, show 912+756 = 1668 by decide, block63]
  rw [show 756 = 744+12 by decide, table_add, show 912+744 = 1656 by decide, block62]
  rw [show 744 = 732+12 by decide, table_add, show 912+732 = 1644 by decide, block61]
  rw [show 732 = 720+12 by decide, table_add, show 912+720 = 1632 by decide, block60]
  rw [show 720 = 708+12 by decide, table_add, show 912+708 = 1620 by decide, block59]
  rw [show 708 = 696+12 by decide, table_add, show 912+696 = 1608 by decide, block58]
  rw [show 696 = 684+12 by decide, table_add, show 912+684 = 1596 by decide, block57]
  rw [show 684 = 672+12 by decide, table_add, show 912+672 = 1584 by decide, block56]
  rw [show 672 = 660+12 by decide, table_add, show 912+660 = 1572 by decide, block55]
  rw [show 660 = 648+12 by decide, table_add, show 912+648 = 1560 by decide, block54]
  rw [show 648 = 636+12 by decide, table_add, show 912+636 = 1548 by decide, block53]
  rw [show 636 = 624+12 by decide, table_add, show 912+624 = 1536 by decide, block52]
  rw [show 624 = 612+12 by decide, table_add, show 912+612 = 1524 by decide, block51]
  rw [show 612 = 600+12 by decide, table_add, show 912+600 = 1512 by decide, block50]
  rw [show 600 = 588+12 by decide, table_add, show 912+588 = 1500 by decide, block49]
  rw [show 588 = 576+12 by decide, table_add, show 912+576 = 1488 by decide, block48]
  rw [show 576 = 564+12 by decide, table_add, show 912+564 = 1476 by decide, block47]
  rw [show 564 = 552+12 by decide, table_add, show 912+552 = 1464 by decide, block46]
  rw [show 552 = 540+12 by decide, table_add, show 912+540 = 1452 by decide, block45]
  rw [show 540 = 528+12 by decide, table_add, show 912+528 = 1440 by decide, block44]
  rw [show 528 = 516+12 by decide, table_add, show 912+516 = 1428 by decide, block43]
  rw [show 516 = 504+12 by decide, table_add, show 912+504 = 1416 by decide, block42]
  rw [show 504 = 492+12 by decide, table_add, show 912+492 = 1404 by decide, block41]
  rw [show 492 = 480+12 by decide, table_add, show 912+480 = 1392 by decide, block40]
  rw [show 480 = 468+12 by decide, table_add, show 912+468 = 1380 by decide, block39]
  rw [show 468 = 456+12 by decide, table_add, show 912+456 = 1368 by decide, block38]
  rw [show 456 = 444+12 by decide, table_add, show 912+444 = 1356 by decide, block37]
  rw [show 444 = 432+12 by decide, table_add, show 912+432 = 1344 by decide, block36]
  rw [show 432 = 420+12 by decide, table_add, show 912+420 = 1332 by decide, block35]
  rw [show 420 = 408+12 by decide, table_add, show 912+408 = 1320 by decide, block34]
  rw [show 408 = 396+12 by decide, table_add, show 912+396 = 1308 by decide, block33]
  rw [show 396 = 384+12 by decide, table_add, show 912+384 = 1296 by decide, block32]
  rw [sumStep0]

theorem sumStep2 : table 1152 = 287475252859 := by
  rw [show 1152 = 1140+12 by decide, table_add, show 912+1140 = 2052 by decide, block95]
  rw [show 1140 = 1128+12 by decide, table_add, show 912+1128 = 2040 by decide, block94]
  rw [show 1128 = 1116+12 by decide, table_add, show 912+1116 = 2028 by decide, block93]
  rw [show 1116 = 1104+12 by decide, table_add, show 912+1104 = 2016 by decide, block92]
  rw [show 1104 = 1092+12 by decide, table_add, show 912+1092 = 2004 by decide, block91]
  rw [show 1092 = 1080+12 by decide, table_add, show 912+1080 = 1992 by decide, block90]
  rw [show 1080 = 1068+12 by decide, table_add, show 912+1068 = 1980 by decide, block89]
  rw [show 1068 = 1056+12 by decide, table_add, show 912+1056 = 1968 by decide, block88]
  rw [show 1056 = 1044+12 by decide, table_add, show 912+1044 = 1956 by decide, block87]
  rw [show 1044 = 1032+12 by decide, table_add, show 912+1032 = 1944 by decide, block86]
  rw [show 1032 = 1020+12 by decide, table_add, show 912+1020 = 1932 by decide, block85]
  rw [show 1020 = 1008+12 by decide, table_add, show 912+1008 = 1920 by decide, block84]
  rw [show 1008 = 996+12 by decide, table_add, show 912+996 = 1908 by decide, block83]
  rw [show 996 = 984+12 by decide, table_add, show 912+984 = 1896 by decide, block82]
  rw [show 984 = 972+12 by decide, table_add, show 912+972 = 1884 by decide, block81]
  rw [show 972 = 960+12 by decide, table_add, show 912+960 = 1872 by decide, block80]
  rw [show 960 = 948+12 by decide, table_add, show 912+948 = 1860 by decide, block79]
  rw [show 948 = 936+12 by decide, table_add, show 912+936 = 1848 by decide, block78]
  rw [show 936 = 924+12 by decide, table_add, show 912+924 = 1836 by decide, block77]
  rw [show 924 = 912+12 by decide, table_add, show 912+912 = 1824 by decide, block76]
  rw [show 912 = 900+12 by decide, table_add, show 912+900 = 1812 by decide, block75]
  rw [show 900 = 888+12 by decide, table_add, show 912+888 = 1800 by decide, block74]
  rw [show 888 = 876+12 by decide, table_add, show 912+876 = 1788 by decide, block73]
  rw [show 876 = 864+12 by decide, table_add, show 912+864 = 1776 by decide, block72]
  rw [show 864 = 852+12 by decide, table_add, show 912+852 = 1764 by decide, block71]
  rw [show 852 = 840+12 by decide, table_add, show 912+840 = 1752 by decide, block70]
  rw [show 840 = 828+12 by decide, table_add, show 912+828 = 1740 by decide, block69]
  rw [show 828 = 816+12 by decide, table_add, show 912+816 = 1728 by decide, block68]
  rw [show 816 = 804+12 by decide, table_add, show 912+804 = 1716 by decide, block67]
  rw [show 804 = 792+12 by decide, table_add, show 912+792 = 1704 by decide, block66]
  rw [show 792 = 780+12 by decide, table_add, show 912+780 = 1692 by decide, block65]
  rw [show 780 = 768+12 by decide, table_add, show 912+768 = 1680 by decide, block64]
  rw [sumStep1]

theorem sumStep3 : table 1536 = 335457397155 := by
  rw [show 1536 = 1524+12 by decide, table_add, show 912+1524 = 2436 by decide, block127]
  rw [show 1524 = 1512+12 by decide, table_add, show 912+1512 = 2424 by decide, block126]
  rw [show 1512 = 1500+12 by decide, table_add, show 912+1500 = 2412 by decide, block125]
  rw [show 1500 = 1488+12 by decide, table_add, show 912+1488 = 2400 by decide, block124]
  rw [show 1488 = 1476+12 by decide, table_add, show 912+1476 = 2388 by decide, block123]
  rw [show 1476 = 1464+12 by decide, table_add, show 912+1464 = 2376 by decide, block122]
  rw [show 1464 = 1452+12 by decide, table_add, show 912+1452 = 2364 by decide, block121]
  rw [show 1452 = 1440+12 by decide, table_add, show 912+1440 = 2352 by decide, block120]
  rw [show 1440 = 1428+12 by decide, table_add, show 912+1428 = 2340 by decide, block119]
  rw [show 1428 = 1416+12 by decide, table_add, show 912+1416 = 2328 by decide, block118]
  rw [show 1416 = 1404+12 by decide, table_add, show 912+1404 = 2316 by decide, block117]
  rw [show 1404 = 1392+12 by decide, table_add, show 912+1392 = 2304 by decide, block116]
  rw [show 1392 = 1380+12 by decide, table_add, show 912+1380 = 2292 by decide, block115]
  rw [show 1380 = 1368+12 by decide, table_add, show 912+1368 = 2280 by decide, block114]
  rw [show 1368 = 1356+12 by decide, table_add, show 912+1356 = 2268 by decide, block113]
  rw [show 1356 = 1344+12 by decide, table_add, show 912+1344 = 2256 by decide, block112]
  rw [show 1344 = 1332+12 by decide, table_add, show 912+1332 = 2244 by decide, block111]
  rw [show 1332 = 1320+12 by decide, table_add, show 912+1320 = 2232 by decide, block110]
  rw [show 1320 = 1308+12 by decide, table_add, show 912+1308 = 2220 by decide, block109]
  rw [show 1308 = 1296+12 by decide, table_add, show 912+1296 = 2208 by decide, block108]
  rw [show 1296 = 1284+12 by decide, table_add, show 912+1284 = 2196 by decide, block107]
  rw [show 1284 = 1272+12 by decide, table_add, show 912+1272 = 2184 by decide, block106]
  rw [show 1272 = 1260+12 by decide, table_add, show 912+1260 = 2172 by decide, block105]
  rw [show 1260 = 1248+12 by decide, table_add, show 912+1248 = 2160 by decide, block104]
  rw [show 1248 = 1236+12 by decide, table_add, show 912+1236 = 2148 by decide, block103]
  rw [show 1236 = 1224+12 by decide, table_add, show 912+1224 = 2136 by decide, block102]
  rw [show 1224 = 1212+12 by decide, table_add, show 912+1212 = 2124 by decide, block101]
  rw [show 1212 = 1200+12 by decide, table_add, show 912+1200 = 2112 by decide, block100]
  rw [show 1200 = 1188+12 by decide, table_add, show 912+1188 = 2100 by decide, block99]
  rw [show 1188 = 1176+12 by decide, table_add, show 912+1176 = 2088 by decide, block98]
  rw [show 1176 = 1164+12 by decide, table_add, show 912+1164 = 2076 by decide, block97]
  rw [show 1164 = 1152+12 by decide, table_add, show 912+1152 = 2064 by decide, block96]
  rw [sumStep2]

theorem sumStep4 : table 1920 = 369606224220 := by
  rw [show 1920 = 1908+12 by decide, table_add, show 912+1908 = 2820 by decide, block159]
  rw [show 1908 = 1896+12 by decide, table_add, show 912+1896 = 2808 by decide, block158]
  rw [show 1896 = 1884+12 by decide, table_add, show 912+1884 = 2796 by decide, block157]
  rw [show 1884 = 1872+12 by decide, table_add, show 912+1872 = 2784 by decide, block156]
  rw [show 1872 = 1860+12 by decide, table_add, show 912+1860 = 2772 by decide, block155]
  rw [show 1860 = 1848+12 by decide, table_add, show 912+1848 = 2760 by decide, block154]
  rw [show 1848 = 1836+12 by decide, table_add, show 912+1836 = 2748 by decide, block153]
  rw [show 1836 = 1824+12 by decide, table_add, show 912+1824 = 2736 by decide, block152]
  rw [show 1824 = 1812+12 by decide, table_add, show 912+1812 = 2724 by decide, block151]
  rw [show 1812 = 1800+12 by decide, table_add, show 912+1800 = 2712 by decide, block150]
  rw [show 1800 = 1788+12 by decide, table_add, show 912+1788 = 2700 by decide, block149]
  rw [show 1788 = 1776+12 by decide, table_add, show 912+1776 = 2688 by decide, block148]
  rw [show 1776 = 1764+12 by decide, table_add, show 912+1764 = 2676 by decide, block147]
  rw [show 1764 = 1752+12 by decide, table_add, show 912+1752 = 2664 by decide, block146]
  rw [show 1752 = 1740+12 by decide, table_add, show 912+1740 = 2652 by decide, block145]
  rw [show 1740 = 1728+12 by decide, table_add, show 912+1728 = 2640 by decide, block144]
  rw [show 1728 = 1716+12 by decide, table_add, show 912+1716 = 2628 by decide, block143]
  rw [show 1716 = 1704+12 by decide, table_add, show 912+1704 = 2616 by decide, block142]
  rw [show 1704 = 1692+12 by decide, table_add, show 912+1692 = 2604 by decide, block141]
  rw [show 1692 = 1680+12 by decide, table_add, show 912+1680 = 2592 by decide, block140]
  rw [show 1680 = 1668+12 by decide, table_add, show 912+1668 = 2580 by decide, block139]
  rw [show 1668 = 1656+12 by decide, table_add, show 912+1656 = 2568 by decide, block138]
  rw [show 1656 = 1644+12 by decide, table_add, show 912+1644 = 2556 by decide, block137]
  rw [show 1644 = 1632+12 by decide, table_add, show 912+1632 = 2544 by decide, block136]
  rw [show 1632 = 1620+12 by decide, table_add, show 912+1620 = 2532 by decide, block135]
  rw [show 1620 = 1608+12 by decide, table_add, show 912+1608 = 2520 by decide, block134]
  rw [show 1608 = 1596+12 by decide, table_add, show 912+1596 = 2508 by decide, block133]
  rw [show 1596 = 1584+12 by decide, table_add, show 912+1584 = 2496 by decide, block132]
  rw [show 1584 = 1572+12 by decide, table_add, show 912+1572 = 2484 by decide, block131]
  rw [show 1572 = 1560+12 by decide, table_add, show 912+1560 = 2472 by decide, block130]
  rw [show 1560 = 1548+12 by decide, table_add, show 912+1548 = 2460 by decide, block129]
  rw [show 1548 = 1536+12 by decide, table_add, show 912+1536 = 2448 by decide, block128]
  rw [sumStep3]

theorem sumStep5 : table 2289 = 394700270778 := by
  rw [show 2289 = 2280+9 by decide, table_add, show 912+2280 = 3192 by decide, block190]
  rw [show 2280 = 2268+12 by decide, table_add, show 912+2268 = 3180 by decide, block189]
  rw [show 2268 = 2256+12 by decide, table_add, show 912+2256 = 3168 by decide, block188]
  rw [show 2256 = 2244+12 by decide, table_add, show 912+2244 = 3156 by decide, block187]
  rw [show 2244 = 2232+12 by decide, table_add, show 912+2232 = 3144 by decide, block186]
  rw [show 2232 = 2220+12 by decide, table_add, show 912+2220 = 3132 by decide, block185]
  rw [show 2220 = 2208+12 by decide, table_add, show 912+2208 = 3120 by decide, block184]
  rw [show 2208 = 2196+12 by decide, table_add, show 912+2196 = 3108 by decide, block183]
  rw [show 2196 = 2184+12 by decide, table_add, show 912+2184 = 3096 by decide, block182]
  rw [show 2184 = 2172+12 by decide, table_add, show 912+2172 = 3084 by decide, block181]
  rw [show 2172 = 2160+12 by decide, table_add, show 912+2160 = 3072 by decide, block180]
  rw [show 2160 = 2148+12 by decide, table_add, show 912+2148 = 3060 by decide, block179]
  rw [show 2148 = 2136+12 by decide, table_add, show 912+2136 = 3048 by decide, block178]
  rw [show 2136 = 2124+12 by decide, table_add, show 912+2124 = 3036 by decide, block177]
  rw [show 2124 = 2112+12 by decide, table_add, show 912+2112 = 3024 by decide, block176]
  rw [show 2112 = 2100+12 by decide, table_add, show 912+2100 = 3012 by decide, block175]
  rw [show 2100 = 2088+12 by decide, table_add, show 912+2088 = 3000 by decide, block174]
  rw [show 2088 = 2076+12 by decide, table_add, show 912+2076 = 2988 by decide, block173]
  rw [show 2076 = 2064+12 by decide, table_add, show 912+2064 = 2976 by decide, block172]
  rw [show 2064 = 2052+12 by decide, table_add, show 912+2052 = 2964 by decide, block171]
  rw [show 2052 = 2040+12 by decide, table_add, show 912+2040 = 2952 by decide, block170]
  rw [show 2040 = 2028+12 by decide, table_add, show 912+2028 = 2940 by decide, block169]
  rw [show 2028 = 2016+12 by decide, table_add, show 912+2016 = 2928 by decide, block168]
  rw [show 2016 = 2004+12 by decide, table_add, show 912+2004 = 2916 by decide, block167]
  rw [show 2004 = 1992+12 by decide, table_add, show 912+1992 = 2904 by decide, block166]
  rw [show 1992 = 1980+12 by decide, table_add, show 912+1980 = 2892 by decide, block165]
  rw [show 1980 = 1968+12 by decide, table_add, show 912+1968 = 2880 by decide, block164]
  rw [show 1968 = 1956+12 by decide, table_add, show 912+1956 = 2868 by decide, block163]
  rw [show 1956 = 1944+12 by decide, table_add, show 912+1944 = 2856 by decide, block162]
  rw [show 1944 = 1932+12 by decide, table_add, show 912+1932 = 2844 by decide, block161]
  rw [show 1932 = 1920+12 by decide, table_add, show 912+1920 = 2832 by decide, block160]
  rw [sumStep4]

theorem table_exact : table 2289 = 394700270778 := sumStep5

end ChenNovaGrid
#print axioms ChenNovaGrid.table_exact
