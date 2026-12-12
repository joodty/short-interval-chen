/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenDecQuadFineTablePrefix

namespace ChenDecQuadFine
open Finset Real

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem block40 : (∑ i ∈ range 12, row (1560+i)) = 2768083662 := by decide +kernel
theorem block41 : (∑ i ∈ range 12, row (1572+i)) = 2740608807 := by decide +kernel
theorem block42 : (∑ i ∈ range 12, row (1584+i)) = 2713505420 := by decide +kernel
theorem block43 : (∑ i ∈ range 12, row (1596+i)) = 2686764861 := by decide +kernel
theorem block44 : (∑ i ∈ range 12, row (1608+i)) = 2660378758 := by decide +kernel
theorem block45 : (∑ i ∈ range 12, row (1620+i)) = 2634338899 := by decide +kernel
theorem block46 : (∑ i ∈ range 12, row (1632+i)) = 2608637443 := by decide +kernel
theorem block47 : (∑ i ∈ range 12, row (1644+i)) = 2583266618 := by decide +kernel
theorem block48 : (∑ i ∈ range 12, row (1656+i)) = 2558219047 := by decide +kernel
theorem block49 : (∑ i ∈ range 12, row (1668+i)) = 2533487404 := by decide +kernel
theorem block50 : (∑ i ∈ range 12, row (1680+i)) = 2509064627 := by decide +kernel
theorem block51 : (∑ i ∈ range 12, row (1692+i)) = 2484943829 := by decide +kernel
theorem block52 : (∑ i ∈ range 12, row (1704+i)) = 2461118565 := by decide +kernel
theorem block53 : (∑ i ∈ range 12, row (1716+i)) = 2437581964 := by decide +kernel
theorem block54 : (∑ i ∈ range 12, row (1728+i)) = 2414328034 := by decide +kernel
theorem block55 : (∑ i ∈ range 12, row (1740+i)) = 2391350433 := by decide +kernel
theorem block56 : (∑ i ∈ range 12, row (1752+i)) = 2368643349 := by decide +kernel
theorem block57 : (∑ i ∈ range 12, row (1764+i)) = 2346200921 := by decide +kernel
theorem block58 : (∑ i ∈ range 12, row (1776+i)) = 2324017398 := by decide +kernel
theorem block59 : (∑ i ∈ range 12, row (1788+i)) = 2302087322 := by decide +kernel
theorem block60 : (∑ i ∈ range 12, row (1800+i)) = 2280405373 := by decide +kernel
theorem block61 : (∑ i ∈ range 12, row (1812+i)) = 2258966295 := by decide +kernel
theorem block62 : (∑ i ∈ range 12, row (1824+i)) = 2237765059 := by decide +kernel
theorem block63 : (∑ i ∈ range 12, row (1836+i)) = 2216796459 := by decide +kernel
theorem block64 : (∑ i ∈ range 12, row (1848+i)) = 2196055807 := by decide +kernel
theorem block65 : (∑ i ∈ range 12, row (1860+i)) = 2175538538 := by decide +kernel
theorem block66 : (∑ i ∈ range 12, row (1872+i)) = 2155239895 := by decide +kernel
theorem block67 : (∑ i ∈ range 12, row (1884+i)) = 2135155382 := by decide +kernel
theorem block68 : (∑ i ∈ range 12, row (1896+i)) = 2115280647 := by decide +kernel
theorem block69 : (∑ i ∈ range 12, row (1908+i)) = 2095611428 := by decide +kernel
theorem block70 : (∑ i ∈ range 12, row (1920+i)) = 2076143584 := by decide +kernel
theorem block71 : (∑ i ∈ range 12, row (1932+i)) = 2056872965 := by decide +kernel
theorem block72 : (∑ i ∈ range 12, row (1944+i)) = 2037795798 := by decide +kernel
theorem block73 : (∑ i ∈ range 12, row (1956+i)) = 2018907991 := by decide +kernel
theorem block74 : (∑ i ∈ range 12, row (1968+i)) = 2000205771 := by decide +kernel
theorem block75 : (∑ i ∈ range 12, row (1980+i)) = 1981685612 := by decide +kernel
theorem block76 : (∑ i ∈ range 12, row (1992+i)) = 1963343819 := by decide +kernel
theorem block77 : (∑ i ∈ range 12, row (2004+i)) = 1945176915 := by decide +kernel
theorem block78 : (∑ i ∈ range 12, row (2016+i)) = 1927181361 := by decide +kernel
theorem block79 : (∑ i ∈ range 12, row (2028+i)) = 1909353884 := by decide +kernel
theorem block80 : (∑ i ∈ range 12, row (2040+i)) = 1891691097 := by decide +kernel
theorem block81 : (∑ i ∈ range 12, row (2052+i)) = 1874189823 := by decide +kernel
theorem block82 : (∑ i ∈ range 12, row (2064+i)) = 1856846938 := by decide +kernel
theorem block83 : (∑ i ∈ range 12, row (2076+i)) = 1839659410 := by decide +kernel
theorem block84 : (∑ i ∈ range 12, row (2088+i)) = 1822624177 := by decide +kernel
theorem block85 : (∑ i ∈ range 12, row (2100+i)) = 1805738307 := by decide +kernel
theorem block86 : (∑ i ∈ range 12, row (2112+i)) = 1788998868 := by decide +kernel
theorem block87 : (∑ i ∈ range 12, row (2124+i)) = 1772403224 := by decide +kernel
theorem block88 : (∑ i ∈ range 12, row (2136+i)) = 1755948376 := by decide +kernel
theorem block89 : (∑ i ∈ range 12, row (2148+i)) = 1739631713 := by decide +kernel

theorem table_middle : table 1080 = 249429360548 := by
  rw [show 1080 = 1068+12 by decide, table_add, show 1080+1068 = 2148 by decide, block89]
  rw [show 1068 = 1056+12 by decide, table_add, show 1080+1056 = 2136 by decide, block88]
  rw [show 1056 = 1044+12 by decide, table_add, show 1080+1044 = 2124 by decide, block87]
  rw [show 1044 = 1032+12 by decide, table_add, show 1080+1032 = 2112 by decide, block86]
  rw [show 1032 = 1020+12 by decide, table_add, show 1080+1020 = 2100 by decide, block85]
  rw [show 1020 = 1008+12 by decide, table_add, show 1080+1008 = 2088 by decide, block84]
  rw [show 1008 = 996+12 by decide, table_add, show 1080+996 = 2076 by decide, block83]
  rw [show 996 = 984+12 by decide, table_add, show 1080+984 = 2064 by decide, block82]
  rw [show 984 = 972+12 by decide, table_add, show 1080+972 = 2052 by decide, block81]
  rw [show 972 = 960+12 by decide, table_add, show 1080+960 = 2040 by decide, block80]
  rw [show 960 = 948+12 by decide, table_add, show 1080+948 = 2028 by decide, block79]
  rw [show 948 = 936+12 by decide, table_add, show 1080+936 = 2016 by decide, block78]
  rw [show 936 = 924+12 by decide, table_add, show 1080+924 = 2004 by decide, block77]
  rw [show 924 = 912+12 by decide, table_add, show 1080+912 = 1992 by decide, block76]
  rw [show 912 = 900+12 by decide, table_add, show 1080+900 = 1980 by decide, block75]
  rw [show 900 = 888+12 by decide, table_add, show 1080+888 = 1968 by decide, block74]
  rw [show 888 = 876+12 by decide, table_add, show 1080+876 = 1956 by decide, block73]
  rw [show 876 = 864+12 by decide, table_add, show 1080+864 = 1944 by decide, block72]
  rw [show 864 = 852+12 by decide, table_add, show 1080+852 = 1932 by decide, block71]
  rw [show 852 = 840+12 by decide, table_add, show 1080+840 = 1920 by decide, block70]
  rw [show 840 = 828+12 by decide, table_add, show 1080+828 = 1908 by decide, block69]
  rw [show 828 = 816+12 by decide, table_add, show 1080+816 = 1896 by decide, block68]
  rw [show 816 = 804+12 by decide, table_add, show 1080+804 = 1884 by decide, block67]
  rw [show 804 = 792+12 by decide, table_add, show 1080+792 = 1872 by decide, block66]
  rw [show 792 = 780+12 by decide, table_add, show 1080+780 = 1860 by decide, block65]
  rw [show 780 = 768+12 by decide, table_add, show 1080+768 = 1848 by decide, block64]
  rw [show 768 = 756+12 by decide, table_add, show 1080+756 = 1836 by decide, block63]
  rw [show 756 = 744+12 by decide, table_add, show 1080+744 = 1824 by decide, block62]
  rw [show 744 = 732+12 by decide, table_add, show 1080+732 = 1812 by decide, block61]
  rw [show 732 = 720+12 by decide, table_add, show 1080+720 = 1800 by decide, block60]
  rw [show 720 = 708+12 by decide, table_add, show 1080+708 = 1788 by decide, block59]
  rw [show 708 = 696+12 by decide, table_add, show 1080+696 = 1776 by decide, block58]
  rw [show 696 = 684+12 by decide, table_add, show 1080+684 = 1764 by decide, block57]
  rw [show 684 = 672+12 by decide, table_add, show 1080+672 = 1752 by decide, block56]
  rw [show 672 = 660+12 by decide, table_add, show 1080+660 = 1740 by decide, block55]
  rw [show 660 = 648+12 by decide, table_add, show 1080+648 = 1728 by decide, block54]
  rw [show 648 = 636+12 by decide, table_add, show 1080+636 = 1716 by decide, block53]
  rw [show 636 = 624+12 by decide, table_add, show 1080+624 = 1704 by decide, block52]
  rw [show 624 = 612+12 by decide, table_add, show 1080+612 = 1692 by decide, block51]
  rw [show 612 = 600+12 by decide, table_add, show 1080+600 = 1680 by decide, block50]
  rw [show 600 = 588+12 by decide, table_add, show 1080+588 = 1668 by decide, block49]
  rw [show 588 = 576+12 by decide, table_add, show 1080+576 = 1656 by decide, block48]
  rw [show 576 = 564+12 by decide, table_add, show 1080+564 = 1644 by decide, block47]
  rw [show 564 = 552+12 by decide, table_add, show 1080+552 = 1632 by decide, block46]
  rw [show 552 = 540+12 by decide, table_add, show 1080+540 = 1620 by decide, block45]
  rw [show 540 = 528+12 by decide, table_add, show 1080+528 = 1608 by decide, block44]
  rw [show 528 = 516+12 by decide, table_add, show 1080+516 = 1596 by decide, block43]
  rw [show 516 = 504+12 by decide, table_add, show 1080+504 = 1584 by decide, block42]
  rw [show 504 = 492+12 by decide, table_add, show 1080+492 = 1572 by decide, block41]
  rw [show 492 = 480+12 by decide, table_add, show 1080+480 = 1560 by decide, block40]
  rewrite [table_prefix]
  rfl

end ChenDecQuadFine
#print axioms ChenDecQuadFine.table_middle
