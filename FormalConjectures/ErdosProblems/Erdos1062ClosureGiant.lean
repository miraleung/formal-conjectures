/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module
public import FormalConjecturesUtil
public import FormalConjectures.ErdosProblems.Erdos1062ClosureChunk
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG0_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG0_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG0_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG0_c3
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG0_c4
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG0_c5
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG0_c6
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG0_c7
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG0_c8
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG1_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG1_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG1_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG1_c3
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG1_c4
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG1_c5
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG1_c6
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG2_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG2_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG2_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG2_c3
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG2_c4
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG2_c5
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG2_c6
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG3_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG3_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG3_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG4_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG4_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG4_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG4_c3
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG4_c4
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG4_c5
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG4_c6
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG5_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG5_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG5_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG6_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG6_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG6_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG6_c3
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG6_c4
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG6_c5
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG6_c6
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG7_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG7_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG7_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG8_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG8_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG8_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG8_c3
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG8_c4
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG9_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG9_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG9_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG10_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG10_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG10_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG10_c3
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG11_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG11_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG11_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG11_c3
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG12_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG12_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG13_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG13_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG13_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG13_c3
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG14_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG14_c1
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG14_c2
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG14_c3
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG15_c0
public import FormalConjectures.ErdosProblems.Erdos1062ClosureG15_c1

/-!
# Erdős Problem 1062 — Giant Closure Cells Assembly
-/

set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false

@[expose] public section

namespace Erdos1062Closure

def giantPairs : List (Nat × Nat) := [
  (40, 35), (39, 35), (40, 34), (40, 38), (40, 32), (40, 31), (40, 33), (39, 37),
  (39, 38), (40, 36), (41, 34), (41, 32), (39, 36), (41, 35), (41, 33), (41, 31)
]

private def giantSpecs_0 : List ChunkSpec := [
  (0, 19, 11212, giantData_0_0, giantMyE_0_0, giantNextE_0_0),
  (19, 11, 10180, giantData_0_1, giantMyE_0_1, giantNextE_0_1),
  (30, 5, 8536, giantData_0_2, giantMyE_0_2, giantNextE_0_2),
  (35, 3, 6886, giantData_0_3, giantMyE_0_3, giantNextE_0_3),
  (38, 3, 11490, giantData_0_4, giantMyE_0_4, giantNextE_0_4),
  (41, 3, 11490, giantData_0_5, giantMyE_0_5, giantNextE_0_5),
  (44, 4, 11495, giantData_0_6, giantMyE_0_6, giantNextE_0_6),
  (48, 11, 9266, giantData_0_7, giantMyE_0_7, giantNextE_0_7),
  (59, 5, 6276, giantData_0_8, giantMyE_0_8, giantNextE_0_8)
]

private theorem giantLen_0_ok : expandLenOk 40 35 6 64 = true := by
  decide +kernel

private theorem giantCont_0_ok :
    slicesChainOk 0 64 none
      (giantSpecs_0.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_0_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices 40 35 6 64 giantSpecs_0
    giantLen_0_ok giantCont_0_ok ?_
  intro sp hsp
  simp only [giantSpecs_0, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_0_0_ok
  · exact giantChunk_0_1_ok
  · exact giantChunk_0_2_ok
  · exact giantChunk_0_3_ok
  · exact giantChunk_0_4_ok
  · exact giantChunk_0_5_ok
  · exact giantChunk_0_6_ok
  · exact giantChunk_0_7_ok
  · exact giantChunk_0_8_ok

private def giantSpecs_1 : List ChunkSpec := [
  (0, 11, 10908, giantData_1_0, giantMyE_1_0, giantNextE_1_0),
  (11, 6, 7692, giantData_1_1, giantMyE_1_1, giantNextE_1_1),
  (17, 2, 8653, giantData_1_2, giantMyE_1_2, giantNextE_1_2),
  (19, 2, 8653, giantData_1_3, giantMyE_1_3, giantNextE_1_3),
  (21, 2, 8653, giantData_1_4, giantMyE_1_4, giantNextE_1_4),
  (23, 4, 11174, giantData_1_5, giantMyE_1_5, giantNextE_1_5),
  (27, 5, 7650, giantData_1_6, giantMyE_1_6, giantNextE_1_6)
]

private theorem giantLen_1_ok : expandLenOk 39 35 6 32 = true := by
  decide +kernel

private theorem giantCont_1_ok :
    slicesChainOk 0 32 none
      (giantSpecs_1.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_1_ok :
    ∃ ts, checkDfs false (listGetD xBps 39 (0, 1)) (listGetD xBps (39 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 39 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices 39 35 6 32 giantSpecs_1
    giantLen_1_ok giantCont_1_ok ?_
  intro sp hsp
  simp only [giantSpecs_1, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_1_0_ok
  · exact giantChunk_1_1_ok
  · exact giantChunk_1_2_ok
  · exact giantChunk_1_3_ok
  · exact giantChunk_1_4_ok
  · exact giantChunk_1_5_ok
  · exact giantChunk_1_6_ok

private def giantSpecs_2 : List ChunkSpec := [
  (0, 27, 9966, giantData_2_0, giantMyE_2_0, giantNextE_2_0),
  (27, 8, 4901, giantData_2_1, giantMyE_2_1, giantNextE_2_1),
  (35, 4, 6927, giantData_2_2, giantMyE_2_2, giantNextE_2_2),
  (39, 4, 6927, giantData_2_3, giantMyE_2_3, giantNextE_2_3),
  (43, 4, 6927, giantData_2_4, giantMyE_2_4, giantNextE_2_4),
  (47, 8, 9325, giantData_2_5, giantMyE_2_5, giantNextE_2_5),
  (55, 9, 7274, giantData_2_6, giantMyE_2_6, giantNextE_2_6)
]

private theorem giantLen_2_ok : expandLenOk 40 34 6 64 = true := by
  decide +kernel

private theorem giantCont_2_ok :
    slicesChainOk 0 64 none
      (giantSpecs_2.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_2_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices 40 34 6 64 giantSpecs_2
    giantLen_2_ok giantCont_2_ok ?_
  intro sp hsp
  simp only [giantSpecs_2, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_2_0_ok
  · exact giantChunk_2_1_ok
  · exact giantChunk_2_2_ok
  · exact giantChunk_2_3_ok
  · exact giantChunk_2_4_ok
  · exact giantChunk_2_5_ok
  · exact giantChunk_2_6_ok

private def giantSpecs_3 : List ChunkSpec := [
  (0, 7, 8628, giantData_3_0, giantMyE_3_0, giantNextE_3_0),
  (7, 8, 9835, giantData_3_1, giantMyE_3_1, giantNextE_3_1),
  (15, 1, 3263, giantData_3_2, giantMyE_3_2, giantNextE_3_2)
]

private theorem giantLen_3_ok : expandLenOk 40 38 6 16 = true := by
  decide +kernel

private theorem giantCont_3_ok :
    slicesChainOk 0 16 none
      (giantSpecs_3.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_3_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 38 (0, 1)) (listGetD yBps (38 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 38 []) ts = true := by
  refine exists_checkDfs_of_slices 40 38 6 16 giantSpecs_3
    giantLen_3_ok giantCont_3_ok ?_
  intro sp hsp
  simp only [giantSpecs_3, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · exact giantChunk_3_0_ok
  · exact giantChunk_3_1_ok
  · exact giantChunk_3_2_ok

private def giantSpecs_4 : List ChunkSpec := [
  (0, 13, 9411, giantData_4_0, giantMyE_4_0, giantNextE_4_0),
  (13, 4, 4775, giantData_4_1, giantMyE_4_1, giantNextE_4_1),
  (17, 2, 6831, giantData_4_2, giantMyE_4_2, giantNextE_4_2),
  (19, 2, 6831, giantData_4_3, giantMyE_4_3, giantNextE_4_3),
  (21, 2, 6831, giantData_4_4, giantMyE_4_4, giantNextE_4_4),
  (23, 4, 9211, giantData_4_5, giantMyE_4_5, giantNextE_4_5),
  (27, 5, 7163, giantData_4_6, giantMyE_4_6, giantNextE_4_6)
]

private theorem giantLen_4_ok : expandLenOk 40 32 6 32 = true := by
  decide +kernel

private theorem giantCont_4_ok :
    slicesChainOk 0 32 none
      (giantSpecs_4.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_4_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices 40 32 6 32 giantSpecs_4
    giantLen_4_ok giantCont_4_ok ?_
  intro sp hsp
  simp only [giantSpecs_4, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_4_0_ok
  · exact giantChunk_4_1_ok
  · exact giantChunk_4_2_ok
  · exact giantChunk_4_3_ok
  · exact giantChunk_4_4_ok
  · exact giantChunk_4_5_ok
  · exact giantChunk_4_6_ok

private def giantSpecs_5 : List ChunkSpec := [
  (0, 19, 9540, giantData_5_0, giantMyE_5_0, giantNextE_5_0),
  (19, 6, 11176, giantData_5_1, giantMyE_5_1, giantNextE_5_1),
  (25, 7, 3663, giantData_5_2, giantMyE_5_2, giantNextE_5_2)
]

private theorem giantLen_5_ok : expandLenOk 40 31 6 32 = true := by
  decide +kernel

private theorem giantCont_5_ok :
    slicesChainOk 0 32 none
      (giantSpecs_5.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_5_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices 40 31 6 32 giantSpecs_5
    giantLen_5_ok giantCont_5_ok ?_
  intro sp hsp
  simp only [giantSpecs_5, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · exact giantChunk_5_0_ok
  · exact giantChunk_5_1_ok
  · exact giantChunk_5_2_ok

private def giantSpecs_6 : List ChunkSpec := [
  (0, 13, 9407, giantData_6_0, giantMyE_6_0, giantNextE_6_0),
  (13, 4, 4771, giantData_6_1, giantMyE_6_1, giantNextE_6_1),
  (17, 2, 6823, giantData_6_2, giantMyE_6_2, giantNextE_6_2),
  (19, 2, 6823, giantData_6_3, giantMyE_6_3, giantNextE_6_3),
  (21, 2, 6823, giantData_6_4, giantMyE_6_4, giantNextE_6_4),
  (23, 4, 9201, giantData_6_5, giantMyE_6_5, giantNextE_6_5),
  (27, 5, 7157, giantData_6_6, giantMyE_6_6, giantNextE_6_6)
]

private theorem giantLen_6_ok : expandLenOk 40 33 6 32 = true := by
  decide +kernel

private theorem giantCont_6_ok :
    slicesChainOk 0 32 none
      (giantSpecs_6.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_6_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices 40 33 6 32 giantSpecs_6
    giantLen_6_ok giantCont_6_ok ?_
  intro sp hsp
  simp only [giantSpecs_6, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_6_0_ok
  · exact giantChunk_6_1_ok
  · exact giantChunk_6_2_ok
  · exact giantChunk_6_3_ok
  · exact giantChunk_6_4_ok
  · exact giantChunk_6_5_ok
  · exact giantChunk_6_6_ok

private def giantSpecs_7 : List ChunkSpec := [
  (0, 7, 9734, giantData_7_0, giantMyE_7_0, giantNextE_7_0),
  (7, 6, 10885, giantData_7_1, giantMyE_7_1, giantNextE_7_1),
  (13, 3, 5529, giantData_7_2, giantMyE_7_2, giantNextE_7_2)
]

private theorem giantLen_7_ok : expandLenOk 39 37 6 16 = true := by
  decide +kernel

private theorem giantCont_7_ok :
    slicesChainOk 0 16 none
      (giantSpecs_7.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_7_ok :
    ∃ ts, checkDfs false (listGetD xBps 39 (0, 1)) (listGetD xBps (39 + 1) (0, 1))
      (listGetD yBps 37 (0, 1)) (listGetD yBps (37 + 1) (0, 1))
      (listGetD xInfos 39 []) (listGetD yInfos 37 []) ts = true := by
  refine exists_checkDfs_of_slices 39 37 6 16 giantSpecs_7
    giantLen_7_ok giantCont_7_ok ?_
  intro sp hsp
  simp only [giantSpecs_7, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · exact giantChunk_7_0_ok
  · exact giantChunk_7_1_ok
  · exact giantChunk_7_2_ok

private def giantSpecs_8 : List ChunkSpec := [
  (0, 3, 3409, giantData_8_0, giantMyE_8_0, giantNextE_8_0),
  (3, 2, 9190, giantData_8_1, giantMyE_8_1, giantNextE_8_1),
  (5, 4, 11030, giantData_8_2, giantMyE_8_2, giantNextE_8_2),
  (9, 4, 9305, giantData_8_3, giantMyE_8_3, giantNextE_8_3),
  (13, 3, 9199, giantData_8_4, giantMyE_8_4, giantNextE_8_4)
]

private theorem giantLen_8_ok : expandLenOk 39 38 6 16 = true := by
  decide +kernel

private theorem giantCont_8_ok :
    slicesChainOk 0 16 none
      (giantSpecs_8.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_8_ok :
    ∃ ts, checkDfs false (listGetD xBps 39 (0, 1)) (listGetD xBps (39 + 1) (0, 1))
      (listGetD yBps 38 (0, 1)) (listGetD yBps (38 + 1) (0, 1))
      (listGetD xInfos 39 []) (listGetD yInfos 38 []) ts = true := by
  refine exists_checkDfs_of_slices 39 38 6 16 giantSpecs_8
    giantLen_8_ok giantCont_8_ok ?_
  intro sp hsp
  simp only [giantSpecs_8, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · exact giantChunk_8_0_ok
  · exact giantChunk_8_1_ok
  · exact giantChunk_8_2_ok
  · exact giantChunk_8_3_ok
  · exact giantChunk_8_4_ok

private def giantSpecs_9 : List ChunkSpec := [
  (0, 18, 9733, giantData_9_0, giantMyE_9_0, giantNextE_9_0),
  (18, 8, 9637, giantData_9_1, giantMyE_9_1, giantNextE_9_1),
  (26, 6, 9619, giantData_9_2, giantMyE_9_2, giantNextE_9_2)
]

private theorem giantLen_9_ok : expandLenOk 40 36 6 32 = true := by
  decide +kernel

private theorem giantCont_9_ok :
    slicesChainOk 0 32 none
      (giantSpecs_9.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_9_ok :
    ∃ ts, checkDfs false (listGetD xBps 40 (0, 1)) (listGetD xBps (40 + 1) (0, 1))
      (listGetD yBps 36 (0, 1)) (listGetD yBps (36 + 1) (0, 1))
      (listGetD xInfos 40 []) (listGetD yInfos 36 []) ts = true := by
  refine exists_checkDfs_of_slices 40 36 6 32 giantSpecs_9
    giantLen_9_ok giantCont_9_ok ?_
  intro sp hsp
  simp only [giantSpecs_9, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · exact giantChunk_9_0_ok
  · exact giantChunk_9_1_ok
  · exact giantChunk_9_2_ok

private def giantSpecs_10 : List ChunkSpec := [
  (0, 17, 9521, giantData_10_0, giantMyE_10_0, giantNextE_10_0),
  (17, 4, 7799, giantData_10_1, giantMyE_10_1, giantNextE_10_1),
  (21, 8, 10725, giantData_10_2, giantMyE_10_2, giantNextE_10_2),
  (29, 3, 2737, giantData_10_3, giantMyE_10_3, giantNextE_10_3)
]

private theorem giantLen_10_ok : expandLenOk 41 34 6 32 = true := by
  decide +kernel

private theorem giantCont_10_ok :
    slicesChainOk 0 32 none
      (giantSpecs_10.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_10_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 34 (0, 1)) (listGetD yBps (34 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 34 []) ts = true := by
  refine exists_checkDfs_of_slices 41 34 6 32 giantSpecs_10
    giantLen_10_ok giantCont_10_ok ?_
  intro sp hsp
  simp only [giantSpecs_10, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact giantChunk_10_0_ok
  · exact giantChunk_10_1_ok
  · exact giantChunk_10_2_ok
  · exact giantChunk_10_3_ok

private def giantSpecs_11 : List ChunkSpec := [
  (0, 17, 9421, giantData_11_0, giantMyE_11_0, giantNextE_11_0),
  (17, 4, 7781, giantData_11_1, giantMyE_11_1, giantNextE_11_1),
  (21, 8, 10683, giantData_11_2, giantMyE_11_2, giantNextE_11_2),
  (29, 3, 2713, giantData_11_3, giantMyE_11_3, giantNextE_11_3)
]

private theorem giantLen_11_ok : expandLenOk 41 32 6 32 = true := by
  decide +kernel

private theorem giantCont_11_ok :
    slicesChainOk 0 32 none
      (giantSpecs_11.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_11_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 32 (0, 1)) (listGetD yBps (32 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 32 []) ts = true := by
  refine exists_checkDfs_of_slices 41 32 6 32 giantSpecs_11
    giantLen_11_ok giantCont_11_ok ?_
  intro sp hsp
  simp only [giantSpecs_11, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact giantChunk_11_0_ok
  · exact giantChunk_11_1_ok
  · exact giantChunk_11_2_ok
  · exact giantChunk_11_3_ok

private def giantSpecs_12 : List ChunkSpec := [
  (0, 11, 10653, giantData_12_0, giantMyE_12_0, giantNextE_12_0),
  (11, 5, 7977, giantData_12_1, giantMyE_12_1, giantNextE_12_1)
]

private theorem giantLen_12_ok : expandLenOk 39 36 6 16 = true := by
  decide +kernel

private theorem giantCont_12_ok :
    slicesChainOk 0 16 none
      (giantSpecs_12.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_12_ok :
    ∃ ts, checkDfs false (listGetD xBps 39 (0, 1)) (listGetD xBps (39 + 1) (0, 1))
      (listGetD yBps 36 (0, 1)) (listGetD yBps (36 + 1) (0, 1))
      (listGetD xInfos 39 []) (listGetD yInfos 36 []) ts = true := by
  refine exists_checkDfs_of_slices 39 36 6 16 giantSpecs_12
    giantLen_12_ok giantCont_12_ok ?_
  intro sp hsp
  simp only [giantSpecs_12, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact giantChunk_12_0_ok
  · exact giantChunk_12_1_ok

private def giantSpecs_13 : List ChunkSpec := [
  (0, 17, 9521, giantData_13_0, giantMyE_13_0, giantNextE_13_0),
  (17, 4, 7799, giantData_13_1, giantMyE_13_1, giantNextE_13_1),
  (21, 8, 10725, giantData_13_2, giantMyE_13_2, giantNextE_13_2),
  (29, 3, 2737, giantData_13_3, giantMyE_13_3, giantNextE_13_3)
]

private theorem giantLen_13_ok : expandLenOk 41 35 6 32 = true := by
  decide +kernel

private theorem giantCont_13_ok :
    slicesChainOk 0 32 none
      (giantSpecs_13.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_13_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 35 (0, 1)) (listGetD yBps (35 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 35 []) ts = true := by
  refine exists_checkDfs_of_slices 41 35 6 32 giantSpecs_13
    giantLen_13_ok giantCont_13_ok ?_
  intro sp hsp
  simp only [giantSpecs_13, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact giantChunk_13_0_ok
  · exact giantChunk_13_1_ok
  · exact giantChunk_13_2_ok
  · exact giantChunk_13_3_ok

private def giantSpecs_14 : List ChunkSpec := [
  (0, 17, 9417, giantData_14_0, giantMyE_14_0, giantNextE_14_0),
  (17, 4, 7773, giantData_14_1, giantMyE_14_1, giantNextE_14_1),
  (21, 8, 10673, giantData_14_2, giantMyE_14_2, giantNextE_14_2),
  (29, 3, 2711, giantData_14_3, giantMyE_14_3, giantNextE_14_3)
]

private theorem giantLen_14_ok : expandLenOk 41 33 6 32 = true := by
  decide +kernel

private theorem giantCont_14_ok :
    slicesChainOk 0 32 none
      (giantSpecs_14.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_14_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 33 (0, 1)) (listGetD yBps (33 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 33 []) ts = true := by
  refine exists_checkDfs_of_slices 41 33 6 32 giantSpecs_14
    giantLen_14_ok giantCont_14_ok ?_
  intro sp hsp
  simp only [giantSpecs_14, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact giantChunk_14_0_ok
  · exact giantChunk_14_1_ok
  · exact giantChunk_14_2_ok
  · exact giantChunk_14_3_ok

private def giantSpecs_15 : List ChunkSpec := [
  (0, 21, 11068, giantData_15_0, giantMyE_15_0, giantNextE_15_0),
  (21, 11, 8064, giantData_15_1, giantMyE_15_1, giantNextE_15_1)
]

private theorem giantLen_15_ok : expandLenOk 41 31 6 32 = true := by
  decide +kernel

private theorem giantCont_15_ok :
    slicesChainOk 0 32 none
      (giantSpecs_15.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true := by
  decide +kernel

theorem giantCell_15_ok :
    ∃ ts, checkDfs false (listGetD xBps 41 (0, 1)) (listGetD xBps (41 + 1) (0, 1))
      (listGetD yBps 31 (0, 1)) (listGetD yBps (31 + 1) (0, 1))
      (listGetD xInfos 41 []) (listGetD yInfos 31 []) ts = true := by
  refine exists_checkDfs_of_slices 41 31 6 32 giantSpecs_15
    giantLen_15_ok giantCont_15_ok ?_
  intro sp hsp
  simp only [giantSpecs_15, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact giantChunk_15_0_ok
  · exact giantChunk_15_1_ok

theorem giantCells_ok : ∀ p ∈ giantPairs,
    ∃ ts, checkDfs false (listGetD xBps p.1 (0, 1)) (listGetD xBps (p.1 + 1) (0, 1))
      (listGetD yBps p.2 (0, 1)) (listGetD yBps (p.2 + 1) (0, 1))
      (listGetD xInfos p.1 []) (listGetD yInfos p.2 []) ts = true := by
  intro p hp
  simp only [giantPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact giantCell_0_ok
  · exact giantCell_1_ok
  · exact giantCell_2_ok
  · exact giantCell_3_ok
  · exact giantCell_4_ok
  · exact giantCell_5_ok
  · exact giantCell_6_ok
  · exact giantCell_7_ok
  · exact giantCell_8_ok
  · exact giantCell_9_ok
  · exact giantCell_10_ok
  · exact giantCell_11_ok
  · exact giantCell_12_ok
  · exact giantCell_13_ok
  · exact giantCell_14_ok
  · exact giantCell_15_ok

end Erdos1062Closure
