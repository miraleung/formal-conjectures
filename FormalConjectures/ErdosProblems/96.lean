/-
Copyright 2026 The Formal Conjectures Authors.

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
public import FormalConjectures.ErdosProblems.Ws52Seed
public import FormalConjectures.ErdosProblems.Ws52Perturb

/-!
# Erdős Problem 96

*Reference:* [erdosproblems.com/96](https://www.erdosproblems.com/96)
-/

@[expose] public section

open Filter
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos96
open Finset

/--
The set of all possible numbers of unit distances determined by the vertices of a convex
$n$-gon.
-/
noncomputable def convexUnitDistanceCounts (n : ℕ) : Set ℕ :=
  {unitDistNum points | (points : Finset ℝ²) (_ : points.card = n) (_ : ConvexIndep points)}

/--
This lemma confirms that the set of possible unit-distance counts is bounded above, which
ensures that taking the supremum (`sSup`) is a well-defined operation. The trivial upper bound is
the total number of pairs of points, $\binom{n}{2}$.
-/
@[category test, AMS 52]
theorem convexUnitDistanceCounts_bddAbove (n : ℕ) : BddAbove <| convexUnitDistanceCounts n := by
  use n.choose 2
  rintro _ ⟨points, rfl, _, rfl⟩
  exact unitDistNum_le_choose_two points

/--
The **maximum number of unit distances** determined by the vertices of a convex $n$-gon.
This function is often denoted as $U_c(n)$ in combinatorics.
-/
noncomputable def maxConvexUnitDistances (n : ℕ) : ℕ :=
  sSup (convexUnitDistanceCounts n)

/--
If $n$ points in $\mathbb{R}^2$ form a convex polygon then there are $O(n)$ many pairs which are
distance $1$ apart.

This conjecture is false: following Kruer, Kohlmeyer, and Price, for every integer $d \ge 2$
there exists a finite set of points $P \subset \mathbb{R}^2$ in strictly convex position with
$|P| \ge d$ and $u(P) \ge (d / 4) |P|$, refuting `maxConvexUnitDistances n = O(n)`.
-/
@[category research solved, AMS 52]
theorem erdos_96 :
    ¬ ((fun n => (maxConvexUnitDistances n : ℝ)) =O[atTop] fun n => (n : ℝ)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let d : ℕ := max 2 (max N₀ (Nat.ceil (4 * max C 0) + 1))
  have hd2 : 2 ≤ d := le_max_left _ _
  have hN₀d : N₀ ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdC : 4 * C < (d : ℝ) := by
    have h1 : Nat.ceil (4 * max C 0) + 1 ≤ d :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : (4 * max C 0 : ℝ) ≤ (Nat.ceil (4 * max C 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (4 * max C 0) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h1
    have h4 : C ≤ max C 0 := le_max_left _ _
    linarith
  obtain ⟨a, w, ha_ne, ha_lt, ha_inj, hw_unit, hdist, him, hH⟩ :=
    exists_seed_and_rotations d hd2
  obtain ⟨P, hConv, hCard, hUnit⟩ :=
    perturb_seed_to_convex_family mlLeft mlRight ml_hLR ml_hSimple a w
      ha_ne ha_lt ha_inj hw_unit hdist him hH
  have hrel := mlEdge_card_rel d hd2
  have hm_pos := mlEdge_card_pos d hd2
  have hge := mlVert_mul_pow_ge d hd2
  simp only [Fintype.card_eq_nat_card] at hCard hUnit hrel hm_pos hge
  set n : ℕ := P.card
  have hdn : d ≤ n := by
    rw [hCard]
    exact hge
  have hN₀n : N₀ ≤ n := le_trans hN₀d hdn
  have hmem : unitDistNum P ∈ convexUnitDistanceCounts n := ⟨P, rfl, hConv, rfl⟩
  have hle_max : unitDistNum P ≤ maxConvexUnitDistances n :=
    le_csSup (convexUnitDistanceCounts_bddAbove n) hmem
  have hpow : 2 * 2 ^ (Nat.card (MLEdge d) - 1) = 2 ^ Nat.card (MLEdge d) := by
    have h1 : Nat.card (MLEdge d) = (Nat.card (MLEdge d) - 1) + 1 :=
      (Nat.sub_add_cancel hm_pos).symm
    conv_rhs => rw [h1, pow_succ']
  have hmul_nat : d * n ≤ 4 * maxConvexUnitDistances n := by
    calc d * n
        = d * (Nat.card (MLVert d) * 2 ^ Nat.card (MLEdge d)) := by rw [hCard]
      _ = (d * Nat.card (MLVert d)) * 2 ^ Nat.card (MLEdge d) := by ring
      _ = (2 * Nat.card (MLEdge d)) * (2 * 2 ^ (Nat.card (MLEdge d) - 1)) := by
            rw [← hrel, hpow]
      _ = 4 * (Nat.card (MLEdge d) * 2 ^ (Nat.card (MLEdge d) - 1)) := by ring
      _ ≤ 4 * unitDistNum P := Nat.mul_le_mul_left 4 hUnit
      _ ≤ 4 * maxConvexUnitDistances n := Nat.mul_le_mul_left 4 hle_max
  have hmul_real : (d : ℝ) * (n : ℝ) ≤ 4 * (maxConvexUnitDistances n : ℝ) := by
    exact_mod_cast hmul_nat
  have hbigO_n := hN₀ n hN₀n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbigO_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by omega) hdn
    exact_mod_cast this
  nlinarith

end Erdos96
