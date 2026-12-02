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

/-!
# Erdős Problem 18

*Reference:*
* [erdosproblems.com/18](https://www.erdosproblems.com/18)
* [ErGr80] Erdős, P. and Graham, R. L. (1980). Old and New Problems and Results in Combinatorial Number
Theory. Monographies de L'Enseignement Mathématique, 28. Université de Genève. (See the
sections on Egyptian fractions or practical numbers).
* [Vo85] Vose, Michael D., Egyptian fractions. Bull. London Math. Soc. (1985), 21-24.
-/

namespace Erdos18

@[category API, AMS 11]
private def primorial (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p

@[category API, AMS 11]
private lemma primorial_pos (n : ℕ) : 0 < primorial n :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

@[category API, AMS 11]
private lemma primorial_mono {a b : ℕ} (h : a ≤ b) : primorial a ∣ primorial b := by
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans h⟩, hp.2⟩

@[category API, AMS 11]
private lemma choose_le_four_pow (m : ℕ) : (2 * m + 1).choose m ≤ 4 ^ m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have h2 : 2 * (2 * m + 1).choose m ≤ 2 ^ (2 * m + 1) := by
    have hmem1 : m ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
    have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
    have hne : m ≠ m + 1 := by omega
    have hle : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
        ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset hmem1 (Finset.singleton_subset_iff.mpr hmem2)) (fun _ _ _ => by omega)
    have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
      congr 1; omega
    omega
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, show 2 ^ (2 * m) = 4 ^ m from by rw [pow_mul]; norm_num]
    ring
  omega

@[category API, AMS 11]
private lemma primorial_le_four_pow (n : ℕ) : primorial n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 2 with hn | hn
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : 2 ≤ m := by omega
        have hsub : (Finset.Icc 1 (m + m)).filter Nat.Prime =
            (Finset.Icc 1 (m + m - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            rcases eq_or_lt_of_le h2 with rfl | hlt
            · exfalso
              have := hp.eq_two_or_odd
              omega
            · omega
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        have hpr : primorial (m + m) = primorial (m + m - 1) := by
          simp only [primorial, hsub]
        rw [hpr]
        calc primorial (m + m - 1) ≤ 4 ^ (m + m - 1) := ih (m + m - 1) (by omega)
          _ ≤ 4 ^ (m + m) := Nat.pow_le_pow_right (by omega) (by omega)
      · have hm : 1 ≤ m := by omega
        have hsplit : (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
              (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            rcases le_or_gt p (m + 1) with h | h
            · exact Or.inl ⟨⟨h1, h⟩, hp⟩
            · exact Or.inr ⟨⟨h, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
          omega
        have hprod : primorial (2 * m + 1) = primorial (m + 1) *
            ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p := by
          simp only [primorial, hsplit, Finset.prod_union hdisj]
        have hdvd_choose : ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ∣
            (2 * m + 1).choose m := by
          apply Finset.prod_primes_dvd ((2 * m + 1).choose m)
          · intro p hp
            exact Nat.prime_iff.mp (Finset.mem_filter.mp hp).2
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
            have hfac : m.factorial * (m + 1).factorial * (2 * m + 1).choose m =
                (2 * m + 1).factorial := by
              have h := Nat.add_choose_mul_factorial_mul_factorial m (m + 1)
              have h1 : m + (m + 1) = 2 * m + 1 := by omega
              have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
                rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
                congr 1; omega
              rw [h1, h2] at h
              nlinarith
            have hp_dvd : p ∣ (2 * m + 1).factorial :=
              hp.2.dvd_factorial.mpr (by omega)
            rw [← hfac] at hp_dvd
            rcases hp.2.dvd_mul.mp hp_dvd with h1 | h2
            · rcases hp.2.dvd_mul.mp h1 with h3 | h4
              · exfalso; exact absurd (hp.2.dvd_factorial.mp h3) (by omega)
              · exfalso; exact absurd (hp.2.dvd_factorial.mp h4) (by omega)
            · exact h2
        have hle_choose : ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ≤
            4 ^ m :=
          (Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd_choose).trans (choose_le_four_pow m)
        have hih := ih (m + 1) (by omega)
        rw [hprod]
        calc primorial (m + 1) *
              ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hih hle_choose
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

@[category API, AMS 11]
private lemma four_pow_le_choose (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 2 ^ (2 * n) :=
    Nat.sum_range_choose (2 * n)
  have hpow : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  rw [hpow, ← hsum]
  calc ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k
      ≤ ∑ _k ∈ Finset.range (2 * n + 1), (2 * n).choose n := by
        apply Finset.sum_le_sum
        intro k _
        have h := Nat.choose_le_middle k (2 * n)
        rwa [Nat.mul_div_right n (by omega)] at h
    _ = (2 * n + 1) * (2 * n).choose n := by simp

@[category API, AMS 11]
private lemma padicValNat_choose_eq_sum (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    padicValNat p ((2 * n).choose n) =
      ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ i - 2 * (n / p ^ i)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlog1 : Nat.log p (2 * n) < Nat.log p (2 * n) + 1 := Nat.lt_succ_self _
  have hlog2 : Nat.log p n < Nat.log p (2 * n) + 1 :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog1
  have h1 := padicValNat_factorial (p := p) (n := 2 * n) hlog1
  have h2 := padicValNat_factorial (p := p) (n := n) hlog2
  have hfac : (2 * n).factorial = n.factorial * n.factorial * (2 * n).choose n := by
    have h := Nat.add_choose_mul_factorial_mul_factorial n n
    rw [show n + n = 2 * n from by omega] at h
    nlinarith
  have hmul : padicValNat p (2 * n).factorial =
      padicValNat p n.factorial + padicValNat p n.factorial +
        padicValNat p ((2 * n).choose n) := by
    rw [hfac, padicValNat.mul (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n))
      (Nat.choose_pos (by omega)).ne',
      padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)]
  have hle : ∀ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), 2 * (n / p ^ i) ≤ (2 * n) / p ^ i := by
    intro i _
    have hdiv := Nat.div_mul_le_self n (p ^ i)
    exact Nat.le_div_iff_mul_le (pow_pos hp.pos i) |>.mpr (by linarith)
  have hsub : padicValNat p ((2 * n).choose n) + 2 * padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by omega
  rw [h1, h2, Finset.mul_sum] at hsub
  have hsum_eq : ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ i - 2 * (n / p ^ i)) +
      ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), 2 * (n / p ^ i) =
      ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (2 * n) / p ^ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Nat.sub_add_cancel (hle i hi)
  omega

@[category API, AMS 11]
private lemma padicValNat_choose_le (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    p ^ padicValNat p ((2 * n).choose n) ≤ 2 * n := by
  rw [padicValNat_choose_eq_sum p n hp hn]
  have hle : ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ i - 2 * (n / p ^ i)) ≤
      Nat.log p (2 * n) := by
    calc ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ i - 2 * (n / p ^ i))
        ≤ ∑ _i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), 1 := by
          apply Finset.sum_le_sum
          intro i _
          have hk : 0 < p ^ i := pow_pos hp.pos i
          have h1 : n < n / p ^ i * p ^ i + p ^ i := Nat.lt_div_mul_add hk
          have h2 : (2 * n) / p ^ i < 2 * (n / p ^ i) + 2 := by
            rw [Nat.div_lt_iff_lt_mul hk]
            linarith
          omega
      _ = Nat.log p (2 * n) := by simp
  calc p ^ ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ i - 2 * (n / p ^ i))
      ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hp.pos hle
    _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)

@[category API, AMS 11]
private lemma padicValNat_choose_eq_zero_of_gt (p n : ℕ) (hp : p.Prime) (hn : 5 ≤ n)
    (h1 : 2 * n < 3 * p) (h2 : p ≤ n) : padicValNat p ((2 * n).choose n) = 0 := by
  rw [padicValNat_choose_eq_sum p n hp (by omega)]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_Ico] at hi
  rcases eq_or_lt_of_le hi.1 with rfl | hgt
  · have hd1 : n / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hd2 : (2 * n) / p = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [hd1, hd2]
  · have hp2 : 2 * n < p ^ 2 := by nlinarith
    have hpi : 2 * n < p ^ i := lt_of_lt_of_le hp2 (Nat.pow_le_pow_right hp.pos (by omega))
    have hd1 : n / p ^ i = 0 := Nat.div_eq_of_lt (by omega)
    have hd2 : (2 * n) / p ^ i = 0 := Nat.div_eq_of_lt hpi
    simp [hd1, hd2]

@[category API, AMS 11]
private lemma choose_eq_prod_primes (n : ℕ) :
    (2 * n).choose n =
      ∏ p ∈ (Finset.Icc 1 (2 * n)).filter Nat.Prime,
        p ^ padicValNat p ((2 * n).choose n) := by
  have hpos : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hfac := Nat.prod_factorization_pow_eq_self hpos
  calc (2 * n).choose n
      = ∏ p ∈ ((2 * n).choose n).factorization.support,
          p ^ ((2 * n).choose n).factorization p := hfac.symm
    _ = ∏ p ∈ ((2 * n).choose n).factorization.support,
          p ^ padicValNat p ((2 * n).choose n) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]
    _ = ∏ p ∈ (Finset.Icc 1 (2 * n)).filter Nat.Prime,
          p ^ padicValNat p ((2 * n).choose n) := by
        refine Finset.prod_subset ?_ ?_
        · intro p hp
          rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hp.1.one_lt.le, ?_⟩, hp.1⟩
          have hdvd : p ∣ (2 * n).factorial := by
            have hfac2 : n.factorial * n.factorial * (2 * n).choose n = (2 * n).factorial := by
              have h := Nat.add_choose_mul_factorial_mul_factorial n n
              rw [show n + n = 2 * n from by omega] at h
              nlinarith
            exact hp.2.1.trans ⟨n.factorial * n.factorial, by linarith⟩
          exact hp.1.dvd_factorial.mp hdvd
        · intro p hp hpnot
          have hp0 : ((2 * n).choose n).factorization p = 0 :=
            Finsupp.notMem_support_iff.mp hpnot
          have hpr : padicValNat p ((2 * n).choose n) = 0 := by
            rwa [← Nat.factorization_def _ (Finset.mem_filter.mp hp).2]
          simp [hpr]

@[category API, AMS 11]
private lemma chebyshev_primes_Ioc_lower (n : ℕ) (hn : 5 ≤ n) :
    4 ^ n ≤ (2 * n + 1) * (2 * n) ^ ((Finset.Icc 1 (Nat.sqrt (2 * n))).filter Nat.Prime).card *
      4 ^ (2 * n / 3) * (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have h4 := four_pow_le_choose n
  rw [choose_eq_prod_primes n] at h4
  set P := (Finset.Icc 1 (2 * n)).filter Nat.Prime
  set P1 := P.filter (fun p => p ≤ Nat.sqrt (2 * n))
  set P2 := P.filter (fun p => Nat.sqrt (2 * n) < p ∧ p ≤ 2 * n / 3)
  set P3 := P.filter (fun p => 2 * n / 3 < p ∧ p ≤ n)
  set P4 := P.filter (fun p => n < p)
  have hP1 : P1 = (Finset.Icc 1 (Nat.sqrt (2 * n))).filter Nat.Prime := by
    ext p; simp only [P1, P, Finset.mem_filter, Finset.mem_Icc]
    have : Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le_self (2 * n)
    constructor
    · rintro ⟨⟨⟨h1, _⟩, hp⟩, h3⟩; exact ⟨⟨h1, h3⟩, hp⟩
    · rintro ⟨⟨h1, h3⟩, hp⟩; exact ⟨⟨⟨h1, by omega⟩, hp⟩, h3⟩
  have hP4 : P4 = (Finset.Ioc n (2 * n)).filter Nat.Prime := by
    ext p; simp only [P4, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, hp⟩, h3⟩; exact ⟨⟨h3, h2⟩, hp⟩
    · rintro ⟨⟨h3, h2⟩, hp⟩; exact ⟨⟨⟨by omega, h2⟩, hp⟩, h3⟩
  have hpart : P = P1 ∪ P2 ∪ P3 ∪ P4 := by
    ext p; simp only [P1, P2, P3, P4, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases le_or_gt p (Nat.sqrt (2 * n)) with h1 | h1
      · exact Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))
      · rcases le_or_gt p (2 * n / 3) with h2 | h2
        · exact Or.inl (Or.inl (Or.inr ⟨hp, h1, h2⟩))
        · rcases le_or_gt p n with h3 | h3
          · exact Or.inl (Or.inr ⟨hp, h2, h3⟩)
          · exact Or.inr ⟨hp, h3⟩
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have h12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [P1, P2, Finset.mem_filter] at hp1 hp2; omega
  have hsq_le : Nat.sqrt (2 * n) ≤ 2 * n / 3 := by
    by_contra hlt
    push Not at hlt
    have h1 : 2 * n / 3 + 1 ≤ Nat.sqrt (2 * n) := hlt
    have h2 : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
    have h3 : 2 * n < 3 * (2 * n / 3 + 1) := by omega
    nlinarith
  have h123 : Disjoint (P1 ∪ P2) P3 := by
    rw [Finset.disjoint_left]; intro p hp12 hp3
    simp only [P1, P2, P3, P, Finset.mem_union, Finset.mem_filter] at hp12 hp3
    rcases hp12 with ⟨_, h1⟩ | ⟨_, _, h2⟩ <;> omega
  have h1234 : Disjoint (P1 ∪ P2 ∪ P3) P4 := by
    rw [Finset.disjoint_left]; intro p hp123 hp4
    simp only [P1, P2, P3, P4, P, Finset.mem_union, Finset.mem_filter] at hp123 hp4
    rcases hp123 with (⟨_, h1⟩ | ⟨_, _, h2⟩) | ⟨_, _, h2⟩ <;> omega
  have hprod : ∏ p ∈ P, p ^ padicValNat p ((2 * n).choose n) =
      (∏ p ∈ P1, p ^ padicValNat p ((2 * n).choose n)) *
      (∏ p ∈ P2, p ^ padicValNat p ((2 * n).choose n)) *
      (∏ p ∈ P3, p ^ padicValNat p ((2 * n).choose n)) *
      (∏ p ∈ P4, p ^ padicValNat p ((2 * n).choose n)) := by
    rw [hpart, Finset.prod_union h1234, Finset.prod_union h123, Finset.prod_union h12]
  have hb1 : ∏ p ∈ P1, p ^ padicValNat p ((2 * n).choose n) ≤ (2 * n) ^ P1.card := by
    calc ∏ p ∈ P1, p ^ padicValNat p ((2 * n).choose n)
        ≤ ∏ _p ∈ P1, (2 * n) := Finset.prod_le_prod' fun p hp =>
          padicValNat_choose_le p n (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (by omega)
      _ = (2 * n) ^ P1.card := by simp
  have hb2 : ∏ p ∈ P2, p ^ padicValNat p ((2 * n).choose n) ≤ 4 ^ (2 * n / 3) := by
    have hle1 : ∀ p ∈ P2, padicValNat p ((2 * n).choose n) ≤ 1 := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpr := (Finset.mem_filter.mp hp'.1).2
      have hlt : 2 * n < p ^ 2 := by
        have := Nat.lt_succ_sqrt (2 * n)
        have hp_gt : Nat.sqrt (2 * n) + 1 ≤ p := hp'.2.1
        nlinarith
      have hpow := padicValNat_choose_le p n hpr (by omega)
      by_contra hgt
      push Not at hgt
      have : p ^ 2 ≤ p ^ padicValNat p ((2 * n).choose n) :=
        Nat.pow_le_pow_right hpr.pos hgt
      omega
    calc ∏ p ∈ P2, p ^ padicValNat p ((2 * n).choose n)
        ≤ ∏ p ∈ P2, p := Finset.prod_le_prod' fun p hp => by
          have := hle1 p hp
          interval_cases (padicValNat p ((2 * n).choose n))
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
          · simp
      _ ≤ primorial (2 * n / 3) := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            have hmem := Finset.mem_filter.mp hp'.1
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨(Finset.mem_Icc.mp hmem.1).1, hp'.2.2⟩, hmem.2⟩
          · intro p hp _
            exact (Finset.mem_filter.mp hp).2.pos
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow (2 * n / 3)
  have hb3 : ∏ p ∈ P3, p ^ padicValNat p ((2 * n).choose n) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hp'.1).2
    rw [padicValNat_choose_eq_zero_of_gt p n hpr hn (by omega) hp'.2.2, pow_zero]
  have hb4 : ∏ p ∈ P4, p ^ padicValNat p ((2 * n).choose n) ≤ (2 * n) ^ P4.card := by
    calc ∏ p ∈ P4, p ^ padicValNat p ((2 * n).choose n)
        ≤ ∏ _p ∈ P4, (2 * n) := Finset.prod_le_prod' fun p hp =>
          padicValNat_choose_le p n (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (by omega)
      _ = (2 * n) ^ P4.card := by simp
  rw [hprod, hb3, mul_one] at h4
  have hmul : (∏ p ∈ P1, p ^ padicValNat p ((2 * n).choose n)) *
      (∏ p ∈ P2, p ^ padicValNat p ((2 * n).choose n)) *
      (∏ p ∈ P4, p ^ padicValNat p ((2 * n).choose n)) ≤
      (2 * n) ^ P1.card * 4 ^ (2 * n / 3) * (2 * n) ^ P4.card :=
    Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb4
  rw [← hP1, ← hP4]
  calc 4 ^ n ≤ (2 * n + 1) * ((∏ p ∈ P1, p ^ padicValNat p ((2 * n).choose n)) *
      (∏ p ∈ P2, p ^ padicValNat p ((2 * n).choose n)) *
      (∏ p ∈ P4, p ^ padicValNat p ((2 * n).choose n))) := h4
    _ ≤ (2 * n + 1) * ((2 * n) ^ P1.card * 4 ^ (2 * n / 3) * (2 * n) ^ P4.card) :=
      Nat.mul_le_mul_left _ hmul
    _ = (2 * n + 1) * (2 * n) ^ P1.card * 4 ^ (2 * n / 3) * (2 * n) ^ P4.card := by ring

@[category API, AMS 11]
private lemma log_sqrt_bound (k : ℕ) (hk : 16 ≤ k) :
    (k + 2) * (2 ^ (k / 2 + 2) + 1) ≤ 2 ^ k / 3 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases le_or_gt k 17 with hk17 | hk18
    · interval_cases k <;> decide
    · have hk2 : 16 ≤ k - 2 := by omega
      have hih := ih (k - 2) (by omega) hk2
      have hpow1 : 2 ^ (k / 2 + 2) = 2 * 2 ^ ((k - 2) / 2 + 2) := by
        rw [← pow_succ']
        congr 1; omega
      have hpow2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
        rw [show k = 2 + (k - 2) from by omega, pow_add]
        norm_num
      have hmul : (k + 2) * (2 ^ (k / 2 + 2) + 1) ≤
          4 * ((k - 2 + 2) * (2 ^ ((k - 2) / 2 + 2) + 1)) := by
        rw [hpow1]
        have hk_le : k + 2 ≤ 2 * (k - 2 + 2) := by omega
        calc (k + 2) * (2 * 2 ^ ((k - 2) / 2 + 2) + 1)
            ≤ (2 * (k - 2 + 2)) * (2 * (2 ^ ((k - 2) / 2 + 2) + 1)) := by gcongr; omega
          _ = 4 * ((k - 2 + 2) * (2 ^ ((k - 2) / 2 + 2) + 1)) := by ring
      omega

@[category API, AMS 11]
private lemma primes_Ioc_card_lower (n : ℕ) (hn : 65536 ≤ n) :
    n ≤ 4 * (Nat.log 2 n + 2) * ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  set c := ((Finset.Ioc n (2 * n)).filter Nat.Prime).card
  set k := Nat.log 2 n
  have hk16 : 16 ≤ k := by
    have h1 : 2 ^ 16 ≤ n := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h1
  have h2k : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnk : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have h2n1 : 2 * n + 1 ≤ 2 ^ (k + 2) := by
    have : 2 * n + 1 ≤ 2 * 2 ^ (k + 1) := by omega
    rwa [← pow_succ'] at this
  have hsqrt : Nat.sqrt (2 * n) ≤ 2 ^ (k / 2 + 2) := by
    by_contra hlt
    push Not at hlt
    have h2 : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
    have h3 : 2 ^ (k + 2) ≤ 2 ^ (k / 2 + 2) * 2 ^ (k / 2 + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 * n < 2 ^ (k + 2) := by omega
    have h5 : 2 ^ (k / 2 + 2) * 2 ^ (k / 2 + 2) < Nat.sqrt (2 * n) * Nat.sqrt (2 * n) :=
      Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega
  have hcard1 : ((Finset.Icc 1 (Nat.sqrt (2 * n))).filter Nat.Prime).card ≤ Nat.sqrt (2 * n) := by
    calc ((Finset.Icc 1 (Nat.sqrt (2 * n))).filter Nat.Prime).card
        ≤ (Finset.Icc 1 (Nat.sqrt (2 * n))).card := Finset.card_filter_le _ _
      _ = Nat.sqrt (2 * n) := by simp
  have hcheb := chebyshev_primes_Ioc_lower n (by omega)
  have h4pow : 4 ^ (n / 3) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2n_le : 2 * n ≤ 2 ^ (k + 2) := by omega
  have hrhs : (2 * n + 1) * (2 * n) ^ ((Finset.Icc 1 (Nat.sqrt (2 * n))).filter Nat.Prime).card *
      4 ^ (2 * n / 3) * (2 * n) ^ c ≤
      (2 ^ (k + 2)) ^ (1 + Nat.sqrt (2 * n) + c) * 4 ^ (2 * n / 3) := by
    have h1 : 2 * n + 1 ≤ 2 ^ (k + 2) := h2n1
    have h2 : (2 * n) ^ ((Finset.Icc 1 (Nat.sqrt (2 * n))).filter Nat.Prime).card ≤
        (2 ^ (k + 2)) ^ (Nat.sqrt (2 * n)) :=
      (Nat.pow_le_pow_left h2n_le _).trans (Nat.pow_le_pow_right (by omega) hcard1)
    have h3 : (2 * n) ^ c ≤ (2 ^ (k + 2)) ^ c := Nat.pow_le_pow_left h2n_le c
    calc (2 * n + 1) * (2 * n) ^ ((Finset.Icc 1 (Nat.sqrt (2 * n))).filter Nat.Prime).card *
          4 ^ (2 * n / 3) * (2 * n) ^ c
        = (2 * n + 1) * (2 * n) ^ ((Finset.Icc 1 (Nat.sqrt (2 * n))).filter Nat.Prime).card *
          (2 * n) ^ c * 4 ^ (2 * n / 3) := by ring
      _ ≤ 2 ^ (k + 2) * (2 ^ (k + 2)) ^ (Nat.sqrt (2 * n)) * (2 ^ (k + 2)) ^ c *
          4 ^ (2 * n / 3) := by gcongr
      _ = (2 ^ (k + 2)) ^ (1 + Nat.sqrt (2 * n) + c) * 4 ^ (2 * n / 3) := by
          simp only [pow_add, pow_one]
  have h43 : 4 ^ (n / 3) ≤ (2 ^ (k + 2)) ^ (1 + Nat.sqrt (2 * n) + c) := by
    have hpos : 0 < 4 ^ (2 * n / 3) := pow_pos (by omega) _
    nlinarith [h4pow, hcheb, hrhs]
  have h2exp : 2 ^ (2 * (n / 3)) ≤ 2 ^ ((k + 2) * (1 + Nat.sqrt (2 * n) + c)) := by
    have h4eq : 4 ^ (n / 3) = 2 ^ (2 * (n / 3)) := by
      rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul]
    rw [← h4eq, pow_mul]
    exact h43
  have hexp : 2 * (n / 3) ≤ (k + 2) * (1 + Nat.sqrt (2 * n) + c) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2exp
  have hls : (k + 2) * (1 + Nat.sqrt (2 * n)) ≤ n / 3 := by
    calc (k + 2) * (1 + Nat.sqrt (2 * n))
        ≤ (k + 2) * (2 ^ (k / 2 + 2) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ k / 3 := log_sqrt_bound k hk16
      _ ≤ n / 3 := Nat.div_le_div_right h2k
  have hkc : n / 3 ≤ (k + 2) * c := by
    rw [mul_add] at hexp
    omega
  have h1 : 1 ≤ (k + 2) * c := by omega
  have h2 : n ≤ 3 * ((k + 2) * c) + 2 := by omega
  have h3 : 3 * ((k + 2) * c) + 2 ≤ 4 * ((k + 2) * c) := by omega
  nlinarith

@[category API, AMS 11]
private def smoothSet (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (14 * m / 25)).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ 7 * m / 25)

@[category API, AMS 11]
private lemma smoothSet_pos {m a : ℕ} (ha : a ∈ smoothSet m) : 0 < a := by
  rw [smoothSet, Finset.mem_filter, Finset.mem_Icc] at ha
  omega

@[category API, AMS 11]
private lemma smoothSet_le {m a : ℕ} (ha : a ∈ smoothSet m) : a ≤ 14 * m / 25 := by
  rw [smoothSet, Finset.mem_filter, Finset.mem_Icc] at ha
  exact ha.1.2

@[category API, AMS 11]
private lemma padicValNat_smooth_le {m a p : ℕ} (hm : 16 ≤ m) (ha : a ∈ smoothSet m)
    (hp : p.Prime) : 2 * padicValNat p a ≤ m / p := by
  have hpos : 0 < a := smoothSet_pos ha
  have hale : a ≤ 14 * m / 25 := smoothSet_le ha
  by_cases hpf : p ∈ a.primeFactors
  · have hple : p ≤ 7 * m / 25 := (Finset.mem_filter.mp ha).2 p hpf
    set k := padicValNat p a
    have hpk : p ^ k ≤ a := Nat.le_of_dvd hpos (pow_padicValNat_dvd)
    have hpk_le : p ^ k ≤ 14 * m / 25 := hpk.trans hale
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hdvd := Nat.mem_primeFactors.mp hpf
      exact absurd (padicValNat.eq_zero_iff.mp h0) (by simp [hp.ne_one, hpos.ne', hdvd.2.1]))
    rcases eq_or_lt_of_le hk_pos with hk1 | hk2
    · rw [← hk1]
      have h3p : 3 * p ≤ m := by omega
      exact (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    · rcases hp.eq_two_or_odd with rfl | hodd
      · have h2k : 2 ^ k ≤ 14 * m / 25 := hpk_le
        have hkl : 2 * k ≤ m / 2 := by
          have hpow_le : ∀ j, 4 * j ≤ 2 ^ j + 4 := by
            intro j
            induction j with
            | zero => simp
            | succ j ih =>
              rcases le_or_gt j 3 with hj | hj
              · interval_cases j <;> decide
              · have : 8 ≤ 2 ^ j :=
                  (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
                rw [pow_succ]; omega
          have := hpow_le k
          have h4k : 4 * k ≤ m := by omega
          omega
        exact hkl
      · have hp3 : 3 ≤ p := by
          have : p ≠ 2 := by
            intro hp2
            subst hp2
            omega
          exact Nat.lt_of_le_of_ne hp.two_le this.symm
        have hkp : 2 * k * p ≤ m := by
          rcases eq_or_lt_of_le (by omega : 2 ≤ k) with hk2' | hk3
          · have hp_sq : p * p ≤ 14 * m / 25 := by
              rw [← hk2', sq] at hpk_le; exact hpk_le
            rcases le_or_gt p 4 with hp4 | hp5
            · have hp3' : p = 3 := by omega
              subst hp3'
              have : 2 * 2 * 3 ≤ m := by omega
              rwa [← hk2']
            · have h4p : 4 * p ≤ p * p := by nlinarith
              have hm14 : 14 * m / 25 ≤ m := by omega
              have : 2 * 2 * p ≤ m := by omega
              rwa [← hk2']
          · have hk3' : 3 ≤ k := by omega
            have h2k_le : ∀ j, 3 ≤ j → 2 * j ≤ p ^ (j - 1) := by
              intro j hj3
              induction j, hj3 using Nat.le_induction with
              | base =>
                have : 6 ≤ p ^ 2 := by nlinarith
                simpa
              | succ j hj ih =>
                have hj1 : j - 1 + 1 = j := by omega
                have hpow : p ^ j = p * p ^ (j - 1) := by
                  rw [← hj1, pow_succ']; rfl
                rw [show j + 1 - 1 = j from by omega, hpow]
                nlinarith
            have hpow : p ^ k = p ^ (k - 1) * p := by
              rw [← pow_succ, show k - 1 + 1 = k from by omega]
            have : 2 * k * p ≤ p ^ k := by
              rw [hpow]
              exact Nat.mul_le_mul_right p (h2k_le k hk3')
            omega
        exact (Nat.le_div_iff_mul_le hp.pos).mpr hkp
  · have hk0 : padicValNat p a = 0 := by
      by_contra hne
      have hdvd : p ∣ a := by
        by_contra hnd
        exact hne (padicValNat.eq_zero_of_not_dvd hnd)
      exact hpf (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hpos.ne'⟩)
    simp [hk0]

@[category API, AMS 11]
private lemma smoothSet_mul_dvd {m c₁ c₂ : ℕ} (hm : 16 ≤ m)
    (hc₁ : c₁ ∈ smoothSet m) (hc₂ : c₂ ∈ smoothSet m) :
    c₁ * c₂ < m ^ 2 ∧ c₁ * c₂ ∣ m.factorial := by
  have h1 : c₁ < m := (smoothSet_le hc₁).trans_lt (by omega)
  have h2 : c₂ < m := (smoothSet_le hc₂).trans_lt (by omega)
  refine ⟨by nlinarith, ?_⟩
  have hpos1 : c₁ ≠ 0 := (smoothSet_pos hc₁).ne'
  have hpos2 : c₂ ≠ 0 := (smoothSet_pos hc₂).ne'
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hpos1 hpos2) (Nat.factorial_ne_zero m)]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hpos1 hpos2, Finsupp.coe_add, Pi.add_apply]
    simp only [Nat.factorization_def _ hp]
    have hv1 := padicValNat_smooth_le hm hc₁ hp
    have hv2 := padicValNat_smooth_le hm hc₂ hp
    have hv_fac : m / p ≤ padicValNat p m.factorial := by
      by_cases hpm : p ≤ m
      · have : Fact p.Prime := ⟨hp⟩
        have hlog : 1 ≤ Nat.log p m := Nat.log_pos hp.one_lt hpm
        rw [padicValNat_factorial (p := p) (n := m) (Nat.lt_succ_self _)]
        have hmem : 1 ∈ Finset.Ico 1 (Nat.log p m + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        simpa using Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) hmem
      · rw [Nat.div_eq_of_lt (by omega)]
        exact Nat.zero_le _
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

@[category API, AMS 11]
private lemma smoothSet_card_lower (m : ℕ) (hm : 2 ^ 94 ≤ m) :
    44 * (14 * m / 25) ≤ 45 * (smoothSet m).card := by
  set B := 14 * m / 25
  set P := (Finset.Ioc (7 * m / 25) B).filter Nat.Prime
  have hsub : Finset.Icc 1 B \ smoothSet m ⊆ P := by
    intro a ha
    rw [Finset.mem_sdiff, smoothSet, Finset.mem_filter, Finset.mem_Icc] at ha
    have ha1 : 1 ≤ a ∧ a ≤ B := ha.1
    have hnot : ¬ ∀ p ∈ a.primeFactors, p ≤ 7 * m / 25 := fun h => ha.2 ⟨ha1, h⟩
    push Not at hnot
    obtain ⟨p, hpf, hp_gt⟩ := hnot
    have hp := Nat.mem_primeFactors.mp hpf
    have hmul : p ≤ a := Nat.le_of_dvd (by omega) hp.2.1
    have hap : a = p := by
      rcases eq_or_lt_of_le hmul with rfl | hlt
      · rfl
      · obtain ⟨k, hk⟩ := hp.2.1
        have hk2 : 2 ≤ k := by
          rcases k with _ | _ | k
          · simp at hk; omega
          · simp at hk; omega
          · omega
        have : 2 * p ≤ a := by nlinarith
        omega
    subst hap
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hp_gt, ha1.2⟩, hp.1⟩
  have hcard_sdiff : (Finset.Icc 1 B \ smoothSet m).card ≤ P.card := Finset.card_le_card hsub
  have hprod_ge : (7 * m / 25) ^ P.card ≤ ∏ p ∈ P, p := by
    calc (7 * m / 25) ^ P.card = ∏ _p ∈ P, (7 * m / 25) := by simp
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp => by
          rw [Finset.mem_filter, Finset.mem_Ioc] at hp
          exact hp.1.1.le
  have hprod_le : ∏ p ∈ P, p ≤ 4 ^ B := by
    calc ∏ p ∈ P, p ≤ primorial B := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            rw [Finset.mem_filter, Finset.mem_Ioc] at hp
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
          · intro p hp _
            exact (Finset.mem_filter.mp hp).2.pos
      _ ≤ 4 ^ B := primorial_le_four_pow B
  have h46 : 4 ^ 46 ≤ 7 * m / 25 := by
    have h46' : (4 : ℕ) ^ 46 = 2 ^ 92 := by norm_num
    rw [h46']
    have : 2 ^ 94 ≤ m := hm
    omega
  have h4pow : 4 ^ (46 * P.card) ≤ 4 ^ B := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h46 P.card).trans (hprod_ge.trans hprod_le)
  have hk_le : 46 * P.card ≤ B := (Nat.pow_le_pow_iff_right (by omega : 1 < 4)).mp h4pow
  have hsm_sub : smoothSet m ⊆ Finset.Icc 1 B := Finset.filter_subset _ _
  have hcard_eq : (smoothSet m).card + (Finset.Icc 1 B \ smoothSet m).card = B := by
    have h := Finset.card_sdiff_add_card_inter (Finset.Icc 1 B) (smoothSet m)
    rw [Finset.inter_eq_right.mpr hsm_sub] at h
    simpa [add_comm] using h
  omega

@[category API, AMS 11]
private lemma smoothSet_dilator_hits (m q : ℕ) (hm : 2 ^ 94 ≤ m) (hq : q.Prime)
    (hq1 : 14 * m / 25 < q) (hq2 : q ≤ m) (x : ZMod q) (hx : x ≠ 0) :
    (smoothSet m).card ^ 2 ≤
      40 * (q - 1) *
        ((smoothSet m ×ˢ smoothSet m).filter (fun p => (p.1 : ZMod q) * p.2 = x)).card := by
  have : Fact q.Prime := ⟨hq⟩
  have hsm_inj : Set.InjOn (fun a : ℕ => (a : ZMod q)) (smoothSet m) := by
    intro a ha b hb hab
    have ha1 := smoothSet_pos ha
    have ha2 := (smoothSet_le ha).trans_lt hq1
    have hb1 := smoothSet_pos hb
    have hb2 := (smoothSet_le hb).trans_lt hq1
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at hab
    exact hab
  set S₁ : Finset (ZMod q) := (smoothSet m).image (fun a : ℕ => (a : ZMod q))
  have hS₁_card : S₁.card = (smoothSet m).card := Finset.card_image_of_injOn hsm_inj
  have hS₁_ne0 : ∀ y ∈ S₁, y ≠ 0 := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    have ha1 := smoothSet_pos ha
    have ha2 := (smoothSet_le ha).trans_lt hq1
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd ha1 h0
    omega
  set S₂ : Finset (ZMod q) := S₁.image (fun y => x * y⁻¹)
  have hS₂_inj : Set.InjOn (fun y : ZMod q => x * y⁻¹) S₁ := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 := hS₁_ne0 y₁ hy₁
    have h2 := hS₁_ne0 y₂ hy₂
    have heq' : y₁⁻¹ = y₂⁻¹ := mul_left_cancel₀ hx heq
    simpa using congrArg Inv.inv heq'
  have hS₂_card : S₂.card = S₁.card := Finset.card_image_of_injOn hS₂_inj
  have hU_sub : S₁ ∪ S₂ ⊆ (Finset.univ : Finset (ZMod q)).erase 0 := by
    intro z hz
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ z⟩
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact hS₁_ne0 z h1
    · rw [Finset.mem_image] at h2
      obtain ⟨y, hy, rfl⟩ := h2
      exact mul_ne_zero hx (inv_ne_zero (hS₁_ne0 y hy))
  have hU_card : (S₁ ∪ S₂).card ≤ q - 1 := by
    calc (S₁ ∪ S₂).card ≤ ((Finset.univ : Finset (ZMod q)).erase 0).card :=
          Finset.card_le_card hU_sub
      _ = q - 1 := by simp [ZMod.card]
  have hI_card : 2 * (smoothSet m).card ≤ (S₁ ∩ S₂).card + (q - 1) := by
    have h := Finset.card_inter_add_card_union S₁ S₂
    rw [hS₁_card, hS₂_card] at h
    omega
  have h_hits : (S₁ ∩ S₂).card ≤
      ((smoothSet m ×ˢ smoothSet m).filter (fun p => (p.1 : ZMod q) * p.2 = x)).card := by
    let f : ZMod q → ℕ × ℕ := fun z =>
      if hz : z ∈ S₁ ∩ S₂ then
        let a := Classical.choose (Finset.mem_image.mp (Finset.mem_inter.mp hz).1)
        let y := Classical.choose (Finset.mem_image.mp (Finset.mem_inter.mp hz).2)
        let b := Classical.choose (Finset.mem_image.mp (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_inter.mp hz).2)).1)
        (a, b)
      else (0, 0)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro z hz
      have hz' : z ∈ S₁ ∩ S₂ := Finset.mem_coe.mp hz
      dsimp only [f]
      rw [dif_pos hz', Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      have hz1 : ∃ a ∈ smoothSet m, (a : ZMod q) = z :=
        Finset.mem_image.mp (Finset.mem_inter.mp hz').1
      have hz2 : ∃ y ∈ S₁, x * y⁻¹ = z :=
        Finset.mem_image.mp (Finset.mem_inter.mp hz').2
      have hy1 : ∃ b ∈ smoothSet m, (b : ZMod q) = Classical.choose hz2 :=
        Finset.mem_image.mp (Classical.choose_spec hz2).1
      refine ⟨⟨(Classical.choose_spec hz1).1, (Classical.choose_spec hy1).1⟩, ?_⟩
      dsimp only
      have ha_eq : ((Classical.choose hz1 : ℕ) : ZMod q) = z := (Classical.choose_spec hz1).2
      have hb_eq : ((Classical.choose hy1 : ℕ) : ZMod q) = Classical.choose hz2 :=
        (Classical.choose_spec hy1).2
      have hz_eq : x * (Classical.choose hz2)⁻¹ = z := (Classical.choose_spec hz2).2
      have hy_ne : Classical.choose hz2 ≠ 0 := hS₁_ne0 _ (Classical.choose_spec hz2).1
      have hzx : z * Classical.choose hz2 = x := by
        calc z * Classical.choose hz2
            = (x * (Classical.choose hz2)⁻¹) * Classical.choose hz2 :=
              congrArg (· * Classical.choose hz2) hz_eq.symm
          _ = x := by rw [mul_assoc, inv_mul_cancel₀ hy_ne, mul_one]
      rw [ha_eq, hb_eq]
      exact hzx
    · intro z₁ hz₁ z₂ hz₂ heq
      have hz₁' : z₁ ∈ S₁ ∩ S₂ := Finset.mem_coe.mp hz₁
      have hz₂' : z₂ ∈ S₁ ∩ S₂ := Finset.mem_coe.mp hz₂
      dsimp only [f] at heq
      rw [dif_pos hz₁', dif_pos hz₂', Prod.mk.injEq] at heq
      have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hz₁').1)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hz₂').1)).2
      have hcast := congrArg (fun n : ℕ => (n : ZMod q)) heq.1
      rw [h1, h2] at hcast
      exact hcast
  have hsm_low := smoothSet_card_lower m hm
  have hsm_high : (smoothSet m).card ≤ 14 * m / 25 := by
    calc (smoothSet m).card ≤ (Finset.Icc 1 (14 * m / 25)).card := Finset.card_filter_le _ _
      _ = 14 * m / 25 := by simp
  have hq40 : 40 ≤ q := by omega
  have hI_low : q / 20 ≤ (S₁ ∩ S₂).card := by omega
  have hq_sq : q ^ 2 ≤ 40 * (q - 1) * (q / 20) := by
    have hmod : q - 19 ≤ 20 * (q / 20) := by omega
    have hq40_sq : 40 * q ≤ q * q := Nat.mul_le_mul_right q hq40
    have h1 : 2 * (q - 1) * (q - 19) ≤ 40 * (q - 1) * (q / 20) := by nlinarith
    have h2 : q ^ 2 ≤ 2 * (q - 1) * (q - 19) := by
      zify [show 1 ≤ q by omega, show 19 ≤ q by omega]
      nlinarith
    exact h2.trans h1
  have hsm_q : (smoothSet m).card ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc (smoothSet m).card ^ 2 ≤ q ^ 2 := hsm_q
    _ ≤ 40 * (q - 1) * (q / 20) := hq_sq
    _ ≤ 40 * (q - 1) *
          ((smoothSet m ×ˢ smoothSet m).filter (fun p => (p.1 : ZMod q) * p.2 = x)).card :=
        Nat.mul_le_mul_left _ (hI_low.trans h_hits)

@[category API, AMS 11]
private def isProb {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

@[category API, AMS 11]
private noncomputable def ent {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (p x)

@[category API, AMS 11]
private noncomputable def deficit {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  Real.log (Fintype.card α) - ent p

@[category API, AMS 11]
private noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / q x)

@[category API, AMS 11]
private noncomputable def tOp {α : Type*} [Fintype α] (r : ℝ) (p : α → ℝ) (x : α) : ℝ :=
  r * p x + (1 - r) * (1 - p x) / (Fintype.card α - 1 : ℝ)

@[category API, AMS 11]
private lemma ent_le_log_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : isProb p) : ent p ≤ Real.log (Fintype.card α) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ x : α, (1 / (Fintype.card α : ℝ)) = 1 := by
    simp [hcard_pos.ne']
  have hconc := Real.concaveOn_negMulLog.le_map_sum
    (fun _ _ => div_nonneg zero_le_one hcard_pos.le) hsum (fun x _ => hp.1 x)
  simp only [smul_eq_mul] at hconc
  rw [← Finset.mul_sum (a := 1 / (Fintype.card α : ℝ)) (f := p), hp.2, mul_one,
    ← Finset.mul_sum] at hconc
  have h1 : (1 / (Fintype.card α : ℝ)) * ent p ≤ Real.negMulLog (1 / (Fintype.card α : ℝ)) := hconc
  rw [Real.negMulLog, one_div, Real.log_inv, neg_mul, mul_neg, neg_neg] at h1
  rwa [← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff_of_pos_right hcard_pos] at h1

@[category API, AMS 11]
private lemma deficit_nonneg {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : isProb p) : 0 ≤ deficit p :=
  sub_nonneg.mpr (ent_le_log_card hp)

@[category API, AMS 11]
private lemma B_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ u * Real.log u - (u - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
    linarith

@[category API, AMS 11]
private lemma B_le_mul_log {u q : ℝ} (hu1 : 1 ≤ u) (huq : u ≤ q) :
    u * Real.log u - (u - 1) ≤ u * Real.log q := by
  have hpos : 0 < u := by linarith
  have hlog : Real.log u ≤ Real.log q := Real.log_le_log hpos huq
  have : u * Real.log u ≤ u * Real.log q := mul_le_mul_of_nonneg_left hlog hpos.le
  linarith

@[category API, AMS 11]
private lemma g_ge_B_div_484 {θ u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 10 / θ) :
    (1 / 484 : ℝ) * (u * Real.log u - (u - 1)) ≤
      u * Real.log (u / (θ * u + 1 - θ)) - (1 - θ) * (u - 1) := by
  let h : ℝ → ℝ := fun t =>
    t * Real.log (t / (θ * t + 1 - θ)) - (1 - θ) * (t - 1) -
      (1 / 484 : ℝ) * (t * Real.log t - (t - 1))
  let hp : ℝ → ℝ := fun t =>
    Real.log (t / (θ * t + 1 - θ)) + (1 - θ) / (θ * t + 1 - θ) - (1 - θ) -
      (1 / 484 : ℝ) * Real.log t
  rw [← sub_nonneg]
  change 0 ≤ h u
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · simp only [h, zero_mul, Real.log_zero, zero_sub, mul_neg, mul_one]
    linarith
  · have hden : ∀ t ∈ Set.Ioo 0 (10 / θ + 1), 0 < θ * t + 1 - θ := fun t ht => by nlinarith [ht.1]
    have hderiv_h : ∀ t ∈ Set.Ioo 0 (10 / θ + 1), HasDerivAt h (hp t) t := by
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hd0 : θ * t + 1 - θ ≠ 0 := (hden t ht).ne'
      have hd1 : HasDerivAt (fun s => θ * s + 1 - θ) θ t := by
        simpa using ((hasDerivAt_id t).const_mul θ).add_const (1 - θ)
      have hd2 : HasDerivAt (fun s => s / (θ * s + 1 - θ))
          (((1 : ℝ) * (θ * t + 1 - θ) - t * θ) / (θ * t + 1 - θ) ^ 2) t :=
        (hasDerivAt_id t).div hd1 hd0
      have hd3 : HasDerivAt (fun s => Real.log (s / (θ * s + 1 - θ)))
          ((((1 : ℝ) * (θ * t + 1 - θ) - t * θ) / (θ * t + 1 - θ) ^ 2) /
            (t / (θ * t + 1 - θ))) t :=
        hd2.log (div_ne_zero ht0 hd0)
      have hd4 : HasDerivAt (fun s => s * Real.log (s / (θ * s + 1 - θ)))
          (1 * Real.log (t / (θ * t + 1 - θ)) +
            t * ((((1 : ℝ) * (θ * t + 1 - θ) - t * θ) / (θ * t + 1 - θ) ^ 2) /
              (t / (θ * t + 1 - θ)))) t :=
        (hasDerivAt_id t).mul hd3
      have hd5 : HasDerivAt (fun s => (1 - θ) * (s - 1)) ((1 - θ) * 1) t :=
        ((hasDerivAt_id t).sub_const 1).const_mul (1 - θ)
      have hd6 : HasDerivAt (fun s => s * Real.log s - (s - 1))
          (1 * Real.log t + t * t⁻¹ - 1) t :=
        ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).sub ((hasDerivAt_id t).sub_const 1)
      have heq : hp t =
          (1 * Real.log (t / (θ * t + 1 - θ)) +
            t * ((((1 : ℝ) * (θ * t + 1 - θ) - t * θ) / (θ * t + 1 - θ) ^ 2) /
              (t / (θ * t + 1 - θ)))) - (1 - θ) * 1 -
            (1 / 484 : ℝ) * (1 * Real.log t + t * t⁻¹ - 1) := by
        simp only [hp]
        field_simp [ht0, hd0]
        ring
      rw [heq]
      exact (hd4.sub hd5).sub (hd6.const_mul (1 / 484))
    have hderiv_hp : ∀ t ∈ Set.Ioo 0 (10 / θ + 1),
        HasDerivAt hp ((1 - θ) ^ 2 / (t * (θ * t + 1 - θ) ^ 2) - 1 / (484 * t)) t := by
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hd0 : θ * t + 1 - θ ≠ 0 := (hden t ht).ne'
      have hd1 : HasDerivAt (fun s => θ * s + 1 - θ) θ t := by
        simpa using ((hasDerivAt_id t).const_mul θ).add_const (1 - θ)
      have hd2 : HasDerivAt (fun s => s / (θ * s + 1 - θ))
          (((1 : ℝ) * (θ * t + 1 - θ) - t * θ) / (θ * t + 1 - θ) ^ 2) t :=
        (hasDerivAt_id t).div hd1 hd0
      have hd3 : HasDerivAt (fun s => Real.log (s / (θ * s + 1 - θ)))
          ((((1 : ℝ) * (θ * t + 1 - θ) - t * θ) / (θ * t + 1 - θ) ^ 2) /
            (t / (θ * t + 1 - θ))) t :=
        hd2.log (div_ne_zero ht0 hd0)
      have hd4 : HasDerivAt (fun s => (1 - θ) / (θ * s + 1 - θ))
          (- (1 - θ) * θ / (θ * t + 1 - θ) ^ 2) t :=
        ((hasDerivAt_const t (1 - θ)).div hd1 hd0).congr_deriv (by ring)
      have hd5 : HasDerivAt (fun s => (1 / 484 : ℝ) * Real.log s) ((1 / 484 : ℝ) * t⁻¹) t :=
        (Real.hasDerivAt_log ht0).const_mul (1 / 484)
      have heq : (1 - θ) ^ 2 / (t * (θ * t + 1 - θ) ^ 2) - 1 / (484 * t) =
          ((((1 : ℝ) * (θ * t + 1 - θ) - t * θ) / (θ * t + 1 - θ) ^ 2) /
            (t / (θ * t + 1 - θ))) + (- (1 - θ) * θ / (θ * t + 1 - θ) ^ 2) -
            (1 / 484 : ℝ) * t⁻¹ := by
        field_simp [ht0, hd0]
        ring
      rw [heq]
      exact ((hd3.add hd4).sub_const (1 - θ)).sub hd5
    have hhp_pos : ∀ t ∈ Set.Ioc 0 (10 / θ),
        0 ≤ (1 - θ) ^ 2 / (t * (θ * t + 1 - θ) ^ 2) - 1 / (484 * t) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have h1 : θ * t ≤ 10 := by
        have := mul_le_mul_of_nonneg_left ht.2 hθ0.le
        rwa [mul_div_cancel₀ _ hθ0.ne'] at this
      have h2 : θ * t + 1 - θ ≤ 11 := by linarith
      have h3 : 0 < θ * t + 1 - θ := by nlinarith
      have h4 : (θ * t + 1 - θ) ^ 2 ≤ 121 := by nlinarith
      have h5 : (1 / 4 : ℝ) ≤ (1 - θ) ^ 2 := by nlinarith
      have h6 : 4 * (θ * t + 1 - θ) ^ 2 ≤ 484 := by linarith
      have h7 : (θ * t + 1 - θ) ^ 2 ≤ 484 * (1 - θ) ^ 2 := by nlinarith
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hp_mono : MonotoneOn hp (Set.Ioc 0 (10 / θ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (10 / θ))
      · intro t ht
        exact (hderiv_hp t ⟨ht.1, ht.2.trans_lt (by linarith)⟩).continuousAt.continuousWithinAt
      · rw [interior_Ioc]
        intro t ht
        exact (hderiv_hp t ⟨ht.1, ht.2.trans (by linarith)⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]
        intro t ht
        rw [(hderiv_hp t ⟨ht.1, ht.2.trans (by linarith)⟩).deriv]
        exact hhp_pos t ⟨ht.1, ht.2.le⟩
    have hθ1' : θ * 1 + 1 - θ = 1 := by ring
    have hp1 : hp 1 = 0 := by
      simp only [hp, hθ1', div_one, Real.log_one, mul_zero]
      ring
    have h1 : h 1 = 0 := by
      simp only [h, hθ1', div_one, Real.log_one, sub_self, mul_zero]
    have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 (10 / θ) := ⟨one_pos, by
      rw [le_div_iff₀ hθ0]; linarith⟩
    rcases le_or_gt 1 u with h1u | hu1_lt
    · have h_mono : MonotoneOn h (Set.Icc 1 (10 / θ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 (10 / θ))
        · intro t ht
          exact (hderiv_h t ⟨by linarith [ht.1],
            ht.2.trans_lt (by linarith)⟩).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          intro t ht
          exact (hderiv_h t ⟨by linarith [ht.1],
            ht.2.trans (by linarith)⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          rw [(hderiv_h t ⟨by linarith [ht.1], ht.2.trans (by linarith)⟩).deriv]
          rw [← hp1]
          exact hp_mono h1_mem ⟨by linarith [ht.1], ht.2.le⟩ ht.1.le
      rw [← h1]
      exact h_mono ⟨le_rfl, h1_mem.2⟩ ⟨h1u, hu1⟩ h1u
    · have h_anti : AntitoneOn h (Set.Ioc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        · intro t ht
          exact (hderiv_h t ⟨ht.1, by linarith [ht.2, h1_mem.2]⟩).continuousAt.continuousWithinAt
        · rw [interior_Ioc]
          intro t ht
          exact (hderiv_h t ⟨ht.1,
            by linarith [ht.2, h1_mem.2]⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Ioc]
          intro t ht
          rw [(hderiv_h t ⟨ht.1, by linarith [ht.2, h1_mem.2]⟩).deriv]
          rw [← hp1]
          exact hp_mono ⟨ht.1, ht.2.le.trans h1_mem.2⟩ h1_mem ht.2.le
      rw [← h1]
      exact h_anti ⟨hupos, hu1_lt.le⟩ ⟨one_pos, le_rfl⟩ hu1_lt.le

@[category API, AMS 11]
private lemma log_inv_theta_bound {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    (1 / 100 : ℝ) * Real.log (1 / θ) ≤ Real.log (1 / θ) - (1 - θ) - Real.log (11 / 10) := by
  have h1 : (99 / 100 : ℝ) * Real.log 2 - (1 - 1 / 2) - Real.log (11 / 10) ≥ 0 := by
    have hlog2 := Real.log_two_gt_d9
    have hlog11 : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
      linarith
    linarith
  have h2 : (99 / 100 : ℝ) * Real.log 2 ≤ (99 / 100 : ℝ) * Real.log (1 / θ) := by
    have hlt : 2 ≤ 1 / θ := by
      rw [le_div_iff₀ hθ0]; linarith
    gcongr
  have h3 : (1 - θ) ≤ (1 - 1 / 2 : ℝ) + (1 / 2 - θ) := by linarith
  -- Actually for θ < 1/2, 1 - θ is larger than 1/2, up to 1!
  -- Wait: 0.99 * log(1/θ) - (1 - θ) - log(11/10) is decreasing on (0, 1/2]!
  let f : ℝ → ℝ := fun t => (99 / 100 : ℝ) * Real.log (1 / t) - (1 - t) - Real.log (11 / 10)
  have hderiv_log_inv : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt (fun s => Real.log (1 / s)) (- t⁻¹) t := by
    intro t ht0
    have hd := ((hasDerivAt_inv ht0).log (inv_ne_zero ht0))
    have heq : (fun s => Real.log (1 / s)) = (fun s => Real.log s⁻¹) := by
      ext s; simp [one_div]
    rw [heq]
    convert hd using 1
    field_simp [ht0]
  have hf_anti : AntitoneOn f (Set.Ioc 0 (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2))
    · intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hd : HasDerivAt f ((99 / 100 : ℝ) * (- t⁻¹) + 1) t := by
        have hd1 := hderiv_log_inv t ht0
        have hd2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
        exact (((hd1.const_mul (99 / 100 : ℝ)).sub hd2).sub_const
          (Real.log (11 / 10))).congr_deriv (by ring)
      exact hd.continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hd : HasDerivAt f ((99 / 100 : ℝ) * (- t⁻¹) + 1) t := by
        have hd1 := hderiv_log_inv t ht0
        have hd2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
        exact (((hd1.const_mul (99 / 100 : ℝ)).sub hd2).sub_const
          (Real.log (11 / 10))).congr_deriv (by ring)
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hd : HasDerivAt f ((99 / 100 : ℝ) * (- t⁻¹) + 1) t := by
        have hd1 := hderiv_log_inv t ht0
        have hd2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
        exact (((hd1.const_mul (99 / 100 : ℝ)).sub hd2).sub_const
          (Real.log (11 / 10))).congr_deriv (by ring)
      rw [hd.deriv]
      have : 1 ≤ (99 / 100 : ℝ) * t⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div ht.1]
        linarith [ht.2]
      linarith
  have hf_ge := hf_anti ⟨hθ0, hθ1.le⟩ ⟨by norm_num, le_rfl⟩ hθ1.le
  simp only [f, show (1 : ℝ) / (1 / 2) = 2 from by norm_num] at hf_ge
  linarith

@[category API, AMS 11]
private lemma pointwise_kl_contraction {α : Type*} [Fintype α] {q : ℕ} (hcard : Fintype.card α = q)
    (hq : 3 ≤ q) {p : α → ℝ} (hp : isProb p) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    (1 / 484 : ℝ) * (min (Real.log (1 / r)) (Real.log q) / Real.log q) * deficit p ≤
      klDiv p (tOp r p) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlogr_pos : 0 < Real.log (1 / r) :=
    Real.log_pos (by rw [one_div, one_lt_inv₀ hr0]; linarith)
  set θ : ℝ := ((q : ℝ) * r - 1) / ((q : ℝ) - 1)
  have hθ_lt : θ < 1 / 2 := by
    rw [div_lt_iff₀ hq1_pos]
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have htOp_eq : ∀ x, tOp r p x = (1 + θ * ((q : ℝ) * p x - 1)) / q := by
    intro x
    simp only [tOp, hcard, θ]
    field_simp [hq_pos.ne', hq1_pos.ne']
    ring
  have htOp_pos : ∀ x, 0 < tOp r p x := by
    intro x
    simp only [tOp, hcard]
    have h1px : 0 ≤ 1 - p x := by
      have : p x ≤ ∑ y, p y := Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)
      linarith [hp.2]
    rcases eq_or_lt_of_le (hp.1 x) with h0 | hpx_pos
    · rw [← h0, mul_zero, zero_add, sub_zero, mul_one]
      exact div_pos (by linarith) hq1_pos
    · have h1 : 0 < r * p x := mul_pos hr0 hpx_pos
      have h2 : 0 ≤ (1 - r) * (1 - p x) / ((q : ℝ) - 1) := by
        apply div_nonneg (mul_nonneg (by linarith) h1px) hq1_pos.le
      linarith
  have hkl_sum : (q : ℝ) * klDiv p (tOp r p) =
      ∑ x, ((q : ℝ) * p x * Real.log ((q : ℝ) * p x / (θ * ((q : ℝ) * p x) + 1 - θ)) -
        (1 - θ) * ((q : ℝ) * p x - 1)) := by
    have hsum_u : ∑ x, ((q : ℝ) * p x - 1) = 0 := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, mul_one, Finset.sum_const,
        Finset.card_univ, hcard, nsmul_eq_mul, sub_self]
    rw [klDiv, Finset.mul_sum]
    calc ∑ x, (q : ℝ) * (p x * Real.log (p x / tOp r p x))
        = ∑ x, (q : ℝ) * p x * Real.log ((q : ℝ) * p x / (θ * ((q : ℝ) * p x) + 1 - θ)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [htOp_eq x]
          have hden : θ * ((q : ℝ) * p x) + 1 - θ = 1 + θ * ((q : ℝ) * p x - 1) := by ring
          rw [hden, div_div_eq_mul_div, mul_comm (p x) q, mul_assoc]
      _ = ∑ x, ((q : ℝ) * p x * Real.log ((q : ℝ) * p x / (θ * ((q : ℝ) * p x) + 1 - θ)) -
            (1 - θ) * ((q : ℝ) * p x - 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_u, mul_zero, sub_zero]
  have hdef_sum : (q : ℝ) * deficit p =
      ∑ x, ((q : ℝ) * p x * Real.log ((q : ℝ) * p x) - ((q : ℝ) * p x - 1)) := by
    have hsum_u : ∑ x, ((q : ℝ) * p x - 1) = 0 := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, mul_one, Finset.sum_const,
        Finset.card_univ, hcard, nsmul_eq_mul, sub_self]
    rw [Finset.sum_sub_distrib, hsum_u, sub_zero]
    rw [deficit, ent, hcard, mul_sub]
    have hent_eq : (q : ℝ) * ∑ x, Real.negMulLog (p x) =
        ∑ x, -((q : ℝ) * p x * Real.log (p x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Real.negMulLog]; ring
    have hsum_logq : (q : ℝ) * Real.log q = ∑ x : α, (q : ℝ) * p x * Real.log q := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hp.2, mul_one]
    rw [hsum_logq, hent_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases eq_or_lt_of_le (hp.1 x) with h0 | hpx
    · simp [← h0]
    · rw [Real.log_mul hq_pos.ne' hpx.ne']; ring
  rcases le_or_gt r (1 / (q : ℝ)) with hrq | hrq
  · have hθ_le : θ ≤ 0 := by
      rw [div_nonpos_iff]
      right
      refine ⟨?_, hq1_pos.le⟩
      have := mul_le_mul_of_nonneg_left hrq hq_pos.le
      rw [mul_one_div_cancel hq_pos.ne'] at this
      linarith
    have hcs : 0 ≤ ∑ x : α, ((q : ℝ) * p x ^ 2 - p x) := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
      rw [hp.2, one_pow, Finset.card_univ, hcard] at h1
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2]
      linarith
    have hkl_ge_def : deficit p ≤ klDiv p (tOp r p) := by
      rw [← mul_le_mul_iff_of_pos_left hq_pos, hkl_sum, hdef_sum]
      apply Finset.sum_le_sum
      intro x _
      rcases eq_or_lt_of_le (hp.1 x) with h0 | hpx
      · simp only [← h0, mul_zero, zero_mul, Real.log_zero]
        nlinarith
      · have hden_pos : 0 < θ * ((q : ℝ) * p x) + 1 - θ := by
          have := htOp_pos x
          rw [htOp_eq x] at this
          have h1 := (div_pos_iff_of_pos_right hq_pos).mp this
          linarith
        have hlog_le := Real.log_le_sub_one_of_pos hden_pos
        have hmul := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hq_pos.le (hp.1 x))
        have hsq : 0 ≤ -θ * ((q : ℝ) * p x - 1) ^ 2 :=
          mul_nonneg (neg_nonneg.mpr hθ_le) (sq_nonneg _)
        have hring : -((q : ℝ) * p x * (θ * ((q : ℝ) * p x) + 1 - θ - 1)) -
            (1 - θ) * ((q : ℝ) * p x - 1) =
            -((q : ℝ) * p x - 1) + (-θ * ((q : ℝ) * p x - 1) ^ 2) := by ring
        rw [Real.log_div (mul_pos hq_pos hpx).ne' hden_pos.ne', mul_sub]
        linarith [hmul, hsq, hring]
    have hcoeff : (1 / 484 : ℝ) * (min (Real.log (1 / r)) (Real.log q) / Real.log q) ≤ 1 := by
      have hmin : min (Real.log (1 / r)) (Real.log q) ≤ Real.log q := min_le_right _ _
      have hdiv : min (Real.log (1 / r)) (Real.log q) / Real.log q ≤ 1 :=
        (div_le_one hlogq_pos).mpr hmin
      linarith
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    calc (1 / 484 : ℝ) * (min (Real.log (1 / r)) (Real.log q) / Real.log q) * deficit p
        ≤ 1 * deficit p := mul_le_mul_of_nonneg_right hcoeff (@deficit_nonneg α _ hne p hp)
      _ = deficit p := one_mul _
      _ ≤ klDiv p (tOp r p) := hkl_ge_def
  · have hθ_pos : 0 < θ := by
      rw [div_pos_iff]
      left
      refine ⟨?_, hq1_pos⟩
      have := mul_lt_mul_of_pos_left hrq hq_pos
      rw [mul_one_div_cancel hq_pos.ne'] at this
      linarith
    have hθ_lt_r : θ < r := by
      rw [div_lt_iff₀ hq1_pos]
      nlinarith
    have hlogr_lt_q : Real.log (1 / r) < Real.log q := by
      apply Real.log_lt_log (one_div_pos.mpr hr0)
      rwa [one_div_lt hr0 hq_pos]
    have hmin_eq : min (Real.log (1 / r)) (Real.log q) = Real.log (1 / r) :=
      min_eq_left hlogr_lt_q.le
    rw [hmin_eq, ← mul_le_mul_iff_of_pos_left hq_pos, ← mul_assoc, mul_comm (q : ℝ) _,
      mul_assoc, hkl_sum, hdef_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    set u := (q : ℝ) * p x
    have hu0 : 0 ≤ u := mul_nonneg hq_pos.le (hp.1 x)
    have huq : u ≤ q := by
      have : p x ≤ 1 := by
        have := Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)
        linarith [hp.2]
      nlinarith
    rcases le_or_gt u (10 / θ) with hu10 | hu10
    · have hB := B_nonneg hu0
      have hg := g_ge_B_div_484 hθ_pos hθ_lt hu0 hu10
      have hratio : Real.log (1 / r) / Real.log q ≤ 1 :=
        (div_le_one hlogq_pos).mpr hlogr_lt_q.le
      calc (1 / 484 : ℝ) * (Real.log (1 / r) / Real.log q) * (u * Real.log u - (u - 1))
          ≤ (1 / 484 : ℝ) * 1 * (u * Real.log u - (u - 1)) := by
            gcongr
        _ = (1 / 484 : ℝ) * (u * Real.log u - (u - 1)) := by ring
        _ ≤ u * Real.log (u / (θ * u + 1 - θ)) - (1 - θ) * (u - 1) := hg
    · have hu20 : 20 < u := by
        have : 20 < 10 / θ := by rw [lt_div_iff₀ hθ_pos]; linarith
        linarith
      have hden_pos : 0 < θ * u + 1 - θ := by nlinarith
      have hden_lt : θ * u + 1 - θ < (11 / 10 : ℝ) * (θ * u) := by
        have : 1 - θ < (1 / 10 : ℝ) * (θ * u) := by
          have : 10 < θ * u := (div_lt_iff₀' hθ_pos).mp hu10
          linarith
        linarith
      have hlog_gt : Real.log (1 / θ) - Real.log (11 / 10) <
          Real.log (u / (θ * u + 1 - θ)) := by
        have h1 : (1 / θ) / (11 / 10 : ℝ) < u / (θ * u + 1 - θ) := by
          rw [div_lt_div_iff₀ (by positivity) hden_pos]
          have : (1 / θ) * (θ * u) = u := by field_simp [hθ_pos.ne']
          nlinarith
        have h2 := Real.log_lt_log (by positivity) h1
        rwa [Real.log_div (one_div_ne_zero hθ_pos.ne') (by positivity)] at h2
      have hg_gt : u * (Real.log (1 / θ) - (1 - θ) - Real.log (11 / 10)) <
          u * Real.log (u / (θ * u + 1 - θ)) - (1 - θ) * (u - 1) := by
        have h1 : u * (Real.log (1 / θ) - Real.log (11 / 10)) <
            u * Real.log (u / (θ * u + 1 - θ)) := mul_lt_mul_of_pos_left hlog_gt (by linarith)
        have h2 : (1 - θ) * (u - 1) < (1 - θ) * u := by nlinarith
        linarith
      have hinv_lt : Real.log (1 / r) < Real.log (1 / θ) :=
        Real.log_lt_log (one_div_pos.mpr hr0) (one_div_lt_one_div_of_lt hθ_pos hθ_lt_r)
      have hlog_th := log_inv_theta_bound hθ_pos hθ_lt
      have hB_le : u * Real.log u - (u - 1) ≤ u * Real.log q := B_le_mul_log (by linarith) huq
      calc (1 / 484 : ℝ) * (Real.log (1 / r) / Real.log q) * (u * Real.log u - (u - 1))
          ≤ (1 / 484 : ℝ) * (Real.log (1 / r) / Real.log q) * (u * Real.log q) := by
            gcongr
        _ = (1 / 484 : ℝ) * u * Real.log (1 / r) := by
            field_simp [hlogq_pos.ne']
        _ ≤ (1 / 100 : ℝ) * u * Real.log (1 / θ) := by
            gcongr; norm_num
        _ = u * ((1 / 100 : ℝ) * Real.log (1 / θ)) := by ring
        _ ≤ u * (Real.log (1 / θ) - (1 - θ) - Real.log (11 / 10)) := by gcongr
        _ ≤ u * Real.log (u / (θ * u + 1 - θ)) - (1 - θ) * (u - 1) := hg_gt.le

@[category API, AMS 11]
private noncomputable def convDist {q : ℕ} [NeZero q] (p r : ZMod q → ℝ) (c x : ZMod q) : ℝ :=
  ∑ y, r y * p (x - c * y)

@[category API, AMS 11]
private lemma ent_conv_ge {q : ℕ} [NeZero q] {p r : ZMod q → ℝ}
    (hp : isProb p) (hr : isProb r) (c : ZMod q) : ent p ≤ ent (convDist p r c) := by
  have h1 : ∀ x : ZMod q, ∑ y, r y * Real.negMulLog (p (x - c * y)) ≤
      Real.negMulLog (convDist p r c x) := by
    intro x
    have h2 := Real.concaveOn_negMulLog.le_map_sum
      (fun y _ => hr.1 y) hr.2 (fun y _ => hp.1 (x - c * y))
    simp only [smul_eq_mul] at h2
    exact h2
  calc ent p = ∑ y, r y * ent p := by rw [← Finset.sum_mul, hr.2, one_mul]
    _ = ∑ y, r y * ∑ x, Real.negMulLog (p (x - c * y)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        simp only [ent]
        exact (Equiv.subRight (c * y)).sum_comp (fun z => Real.negMulLog (p z)) |>.symm
    _ = ∑ x, ∑ y, r y * Real.negMulLog (p (x - c * y)) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ x, Real.negMulLog (convDist p r c x) := Finset.sum_le_sum fun x _ => h1 x
    _ = ent (convDist p r c) := rfl

@[category API, AMS 11]
private lemma negMulLog_le_of_le_inv_exp {t B : ℝ} (ht0 : 0 ≤ t) (htB : t ≤ B)
    (hB : B ≤ 1 / Real.exp 1) : Real.negMulLog t ≤ Real.negMulLog B := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [Real.negMulLog_zero]
    exact Real.negMulLog_nonneg (ht0.trans htB) (hB.trans (by
      have := Real.add_one_le_exp (1 : ℝ); rw [one_div, inv_le_one_iff₀]; right; linarith))
  · have hB_pos : 0 < B := ht_pos.trans_le htB
    have hmono : MonotoneOn Real.negMulLog (Set.Ioc 0 (1 / Real.exp 1)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / Real.exp 1))
      · intro s hs
        exact (Real.hasDerivAt_negMulLog hs.1.ne').continuousAt.continuousWithinAt
      · rw [interior_Ioc]
        intro s hs
        exact (Real.hasDerivAt_negMulLog hs.1.ne').differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]
        intro s hs
        rw [(Real.hasDerivAt_negMulLog hs.1.ne').deriv]
        have hs_le : s ≤ (Real.exp 1)⁻¹ := by simpa [one_div] using hs.2.le
        have hlog : Real.log s ≤ -1 := by
          calc Real.log s ≤ Real.log ((Real.exp 1)⁻¹) := Real.log_le_log hs.1 hs_le
            _ = -1 := by rw [Real.log_inv, Real.log_exp]
        linarith
    exact hmono ⟨ht_pos, htB.trans hB⟩ ⟨hB_pos, hB⟩ htB

@[category API, AMS 11]
private lemma convexOn_neg_log_affine {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ConvexOn ℝ (Set.Ici 0) (fun t => - Real.log (a + b * t)) := by
  refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv => ?_⟩
  have h1 : 0 < a + b * x := by nlinarith [Set.mem_Ici.mp hx]
  have h2 : 0 < a + b * y := by nlinarith [Set.mem_Ici.mp hy]
  simp only [smul_eq_mul]
  have hz : 0 < a + b * (u * x + v * y) := by
    have heq : u * (a + b * x) + v * (a + b * y) = a + b * (u * x + v * y) := by
      calc u * (a + b * x) + v * (a + b * y) = (u + v) * a + b * (u * x + v * y) := by ring
        _ = a + b * (u * x + v * y) := by rw [huv, one_mul]
    rw [← heq]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [zero_add] at huv; rw [huv]; simpa using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos h1) (mul_nonneg hv h2.le)
  have hx_le := Real.log_le_sub_one_of_pos (div_pos h1 hz)
  have hy_le := Real.log_le_sub_one_of_pos (div_pos h2 hz)
  rw [Real.log_div h1.ne' hz.ne'] at hx_le
  rw [Real.log_div h2.ne' hz.ne'] at hy_le
  have hux := mul_le_mul_of_nonneg_left hx_le hu
  have hvy := mul_le_mul_of_nonneg_left hy_le hv
  have hsum_eq : u * ((a + b * x) / (a + b * (u * x + v * y)) - 1) +
      v * ((a + b * y) / (a + b * (u * x + v * y)) - 1) = 0 := by
    have : u * (a + b * x) + v * (a + b * y) = a + b * (u * x + v * y) := by
      calc u * (a + b * x) + v * (a + b * y) = (u + v) * a + b * (u * x + v * y) := by ring
        _ = a + b * (u * x + v * y) := by rw [huv, one_mul]
    field_simp [hz.ne']
    nlinarith
  have hcomb : u * Real.log (a + b * x) + v * Real.log (a + b * y) ≤
      Real.log (a + b * (u * x + v * y)) := by
    have : (u + v) * Real.log (a + b * (u * x + v * y)) = Real.log (a + b * (u * x + v * y)) := by
      rw [huv, one_mul]
    linarith
  linarith

@[category API, AMS 11]
private lemma klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ} (hp : isProb p)
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x ≤ 1) (hq_pos : ∀ x, 0 < p x → 0 < q x) :
    0 ≤ klDiv p q := by
  have h1 : ∀ x, p x - q x ≤ p x * Real.log (p x / q x) := by
    intro x
    rcases eq_or_lt_of_le (hp.1 x) with h0 | hpx
    · simp [← h0, hq_nn x]
    · have hqx := hq_pos x hpx
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqx hpx)
      have hmul := mul_le_mul_of_nonneg_left hlog hpx.le
      rw [Real.log_div hqx.ne' hpx.ne', mul_sub, mul_sub (p x), mul_div_cancel₀ _ hpx.ne',
        mul_one] at hmul
      rw [Real.log_div hpx.ne' hqx.ne']
      linarith
  calc (0 : ℝ) ≤ ∑ x, (p x - q x) := by
        rw [Finset.sum_sub_distrib, hp.2]; linarith
    _ ≤ klDiv p q := Finset.sum_le_sum fun x _ => h1 x

@[category API, AMS 11]
private lemma fq_dilation_entropy_gain {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q)
    {p r W : ZMod q → ℝ} (hp : isProb p) (hr : isProb r)
    (hW0 : W 0 = 0) (hW_nn : ∀ c, 0 ≤ W c)
    {cdil : ℝ} (hcdil0 : 0 ≤ cdil) (hW_low : ∀ c ≠ 0, cdil / ((q : ℝ) - 1) ≤ W c) :
    (cdil / 2420 : ℝ) * ((ent r - 5 * Real.log q / q) / Real.log q) * deficit p ≤
      ∑ c, W c * (ent (convDist p r c) - ent p) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hdef_nn : 0 ≤ deficit p := deficit_nonneg hp
  by_cases hr1 : ∃ y, r y = 1
  · obtain ⟨y₀, hy₀⟩ := hr1
    have hr_other : ∀ y ≠ y₀, r y = 0 := by
      intro y hy
      have hle : r y + r y₀ ≤ ∑ z, r z := by
        rw [← Finset.sum_pair hy]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => hr.1 z)
      linarith [hr.1 y, hr.2]
    have hent_r : ent r = 0 := by
      simp only [ent]
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y = y₀
      · subst hy; simp [hy₀]
      · simp [hr_other y hy]
    have hLHS : (cdil / 2420 : ℝ) * ((ent r - 5 * Real.log q / q) / Real.log q) *
        deficit p ≤ 0 := by
      rw [hent_r, zero_sub]
      apply mul_nonpos_of_nonpos_of_nonneg _ hdef_nn
      apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg hcdil0 (by norm_num))
      have h5lq : 0 ≤ 5 * Real.log q / q := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlogq_pos.le
    have hRHS : 0 ≤ ∑ c, W c * (ent (convDist p r c) - ent p) := by
      apply Finset.sum_nonneg
      intro c _
      exact mul_nonneg (hW_nn c) (sub_nonneg.mpr (ent_conv_ge hp hr c))
    linarith
  · push Not at hr1
    have hr_lt1 : ∀ y, r y < 1 := fun y => lt_of_le_of_ne (by
      have := Finset.single_le_sum (fun z _ => hr.1 z) (Finset.mem_univ y)
      linarith [hr.2]) (hr1 y)
    have hW_red : cdil / ((q : ℝ) - 1) * ∑ c ∈ Finset.univ.erase 0, (ent (convDist p r c) - ent p) ≤
        ∑ c, W c * (ent (convDist p r c) - ent p) := by
      rw [Finset.mul_sum]
      calc ∑ c ∈ Finset.univ.erase 0, cdil / ((q : ℝ) - 1) * (ent (convDist p r c) - ent p)
          ≤ ∑ c ∈ Finset.univ.erase 0, W c * (ent (convDist p r c) - ent p) := by
            apply Finset.sum_le_sum
            intro c hc
            have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
            exact mul_le_mul_of_nonneg_right (hW_low c hc0) (sub_nonneg.mpr (ent_conv_ge hp hr c))
        _ = ∑ c, W c * (ent (convDist p r c) - ent p) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), hW0, zero_mul, zero_add]
    -- Exact identity and Jensen over c ≠ 0:
    let tc : ZMod q → ZMod q → ZMod q → ℝ := fun c x' y =>
      (∑ z ∈ Finset.univ.erase y, r z * p (x' + c * (y - z))) / (1 - r y)
    have htc_nn : ∀ c x' y, 0 ≤ tc c x' y := fun c x' y =>
      div_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (hr.1 z) (hp.1 _))
        (by linarith [hr_lt1 y])
    have hconv_eq : ∀ c x' y, convDist p r c (x' + c * y) = r y * p x' + (1 - r y) * tc c x' y := by
      intro c x' y
      simp only [convDist, tc]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
      have h1 : x' + c * y - c * y = x' := by ring
      rw [h1, mul_div_cancel₀ _ (by linarith [hr_lt1 y])]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 2; ring
    have htc_avg : ∀ x' y,
        ∑ c ∈ Finset.univ.erase 0, (1 / ((q : ℝ) - 1)) * tc c x' y =
          (1 - p x') / ((q : ℝ) - 1) := by
      intro x' y
      rw [← Finset.mul_sum]
      have hsum_c : ∑ c ∈ Finset.univ.erase 0, tc c x' y =
          (∑ z ∈ Finset.univ.erase y, r z * ∑ c ∈ Finset.univ.erase 0, p (x' + c * (y - z))) /
            (1 - r y) := by
        simp only [tc, ← Finset.sum_div]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
      have hinner : ∀ z ∈ Finset.univ.erase y,
          ∑ c ∈ Finset.univ.erase 0, p (x' + c * (y - z)) = 1 - p x' := by
        intro z hz
        have hyz : y - z ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm
        let e : ZMod q ≃ ZMod q :=
          ⟨fun c => x' + c * (y - z), fun w => (w - x') * (y - z)⁻¹,
            fun c => by simp [mul_assoc, mul_inv_cancel₀ hyz],
            fun w => by simp [mul_assoc, inv_mul_cancel₀ hyz]⟩
        have hsum_all : ∑ c : ZMod q, p (x' + c * (y - z)) = 1 := by
          simpa [e] using e.sum_comp p |>.trans hp.2
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q))] at hsum_all
        simp only [zero_mul, add_zero] at hsum_all
        linarith
      rw [hsum_c]
      have hsum_r : ∑ z ∈ Finset.univ.erase y, r z = 1 - r y := by
        have := Finset.add_sum_erase Finset.univ r (Finset.mem_univ y)
        linarith [hr.2]
      have hsum_c_val : (∑ z ∈ Finset.univ.erase y,
          r z * ∑ c ∈ Finset.univ.erase 0, p (x' + c * (y - z))) / (1 - r y) = 1 - p x' := by
        calc (∑ z ∈ Finset.univ.erase y, r z * ∑ c ∈ Finset.univ.erase 0, p (x' + c * (y - z))) /
              (1 - r y)
            = (∑ z ∈ Finset.univ.erase y, r z * (1 - p x')) / (1 - r y) := by
              congr 1; refine Finset.sum_congr rfl fun z hz => by rw [hinner z hz]
          _ = ((1 - r y) * (1 - p x')) / (1 - r y) := by
              rw [← Finset.sum_mul, hsum_r]
          _ = 1 - p x' := mul_div_cancel_left₀ _ (by linarith [hr_lt1 y])
      rw [hsum_c_val, mul_comm, ← div_eq_mul_one_div]
    have havg_kl : ∑ y, r y * klDiv p (tOp (r y) p) ≤
        (1 / ((q : ℝ) - 1)) * ∑ c ∈ Finset.univ.erase 0, (ent (convDist p r c) - ent p) := by
      -- First express ent (convDist p r c) - ent p for each c
      have hstep : ∀ c, ent (convDist p r c) - ent p =
          ∑ y, r y * ∑ x', p x' * Real.log (p x' / (r y * p x' + (1 - r y) * tc c x' y)) := by
        intro c
        have hc1 : ent (convDist p r c) =
            ∑ y, r y * ∑ x', p x' * (- Real.log (convDist p r c (x' + c * y))) := by
          simp only [ent, Real.negMulLog]
          calc ∑ x, -convDist p r c x * Real.log (convDist p r c x)
              = ∑ x, ∑ y, r y * (p (x - c * y) * (- Real.log (convDist p r c x))) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                simp only [convDist]
                rw [neg_mul_comm, Finset.sum_mul]
                refine Finset.sum_congr rfl fun y _ => by ring
            _ = ∑ y, r y * ∑ x, p (x - c * y) * (- Real.log (convDist p r c x)) := by
                rw [Finset.sum_comm]; simp only [Finset.mul_sum]
            _ = ∑ y, r y * ∑ x', p x' * (- Real.log (convDist p r c (x' + c * y))) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                congr 1
                let e : ZMod q ≃ ZMod q := Equiv.addRight (c * y)
                simpa [e] using (e.sum_comp (fun x =>
                  p (x - c * y) * (- Real.log (convDist p r c x)))).symm
        have hc2 : ent p = ∑ y, r y * ∑ x', p x' * (- Real.log (p x')) := by
          simp only [ent, Real.negMulLog]
          rw [← Finset.sum_mul, hr.2, one_mul]
          refine Finset.sum_congr rfl fun x' _ => by ring
        rw [hc1, hc2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases eq_or_lt_of_le (hr.1 y) with hry0 | hry_pos
        · simp [← hry0]
        · rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [← mul_sub, hconv_eq c x' y]
          rcases eq_or_lt_of_le (hp.1 x') with h0 | hpx
          · simp [← h0]
          · have hpos_den : 0 < r y * p x' + (1 - r y) * tc c x' y := by
              have h1 : 0 < r y * p x' := mul_pos hry_pos hpx
              have h2 : 0 ≤ (1 - r y) * tc c x' y :=
                mul_nonneg (by linarith [hr_lt1 y]) (htc_nn c x' y)
              linarith
            rw [Real.log_div hpx.ne' hpos_den.ne']
            ring
      have hcard_er : (Finset.univ.erase (0 : ZMod q)).card = q - 1 := by
        simp [ZMod.card]
      have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      have hsum_w : ∑ _c ∈ Finset.univ.erase (0 : ZMod q), (1 / ((q : ℝ) - 1)) = 1 := by
        simp [hcard_er, hq1_cast, hq1_pos.ne']
      calc ∑ y, r y * klDiv p (tOp (r y) p)
          = ∑ y, r y * ∑ x', p x' * Real.log (p x' / tOp (r y) p x') := rfl
        _ ≤ ∑ y, r y * ∑ x', p x' *
              ∑ c ∈ Finset.univ.erase 0, (1 / ((q : ℝ) - 1)) *
                Real.log (p x' / (r y * p x' + (1 - r y) * tc c x' y)) := by
            apply Finset.sum_le_sum
            intro y _
            rcases eq_or_lt_of_le (hr.1 y) with hry0 | hry_pos
            · simp [← hry0]
            · apply mul_le_mul_of_nonneg_left _ (hr.1 y)
              apply Finset.sum_le_sum
              intro x' _
              rcases eq_or_lt_of_le (hp.1 x') with h0 | hpx
              · simp [← h0]
              · apply mul_le_mul_of_nonneg_left _ (hp.1 x')
                have hconv_f := (convexOn_neg_log_affine (mul_pos hry_pos hpx)
                  (by linarith [hr_lt1 y] : 0 ≤ 1 - r y)).map_sum_le
                  (fun _ _ => div_nonneg zero_le_one hq1_pos.le) hsum_w
                  (fun c _ => Set.mem_Ici.mpr (htc_nn c x' y))
                simp only [smul_eq_mul] at hconv_f
                rw [htc_avg x' y] at hconv_f
                have htOp_eq : r y * p x' + (1 - r y) * ((1 - p x') / ((q : ℝ) - 1)) =
                    tOp (r y) p x' := by
                  simp only [tOp, ZMod.card]; ring
                rw [htOp_eq] at hconv_f
                have htOp_pos : 0 < tOp (r y) p x' := by
                  rw [← htOp_eq]
                  have h1 : 0 < r y * p x' := mul_pos hry_pos hpx
                  have h2 : 0 ≤ (1 - r y) * ((1 - p x') / ((q : ℝ) - 1)) := by
                    have h1px : 0 ≤ 1 - p x' := by
                      have := Finset.single_le_sum (fun z _ => hp.1 z) (Finset.mem_univ x')
                      linarith [hp.2]
                    exact mul_nonneg (by linarith [hr_lt1 y]) (div_nonneg h1px hq1_pos.le)
                  linarith
                have hlog_eq : ∑ c ∈ Finset.univ.erase 0, (1 / ((q : ℝ) - 1)) *
                    Real.log (p x' / (r y * p x' + (1 - r y) * tc c x' y)) =
                    Real.log (p x') + ∑ c ∈ Finset.univ.erase 0, (1 / ((q : ℝ) - 1)) *
                      (- Real.log (r y * p x' + (1 - r y) * tc c x' y)) := by
                  have h1 : Real.log (p x') = ∑ _c ∈ Finset.univ.erase (0 : ZMod q),
                      (1 / ((q : ℝ) - 1)) * Real.log (p x') := by
                    rw [← Finset.sum_mul, hsum_w, one_mul]
                  rw [h1, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun c _ => ?_
                  have hden : 0 < r y * p x' + (1 - r y) * tc c x' y := by
                    have h1' : 0 < r y * p x' := mul_pos hry_pos hpx
                    have h2' : 0 ≤ (1 - r y) * tc c x' y :=
                      mul_nonneg (by linarith [hr_lt1 y]) (htc_nn c x' y)
                    linarith
                  rw [Real.log_div hpx.ne' hden.ne']; ring
                rw [hlog_eq, Real.log_div hpx.ne' htOp_pos.ne']
                linarith
        _ = (1 / ((q : ℝ) - 1)) * ∑ c ∈ Finset.univ.erase 0,
              (ent (convDist p r c) - ent p) := by
            simp only [hstep, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ => ?_
            refine Finset.sum_congr rfl fun c _ => by ring
    have hq_ge3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hinv_q2_le : (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / Real.exp 1 := by
      rw [one_div_le_one_div (by positivity) (Real.exp_pos 1)]
      have hexp1 : Real.exp 1 ≤ 3 := by
        have := Real.exp_one_lt_d9; linarith
      nlinarith
    have htail_bound : ∀ y : ZMod q, r y < 1 / (q : ℝ) ^ 2 →
        Real.negMulLog (r y) ≤ 2 * Real.log q / (q : ℝ) ^ 2 := by
      intro y hy
      have h1 := negMulLog_le_of_le_inv_exp (hr.1 y) hy.le hinv_q2_le
      have h2 : Real.negMulLog (1 / (q : ℝ) ^ 2) = 2 * Real.log q / (q : ℝ) ^ 2 := by
        rw [Real.negMulLog, one_div, Real.log_inv, Real.log_pow]
        push_cast; ring
      linarith
    have hgood_bound : ∀ y : ZMod q, 1 / (q : ℝ) ^ 2 ≤ r y → r y ≤ 1 / 2 →
        Real.negMulLog (r y) ≤ 2 * (r y * min (Real.log (1 / r y)) (Real.log q)) := by
      intro y hy1 hy2
      have hry_pos : 0 < r y := lt_of_lt_of_le (by positivity) hy1
      rw [Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv, ← one_div]
      rcases le_or_gt (Real.log (1 / r y)) (Real.log q) with hmin | hmin
      · rw [min_eq_left hmin]
        have : 0 ≤ r y * Real.log (1 / r y) := mul_nonneg hry_pos.le
          (Real.log_nonneg (by rw [le_one_div one_pos hry_pos]; linarith))
        linarith
      · rw [min_eq_right hmin.le]
        have hlog_le : Real.log (1 / r y) ≤ 2 * Real.log q := by
          have h1 : 1 / r y ≤ (q : ℝ) ^ 2 := by
            rw [one_div_le hry_pos (by positivity)]; exact hy1
          calc Real.log (1 / r y) ≤ Real.log ((q : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
            _ = 2 * Real.log q := by rw [Real.log_pow]; push_cast; ring
        have := mul_le_mul_of_nonneg_left hlog_le hry_pos.le
        linarith
    have hkl_lower : (1 / 2420 : ℝ) * ((ent r - 5 * Real.log q / q) / Real.log q) * deficit p ≤
        ∑ y, r y * klDiv p (tOp (r y) p) := by
      by_cases hmax : ∀ y, r y ≤ 1 / 2
      · have hsum_min : (1 / 2 : ℝ) * (ent r - 2 * Real.log q / q) ≤
            ∑ y, r y * min (Real.log (1 / r y)) (Real.log q) := by
          have hsplit : ent r ≤ 2 * Real.log q / q +
              2 * ∑ y, r y * min (Real.log (1 / r y)) (Real.log q) := by
            calc ent r = ∑ y, Real.negMulLog (r y) := rfl
              _ ≤ ∑ y, (2 * Real.log q / (q : ℝ) ^ 2 +
                    2 * (r y * min (Real.log (1 / r y)) (Real.log q))) := by
                  apply Finset.sum_le_sum
                  intro y _
                  by_cases hy : r y < 1 / (q : ℝ) ^ 2
                  · have h1 := htail_bound y hy
                    have h2 : 0 ≤ r y * min (Real.log (1 / r y)) (Real.log q) := by
                      rcases eq_or_lt_of_le (hr.1 y) with h0 | hry_pos
                      · simp [← h0]
                      · exact mul_nonneg hry_pos.le (le_min
                          (Real.log_nonneg (by rw [le_one_div one_pos hry_pos]; linarith [hmax y]))
                          hlogq_pos.le)
                    linarith
                  · push Not at hy
                    have h1 := hgood_bound y hy (hmax y)
                    have h2 : 0 ≤ 2 * Real.log q / (q : ℝ) ^ 2 := by positivity
                    linarith
              _ = (q : ℝ) * (2 * Real.log q / (q : ℝ) ^ 2) +
                    2 * ∑ y, r y * min (Real.log (1 / r y)) (Real.log q) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
                    nsmul_eq_mul, ← Finset.mul_sum]
              _ = 2 * Real.log q / q + 2 * ∑ y, r y * min (Real.log (1 / r y)) (Real.log q) := by
                  field_simp [hq_pos.ne']
          linarith
        have hkl_y : (1 / 484 : ℝ) * (∑ y, r y * min (Real.log (1 / r y)) (Real.log q)) /
            Real.log q *
            deficit p ≤ ∑ y, r y * klDiv p (tOp (r y) p) := by
          rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
          apply Finset.sum_le_sum
          intro y _
          rcases eq_or_lt_of_le (hr.1 y) with hry0 | hry_pos
          · simp [← hry0]
          · have hpt := pointwise_kl_contraction (ZMod.card q) hq hp hry_pos (hmax y)
            have hmul := mul_le_mul_of_nonneg_left hpt hry_pos.le
            calc (1 / 484 : ℝ) * (r y * min (Real.log (1 / r y)) (Real.log q)) /
                  Real.log q * deficit p
                = r y * ((1 / 484 : ℝ) * (min (Real.log (1 / r y)) (Real.log q) / Real.log q) *
                    deficit p) := by ring
              _ ≤ r y * klDiv p (tOp (r y) p) := hmul
        have hle_const : (1 / 2420 : ℝ) * ((ent r - 5 * Real.log q / q) / Real.log q) * deficit p ≤
            (1 / 484 : ℝ) * (∑ y, r y * min (Real.log (1 / r y)) (Real.log q)) / Real.log q *
              deficit p := by
          have hent_r_nn : 0 ≤ ent r := Finset.sum_nonneg fun y _ =>
            Real.negMulLog_nonneg (hr.1 y) (by
              have := Finset.single_le_sum (fun z _ => hr.1 z) (Finset.mem_univ y)
              linarith [hr.2])
          have h1 : (ent r - 5 * Real.log q / q) / 5 ≤
              (1 / 2 : ℝ) * (ent r - 2 * Real.log q / q) := by
            have heq1 : (ent r - 5 * Real.log q / q) / 5 = ent r / 5 - Real.log q / q := by ring
            have heq2 : (1 / 2 : ℝ) * (ent r - 2 * Real.log q / q) =
                ent r / 2 - Real.log q / q := by ring
            linarith
          have h2 : (1 / 2420 : ℝ) * (ent r - 5 * Real.log q / q) ≤
              (1 / 484 : ℝ) * (∑ y, r y * min (Real.log (1 / r y)) (Real.log q)) := by
            linarith
          have h3 : (1 / 2420 : ℝ) * ((ent r - 5 * Real.log q / q) / Real.log q) ≤
              (1 / 484 : ℝ) * (∑ y, r y * min (Real.log (1 / r y)) (Real.log q)) / Real.log q := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right h2 hlogq_pos.le
          exact mul_le_mul_of_nonneg_right h3 hdef_nn
        exact hle_const.trans hkl_y
      · push Not at hmax
        obtain ⟨y₀, hy₀⟩ := hmax
        set eps : ℝ := 1 - r y₀
        have heps_pos : 0 < eps := by linarith [hr_lt1 y₀]
        have heps_lt : eps < 1 / 2 := by linarith
        have hy_other : ∀ y ≠ y₀, r y ≤ eps := by
          intro y hy
          have h1 : r y + r y₀ ≤ ∑ z, r z := by
            rw [← Finset.sum_pair hy]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => hr.1 z)
          linarith [hr.2]
        have hsum_eps : ∑ y ∈ Finset.univ.erase y₀, r y = eps := by
          have := Finset.add_sum_erase Finset.univ r (Finset.mem_univ y₀)
          linarith [hr.2]
        have hneg_y0 : Real.negMulLog (r y₀) ≤ eps := by
          rw [Real.negMulLog]
          have hry0_pos : 0 < r y₀ := by linarith
          have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hry0_pos)
          rw [one_div, Real.log_inv] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 hry0_pos.le
          rw [mul_sub, mul_inv_cancel₀ hry0_pos.ne', mul_one] at h2
          linarith
        have heps_le_ent : eps * Real.log 2 ≤ ∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y) := by
          calc eps * Real.log 2 = ∑ y ∈ Finset.univ.erase y₀, r y * Real.log 2 := by
                rw [← Finset.sum_mul, hsum_eps]
            _ ≤ ∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y) := by
                apply Finset.sum_le_sum
                intro y hy
                have hy_ne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
                rcases eq_or_lt_of_le (hr.1 y) with hry0 | hry_pos
                · simp [← hry0]
                · rw [Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv, ← one_div]
                  apply mul_le_mul_of_nonneg_left _ hry_pos.le
                  apply Real.log_le_log (by norm_num)
                  rw [le_one_div (by norm_num) hry_pos]
                  linarith [hy_other y hy_ne]
        have hent_bound : ent r ≤
            (5 / 2 : ℝ) * ∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y) := by
          have hent_eq : ent r = Real.negMulLog (r y₀) +
              ∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y) := by
            simp only [ent]
            exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀)).symm
          have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have h1 : eps ≤ (3 / 2 : ℝ) * ∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y) := by
            nlinarith
          linarith
        have hsum_min_other : (1 / 2 : ℝ) * (∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y) -
              2 * Real.log q / q) ≤
            ∑ y ∈ Finset.univ.erase y₀, r y * min (Real.log (1 / r y)) (Real.log q) := by
          have hsplit : ∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y) ≤ 2 * Real.log q / q +
              2 * ∑ y ∈ Finset.univ.erase y₀, r y * min (Real.log (1 / r y)) (Real.log q) := by
            calc ∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y)
                ≤ ∑ y ∈ Finset.univ.erase y₀, (2 * Real.log q / (q : ℝ) ^ 2 +
                    2 * (r y * min (Real.log (1 / r y)) (Real.log q))) := by
                  apply Finset.sum_le_sum
                  intro y hy
                  have hy_ne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
                  by_cases hlt : r y < 1 / (q : ℝ) ^ 2
                  · have h1 := htail_bound y hlt
                    have h2 : 0 ≤ r y * min (Real.log (1 / r y)) (Real.log q) := by
                      rcases eq_or_lt_of_le (hr.1 y) with h0 | hry_pos
                      · simp [← h0]
                      · exact mul_nonneg hry_pos.le (le_min
                          (Real.log_nonneg (by
                            rw [le_one_div one_pos hry_pos]; linarith [hy_other y hy_ne]))
                          hlogq_pos.le)
                    linarith
                  · push Not at hlt
                    have h1 := hgood_bound y hlt ((hy_other y hy_ne).trans heps_lt.le)
                    have h2 : 0 ≤ 2 * Real.log q / (q : ℝ) ^ 2 := by positivity
                    linarith
              _ ≤ (q : ℝ) * (2 * Real.log q / (q : ℝ) ^ 2) +
                    2 * ∑ y ∈ Finset.univ.erase y₀,
                      r y * min (Real.log (1 / r y)) (Real.log q) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
                  gcongr
                  have hle_q : (Finset.univ.erase y₀).card ≤ q := by
                    calc (Finset.univ.erase y₀).card ≤ (Finset.univ : Finset (ZMod q)).card :=
                          Finset.card_erase_le
                      _ = q := ZMod.card q
                  exact_mod_cast hle_q
              _ = 2 * Real.log q / q +
                    2 * ∑ y ∈ Finset.univ.erase y₀,
                      r y * min (Real.log (1 / r y)) (Real.log q) := by
                  field_simp [hq_pos.ne']
          linarith
        have hkl_other : (1 / 484 : ℝ) * (∑ y ∈ Finset.univ.erase y₀,
              r y * min (Real.log (1 / r y)) (Real.log q)) / Real.log q * deficit p ≤
            ∑ y, r y * klDiv p (tOp (r y) p) := by
          have hsub_sum : ∑ y ∈ Finset.univ.erase y₀, r y * klDiv p (tOp (r y) p) ≤
              ∑ y, r y * klDiv p (tOp (r y) p) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀)]
            have hkl0 : 0 ≤ r y₀ * klDiv p (tOp (r y₀) p) := by
              apply mul_nonneg (hr.1 y₀)
              apply klDiv_nonneg hp
              · intro x
                simp only [tOp, ZMod.card]
                have h1px : 0 ≤ 1 - p x := by
                  have := Finset.single_le_sum (fun z _ => hp.1 z) (Finset.mem_univ x)
                  linarith [hp.2]
                exact add_nonneg (mul_nonneg (hr.1 y₀) (hp.1 x))
                  (div_nonneg (mul_nonneg (by linarith [hr_lt1 y₀]) h1px) hq1_pos.le)
              · simp only [tOp, ZMod.card, Finset.sum_add_distrib, ← Finset.sum_div,
                  ← Finset.mul_sum, hp.2, mul_one]
                have hsum1 : ∑ x : ZMod q, (1 - p x) = (q : ℝ) - 1 := by
                  simp [Finset.sum_sub_distrib, hp.2, ZMod.card]
                rw [hsum1, mul_div_cancel_right₀ _ hq1_pos.ne']
                linarith
              · intro x hpx
                simp only [tOp, ZMod.card]
                have h1 : 0 < r y₀ * p x := mul_pos (by linarith) hpx
                have h1px : 0 ≤ 1 - p x := by
                  have := Finset.single_le_sum (fun z _ => hp.1 z) (Finset.mem_univ x)
                  linarith [hp.2]
                have h2 : 0 ≤ (1 - r y₀) * (1 - p x) / ((q : ℝ) - 1) :=
                  div_nonneg (mul_nonneg (by linarith [hr_lt1 y₀]) h1px) hq1_pos.le
                linarith
            linarith
          have hkl_y : (1 / 484 : ℝ) * (∑ y ∈ Finset.univ.erase y₀,
                r y * min (Real.log (1 / r y)) (Real.log q)) / Real.log q * deficit p ≤
              ∑ y ∈ Finset.univ.erase y₀, r y * klDiv p (tOp (r y) p) := by
            rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
            apply Finset.sum_le_sum
            intro y hy
            have hy_ne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
            rcases eq_or_lt_of_le (hr.1 y) with hry0 | hry_pos
            · simp [← hry0]
            · have hpt := pointwise_kl_contraction (ZMod.card q) hq hp hry_pos
                ((hy_other y hy_ne).trans heps_lt.le)
              have hmul := mul_le_mul_of_nonneg_left hpt hry_pos.le
              calc (1 / 484 : ℝ) * (r y * min (Real.log (1 / r y)) (Real.log q)) /
                    Real.log q * deficit p
                  = r y * ((1 / 484 : ℝ) * (min (Real.log (1 / r y)) (Real.log q) / Real.log q) *
                      deficit p) := by ring
                _ ≤ r y * klDiv p (tOp (r y) p) := hmul
          exact hkl_y.trans hsub_sum
        have hle_const : (1 / 2420 : ℝ) * ((ent r - 5 * Real.log q / q) / Real.log q) * deficit p ≤
            (1 / 484 : ℝ) * (∑ y ∈ Finset.univ.erase y₀,
              r y * min (Real.log (1 / r y)) (Real.log q)) / Real.log q * deficit p := by
          have hother_nn : 0 ≤ ∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y) :=
            Finset.sum_nonneg fun y _ => Real.negMulLog_nonneg (hr.1 y) (by
              have := Finset.single_le_sum (fun z _ => hr.1 z) (Finset.mem_univ y)
              linarith [hr.2])
          have h1 : (ent r - 5 * Real.log q / q) / 5 ≤
              (1 / 2 : ℝ) * (∑ y ∈ Finset.univ.erase y₀,
                Real.negMulLog (r y) - 2 * Real.log q / q) := by
            have heq1 : (ent r - 5 * Real.log q / q) / 5 = ent r / 5 - Real.log q / q := by ring
            have heq2 : (1 / 2 : ℝ) * (∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y) -
                2 * Real.log q / q) =
                (∑ y ∈ Finset.univ.erase y₀, Real.negMulLog (r y)) / 2 - Real.log q / q := by ring
            linarith
          have h2 : (1 / 2420 : ℝ) * (ent r - 5 * Real.log q / q) ≤
              (1 / 484 : ℝ) * (∑ y ∈ Finset.univ.erase y₀,
                r y * min (Real.log (1 / r y)) (Real.log q)) := by
            linarith
          have h3 : (1 / 2420 : ℝ) * ((ent r - 5 * Real.log q / q) / Real.log q) ≤
              (1 / 484 : ℝ) * (∑ y ∈ Finset.univ.erase y₀,
                r y * min (Real.log (1 / r y)) (Real.log q)) / Real.log q := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right h2 hlogq_pos.le
          exact mul_le_mul_of_nonneg_right h3 hdef_nn
        exact hle_const.trans hkl_other
    calc (cdil / 2420 : ℝ) * ((ent r - 5 * Real.log q / q) / Real.log q) * deficit p
        = cdil * ((1 / 2420 : ℝ) * ((ent r - 5 * Real.log q / q) / Real.log q) *
            deficit p) := by ring
      _ ≤ cdil * (∑ y, r y * klDiv p (tOp (r y) p)) := mul_le_mul_of_nonneg_left hkl_lower hcdil0
      _ ≤ cdil * ((1 / ((q : ℝ) - 1)) *
            ∑ c ∈ Finset.univ.erase 0, (ent (convDist p r c) - ent p)) :=
          mul_le_mul_of_nonneg_left havg_kl hcdil0
      _ = cdil / ((q : ℝ) - 1) *
            ∑ c ∈ Finset.univ.erase 0, (ent (convDist p r c) - ent p) := by ring
      _ ≤ ∑ c, W c * (ent (convDist p r c) - ent p) := hW_red

/- ### Section 4a: Binary Entropy and Bitwise Chain Rule on `ZMod (2 ^ k)` -/

@[category API, AMS 11]
private noncomputable def binEnt (p : ℝ) : ℝ :=
  Real.negMulLog p + Real.negMulLog (1 - p)

@[category API, AMS 11]
private lemma binEnt_symm (p : ℝ) : binEnt (1 - p) = binEnt p := by
  simp only [binEnt, sub_sub_cancel, add_comm]

@[category API, AMS 11]
private lemma binEnt_half : binEnt (1 / 2) = Real.log 2 := by
  simp only [binEnt, Real.negMulLog]
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h, one_div, Real.log_inv]
  ring

@[category API, AMS 11]
private lemma negMulLog_concave {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.negMulLog a + t * Real.negMulLog b ≤
      Real.negMulLog ((1 - t) * a + t * b) := by
  set c := (1 - t) * a + t * b
  have hc0 : 0 ≤ c := by nlinarith
  rcases eq_or_lt_of_le hc0 with hc | hc
  · have hta : (1 - t) * a = 0 := by nlinarith
    have htb : t * b = 0 := by nlinarith
    have ha0 : 1 - t = 0 ∨ a = 0 := mul_eq_zero.mp hta
    have hb0 : t = 0 ∨ b = 0 := mul_eq_zero.mp htb
    rw [← hc, Real.negMulLog_zero]
    rcases ha0 with h | h <;> rcases hb0 with h' | h'
    · exfalso; linarith
    · simp [h, h']
    · simp [h, h']
    · simp [h, h']
  · have hpt : ∀ x : ℝ, 0 ≤ x → Real.negMulLog x - x * (-Real.log c) ≤ c - x := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp [hc0]
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hc hx_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
        rw [Real.log_div hc.ne' hx_pos.ne', mul_sub, mul_sub_one,
          mul_div_cancel₀ _ hx_pos.ne'] at hmul
        simp only [Real.negMulLog]
        linarith
    have h1 := mul_le_mul_of_nonneg_left (hpt a ha) (by linarith : 0 ≤ 1 - t)
    have h2 := mul_le_mul_of_nonneg_left (hpt b hb) ht0
    have hsum : (1 - t) * (c - a) + t * (c - b) = 0 := by
      dsimp [c]; ring
    have hc_eq : Real.negMulLog c = -((1 - t) * a + t * b) * Real.log c := by
      simp only [Real.negMulLog, c]
    linarith

@[category API, AMS 11]
private lemma binEnt_concave {p₁ p₂ t : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * binEnt p₁ + t * binEnt p₂ ≤ binEnt ((1 - t) * p₁ + t * p₂) := by
  have h1 := negMulLog_concave hp₁0 hp₂0 ht0 ht1
  have h2 := negMulLog_concave (sub_nonneg.mpr hp₁1) (sub_nonneg.mpr hp₂1) ht0 ht1
  have hlin : (1 - t) * (1 - p₁) + t * (1 - p₂) = 1 - ((1 - t) * p₁ + t * p₂) := by ring
  rw [hlin] at h2
  simp only [binEnt]
  linarith

@[category API, AMS 11]
private lemma binEnt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEnt p := by
  simp only [binEnt, Real.negMulLog]
  have h1 : 0 ≤ -p * Real.log p := by
    rcases eq_or_lt_of_le hp0 with rfl | hp
    · simp
    · rw [neg_mul]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hp1))
  have h2 : 0 ≤ -(1 - p) * Real.log (1 - p) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hp1) with h | h
    · rw [← h]; simp
    · rw [neg_mul]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h.le
        (Real.log_nonpos h.le (by linarith)))
  linarith

@[category API, AMS 11]
private lemma binEnt_le_log_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEnt p ≤ Real.log 2 := by
  have h := binEnt_concave hp0 hp1 (sub_nonneg.mpr hp1) (by linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hmid : (1 - 1 / 2 : ℝ) * p + (1 / 2) * (1 - p) = 1 / 2 := by ring
  rw [hmid, binEnt_half, binEnt_symm] at h
  linarith

@[category API, AMS 11]
private lemma binEnt_xor_gain {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    2 * q * (Real.log 2 - binEnt p) ≤ binEnt (p + (1 - 2 * p) * q) - binEnt p := by
  have h := binEnt_concave hp0 hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith : 0 ≤ 2 * q) (by linarith : 2 * q ≤ 1)
  have hmid : (1 - 2 * q) * p + (2 * q) * (1 / 2) = p + (1 - 2 * p) * q := by ring
  rw [hmid, binEnt_half] at h
  linarith

@[category API, AMS 11]
private lemma binEnt_le_mul_log {q m : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hm : 16 ≤ m) (hge : 1 / m ^ 2 ≤ binEnt q) :
    binEnt q ≤ 8 * q * Real.log m := by
  have h1q : 0 < 1 - q := by linarith
  have hinv_le : 1 / (1 - q) ≤ 1 + 2 * q := by
    rw [div_le_iff₀ h1q]
    nlinarith
  have hlog1 : Real.log (1 / (1 - q)) ≤ 2 * q := by
    have hle := Real.log_le_sub_one_of_pos (div_pos one_pos h1q)
    linarith
  have hneg2 : Real.negMulLog (1 - q) ≤ 2 * q := by
    simp only [Real.negMulLog]
    rw [show -(1 - q) * Real.log (1 - q) = (1 - q) * Real.log (1 / (1 - q)) by
      rw [one_div, Real.log_inv]; ring]
    exact (mul_le_mul_of_nonneg_left hlog1 h1q.le).trans (by nlinarith)
  have hneg1 : Real.negMulLog q = q * Real.log (1 / q) := by
    simp only [Real.negMulLog, one_div, Real.log_inv]; ring
  have hbin_le : binEnt q ≤ q * (Real.log (1 / q) + 2) := by
    simp only [binEnt]
    linarith
  have hsqrt : Real.log (1 / q) + 2 ≤ 2 / Real.sqrt q := by
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hsq)
    have h2 : Real.log (1 / q) = 2 * Real.log (1 / Real.sqrt q) := by
      have hqeq : 1 / q = (1 / Real.sqrt q) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hq0.le]
      rw [hqeq, Real.log_pow]
      norm_num
    have h3 : 2 * (1 / Real.sqrt q - 1) + 2 = 2 / Real.sqrt q := by ring
    linarith
  have hbin_sqrt : binEnt q ≤ 2 * Real.sqrt q := by
    calc binEnt q ≤ q * (2 / Real.sqrt q) :=
          hbin_le.trans (mul_le_mul_of_nonneg_left hsqrt hq0.le)
      _ = 2 * Real.sqrt q := by
          have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
          calc q * (2 / Real.sqrt q) = (Real.sqrt q * Real.sqrt q) * (2 / Real.sqrt q) := by
                rw [Real.mul_self_sqrt hq0.le]
            _ = 2 * Real.sqrt q := by field_simp [hsq]
  have hm_pos : 0 < m := by linarith
  have hq_lb : 1 / (4 * m ^ 4) ≤ q := by
    by_contra hlt
    push Not at hlt
    have hsq_lt : Real.sqrt q < 1 / (2 * m ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * m ^ 2))]
      apply Real.sqrt_lt_sqrt hq0.le
      calc q < 1 / (4 * m ^ 4) := hlt
        _ = (1 / (2 * m ^ 2)) ^ 2 := by ring
    have h2sq : 2 * Real.sqrt q < 1 / m ^ 2 := by
      calc 2 * Real.sqrt q < 2 * (1 / (2 * m ^ 2)) := by linarith
        _ = 1 / m ^ 2 := by ring
    linarith
  have hinv_ub : 1 / q ≤ 4 * m ^ 4 := by
    rw [div_le_iff₀ hq0]
    have h1 := mul_le_mul_of_nonneg_right hq_lb (by positivity : 0 ≤ 4 * m ^ 4)
    have h2 : 1 / (4 * m ^ 4) * (4 * m ^ 4) = 1 := by field_simp
    linarith
  have hlog_ub : Real.log (1 / q) + 2 ≤ 8 * Real.log m := by
    have hle1 : Real.log (1 / q) ≤ Real.log (4 * m ^ 4) :=
      Real.log_le_log (div_pos one_pos hq0) hinv_ub
    have h4 : Real.log (4 * m ^ 4) = Real.log 4 + 4 * Real.log m := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have hlog16 : Real.log 16 ≤ Real.log m := Real.log_le_log (by norm_num) hm
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h16eq : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have h4eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h2_le_logm : 2 + Real.log 4 ≤ 4 * Real.log m := by
      have hlog4_lt : Real.log 4 ≤ 2 * Real.log m := by linarith
      have h2_lt : 2 ≤ 2 * Real.log m := by linarith
      linarith
    linarith
  exact (hbin_le.trans (mul_le_mul_of_nonneg_left hlog_ub hq0.le)).trans_eq (by ring)

@[category API, AMS 11]
private def prefAt (i x : ℕ) : Fin (2 ^ i) :=
  ⟨x % 2 ^ i, Nat.mod_lt _ (by positivity)⟩

@[category API, AMS 11]
private def bitAt (i x : ℕ) : Fin 2 :=
  ⟨(x / 2 ^ i) % 2, Nat.mod_lt _ (by norm_num)⟩

@[category API, AMS 11]
private def prefDist {k : ℕ} (p : ZMod (2 ^ k) → ℝ) (i : ℕ) (u : Fin (2 ^ i)) : ℝ :=
  ∑ x : ZMod (2 ^ k), if prefAt i x.val = u then p x else 0

@[category API, AMS 11]
private def prefBit0 {k : ℕ} (p : ZMod (2 ^ k) → ℝ) (i : ℕ) (u : Fin (2 ^ i)) : ℝ :=
  ∑ x : ZMod (2 ^ k), if prefAt i x.val = u ∧ bitAt i x.val = 0 then p x else 0

@[category API, AMS 11]
private def prefBit1 {k : ℕ} (p : ZMod (2 ^ k) → ℝ) (i : ℕ) (u : Fin (2 ^ i)) : ℝ :=
  ∑ x : ZMod (2 ^ k), if prefAt i x.val = u ∧ bitAt i x.val = 1 then p x else 0

@[category API, AMS 11]
private noncomputable def condBitEnt {k : ℕ} (p : ZMod (2 ^ k) → ℝ) (i : ℕ) : ℝ :=
  ∑ u : Fin (2 ^ i), prefDist p i u * binEnt (prefBit0 p i u / prefDist p i u)

@[category API, AMS 11]
private noncomputable def condBitDeficit {k : ℕ} (p : ZMod (2 ^ k) → ℝ) (i : ℕ) : ℝ :=
  Real.log 2 - condBitEnt p i

@[category API, AMS 11]
private def addDist {k : ℕ} (p q : ZMod (2 ^ k) → ℝ) (z : ZMod (2 ^ k)) : ℝ :=
  ∑ x : ZMod (2 ^ k), p x * q (z - x)

@[category API, AMS 11]
private lemma isProb_addDist {k : ℕ} {p q : ZMod (2 ^ k) → ℝ}
    (hp : isProb p) (hq : isProb q) : isProb (addDist p q) := by
  refine ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hq.1 _), ?_⟩
  simp only [addDist]
  rw [Finset.sum_comm]
  calc ∑ x : ZMod (2 ^ k), ∑ z : ZMod (2 ^ k), p x * q (z - x)
      = ∑ x : ZMod (2 ^ k), p x * ∑ z : ZMod (2 ^ k), q (z - x) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x : ZMod (2 ^ k), p x * 1 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          exact (Equiv.subRight x).sum_comp q |>.trans hq.2
    _ = 1 := by simp [hp.2]

@[category API, AMS 11]
private lemma prefBit0_add_prefBit1 {k : ℕ} (p : ZMod (2 ^ k) → ℝ) (i : ℕ)
    (u : Fin (2 ^ i)) : prefBit0 p i u + prefBit1 p i u = prefDist p i u := by
  simp only [prefBit0, prefBit1, prefDist, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : prefAt i x.val = u
  · have hb : bitAt i x.val = 0 ∨ bitAt i x.val = 1 := by
      have := (bitAt i x.val).isLt
      omega
    rcases hb with hb0 | hb1
    · simp [h, hb0]
    · simp [h, hb1]
  · simp [h]

@[category API, AMS 11]
private lemma mul_binEnt_eq {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    b * binEnt (a / b) = Real.negMulLog a + Real.negMulLog (b - a) - Real.negMulLog b := by
  rcases eq_or_lt_of_le (ha.trans hb) with rfl | hb_pos
  · have ha0 : a = 0 := le_antisymm hb ha
    simp [ha0]
  · simp only [binEnt, Real.negMulLog]
    have h1 : 1 - a / b = (b - a) / b := by field_simp [hb_pos.ne']
    rw [h1]
    rcases eq_or_lt_of_le ha with rfl | ha_pos <;>
      rcases eq_or_lt_of_le (sub_nonneg.mpr hb) with hba | hba_pos
    · simp at hba; linarith
    · simp
    · have hab : a = b := by linarith
      subst hab; simp [div_self hb_pos.ne']
    · rw [Real.log_div ha_pos.ne' hb_pos.ne', Real.log_div hba_pos.ne' hb_pos.ne']
      field_simp [hb_pos.ne']
      ring

@[category API, AMS 11]
private def prefAt_succ_equiv (i : ℕ) :
    Fin (2 ^ (i + 1)) ≃ Fin (2 ^ i) × Fin 2 where
  toFun v := (⟨v.val % 2 ^ i, Nat.mod_lt _ (by positivity)⟩,
    ⟨(v.val / 2 ^ i) % 2, Nat.mod_lt _ (by norm_num)⟩)
  invFun p := ⟨p.1.val + 2 ^ i * p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    rw [pow_succ]
    nlinarith⟩
  left_inv v := by
    ext
    dsimp
    have hv := v.isLt
    have hdiv : v.val / 2 ^ i < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      linarith [pow_succ 2 i]
    rw [Nat.mod_eq_of_lt hdiv, add_comm, Nat.div_add_mod]
  right_inv p := by
    ext
    · dsimp
      rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt]
    · dsimp
      rw [add_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt p.1.isLt, add_zero,
        Nat.mod_eq_of_lt p.2.isLt]

@[category API, AMS 11]
private lemma prefDist_succ_bit0 {k : ℕ} (p : ZMod (2 ^ k) → ℝ) (i : ℕ)
    (u : Fin (2 ^ i)) :
    prefDist p (i + 1) ((prefAt_succ_equiv i).symm (u, 0)) = prefBit0 p i u := by
  simp only [prefDist, prefBit0]
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq : (prefAt (i + 1) x.val = (prefAt_succ_equiv i).symm (u, 0)) ↔
      (prefAt i x.val = u ∧ bitAt i x.val = 0) := by
    rw [(prefAt_succ_equiv i).eq_symm_apply]
    simp only [prefAt_succ_equiv, Equiv.coe_fn_mk, Prod.mk.injEq, Fin.ext_iff, prefAt, bitAt]
    have hx1 : x.val % 2 ^ (i + 1) % 2 ^ i = x.val % 2 ^ i :=
      Nat.mod_mod_of_dvd x.val ⟨2, by rw [pow_succ]⟩
    have hx2 : x.val % 2 ^ (i + 1) / 2 ^ i % 2 = x.val / 2 ^ i % 2 := by
      have h1 : x.val % (2 ^ i * 2) / 2 ^ i = x.val / 2 ^ i % 2 :=
        Nat.mod_mul_right_div_self x.val (2 ^ i) 2
      rw [pow_succ, h1, Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))]
    rw [hx1, hx2]
  simp [heq]

@[category API, AMS 11]
private lemma prefDist_succ_bit1 {k : ℕ} (p : ZMod (2 ^ k) → ℝ) (i : ℕ)
    (u : Fin (2 ^ i)) :
    prefDist p (i + 1) ((prefAt_succ_equiv i).symm (u, 1)) = prefBit1 p i u := by
  simp only [prefDist, prefBit1]
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq : (prefAt (i + 1) x.val = (prefAt_succ_equiv i).symm (u, 1)) ↔
      (prefAt i x.val = u ∧ bitAt i x.val = 1) := by
    rw [(prefAt_succ_equiv i).eq_symm_apply]
    simp only [prefAt_succ_equiv, Equiv.coe_fn_mk, Prod.mk.injEq, Fin.ext_iff, prefAt, bitAt]
    have hx1 : x.val % 2 ^ (i + 1) % 2 ^ i = x.val % 2 ^ i :=
      Nat.mod_mod_of_dvd x.val ⟨2, by rw [pow_succ]⟩
    have hx2 : x.val % 2 ^ (i + 1) / 2 ^ i % 2 = x.val / 2 ^ i % 2 := by
      have h1 : x.val % (2 ^ i * 2) / 2 ^ i = x.val / 2 ^ i % 2 :=
        Nat.mod_mul_right_div_self x.val (2 ^ i) 2
      rw [pow_succ, h1, Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))]
    rw [hx1, hx2]
  simp [heq]

@[category API, AMS 11]
private lemma condBitEnt_eq_sub {k : ℕ} {p : ZMod (2 ^ k) → ℝ} (hp : isProb p)
    (i : ℕ) : condBitEnt p i = ent (prefDist p (i + 1)) - ent (prefDist p i) := by
  have h1 : ent (prefDist p (i + 1)) =
      ∑ u : Fin (2 ^ i), (Real.negMulLog (prefBit0 p i u) +
        Real.negMulLog (prefDist p i u - prefBit0 p i u)) := by
    simp only [ent]
    rw [← (prefAt_succ_equiv i).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fin.sum_univ_two]
    rw [prefDist_succ_bit0, prefDist_succ_bit1]
    have hsub : prefBit1 p i u = prefDist p i u - prefBit0 p i u := by
      linarith [prefBit0_add_prefBit1 p i u]
    rw [hsub]
  rw [h1, condBitEnt, ent, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h0_nn : 0 ≤ prefBit0 p i u := Finset.sum_nonneg fun x _ => by
    split_ifs <;> [exact hp.1 x; exact le_rfl]
  have h0_le : prefBit0 p i u ≤ prefDist p i u := by
    have h1_nn : 0 ≤ prefBit1 p i u := Finset.sum_nonneg fun x _ => by
      split_ifs <;> [exact hp.1 x; exact le_rfl]
    linarith [prefBit0_add_prefBit1 p i u]
  exact mul_binEnt_eq h0_nn h0_le

@[category API, AMS 11]
private lemma ent_prefDist_zero {k : ℕ} {p : ZMod (2 ^ k) → ℝ} (hp : isProb p) :
    ent (prefDist p 0) = 0 := by
  simp only [ent]
  rw [Finset.sum_eq_single (0 : Fin (2 ^ 0))]
  · have h : prefDist p 0 0 = 1 := by
      simp only [prefDist, prefAt, pow_zero, Nat.mod_one]
      have : ∀ x : ZMod (2 ^ k), (⟨0, by norm_num⟩ : Fin 1) = 0 := fun _ => rfl
      simp [hp.2]
    rw [h, Real.negMulLog_one]
  · intro x _ hx
    exact absurd (Fin.ext (by have := x.isLt; simp only [pow_zero] at this; omega)) hx
  · simp

@[category API, AMS 11]
private lemma ent_prefDist_self {k : ℕ} (p : ZMod (2 ^ k) → ℝ) :
    ent (prefDist p k) = ent p := by
  let e : Fin (2 ^ k) ≃ ZMod (2 ^ k) :=
    ⟨fun u => (u.val : ZMod (2 ^ k)), fun x => ⟨x.val, ZMod.val_lt x⟩,
      fun u => by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt u.isLt],
      fun x => by simp⟩
  simp only [ent]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hval : prefDist p k (e.symm x) = p x := by
    simp only [prefDist, prefAt, e, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_eq_single x]
    · simp [Nat.mod_eq_of_lt (ZMod.val_lt x)]
    · intro y _ hyx
      have hne : (⟨y.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k)) ≠
          ⟨x.val, ZMod.val_lt x⟩ := by
        intro heq
        apply hyx
        have h1 : y.val % 2 ^ k = x.val := congrArg Fin.val heq
        rw [Nat.mod_eq_of_lt (ZMod.val_lt y)] at h1
        exact ZMod.val_injective _ h1
      simp [hne]
    · simp
  rw [hval]

@[category API, AMS 11]
private lemma sum_condBitEnt {k : ℕ} {p : ZMod (2 ^ k) → ℝ} (hp : isProb p) :
    ∑ i ∈ Finset.range k, condBitEnt p i = ent p := by
  have h : ∑ i ∈ Finset.range k, condBitEnt p i =
      ∑ i ∈ Finset.range k, (ent (prefDist p (i + 1)) - ent (prefDist p i)) :=
    Finset.sum_congr rfl fun i _ => condBitEnt_eq_sub hp i
  rw [h, Finset.sum_range_sub (fun i => ent (prefDist p i)) k, ent_prefDist_self,
    ent_prefDist_zero hp, sub_zero]

@[category API, AMS 11]
private lemma sum_condBitDeficit {k : ℕ} {p : ZMod (2 ^ k) → ℝ} (hp : isProb p) :
    ∑ i ∈ Finset.range k, condBitDeficit p i = deficit p := by
  simp only [condBitDeficit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_condBitEnt hp, deficit, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow]

@[category API, AMS 11]
private lemma condBitDeficit_nonneg {k : ℕ} {p : ZMod (2 ^ k) → ℝ} (hp : isProb p)
    (i : ℕ) : 0 ≤ condBitDeficit p i := by
  simp only [condBitDeficit, condBitEnt]
  have hsum : ∑ u : Fin (2 ^ i), prefDist p i u = 1 := by
    simp only [prefDist]
    rw [Finset.sum_comm]
    calc ∑ x : ZMod (2 ^ k), ∑ u : Fin (2 ^ i), (if prefAt i x.val = u then p x else 0)
        = ∑ x : ZMod (2 ^ k), p x := by
            refine Finset.sum_congr rfl fun x _ => by simp
      _ = 1 := hp.2
  have hle : ∑ u : Fin (2 ^ i), prefDist p i u * binEnt (prefBit0 p i u / prefDist p i u) ≤
      ∑ u : Fin (2 ^ i), prefDist p i u * Real.log 2 := by
    apply Finset.sum_le_sum
    intro u _
    have hu_nn : 0 ≤ prefDist p i u := Finset.sum_nonneg fun x _ => by
      split_ifs <;> [exact hp.1 x; exact le_rfl]
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · simp [← hu0]
    · apply mul_le_mul_of_nonneg_left _ hu_pos.le
      apply binEnt_le_log_two
      · exact div_nonneg (Finset.sum_nonneg fun x _ => by
          split_ifs <;> [exact hp.1 x; exact le_rfl]) hu_pos.le
      · rw [div_le_one hu_pos]
        have h1_nn : 0 ≤ prefBit1 p i u := Finset.sum_nonneg fun x _ => by
          split_ifs <;> [exact hp.1 x; exact le_rfl]
        linarith [prefBit0_add_prefBit1 p i u]
  rw [← Finset.sum_mul, hsum, one_mul] at hle
  linarith

@[category API, AMS 11]
private lemma finset_binEnt_concave {ι : Type*} (s : Finset ι) (a f : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hf0 : ∀ j ∈ s, 0 ≤ f j) (hf1 : ∀ j ∈ s, f j ≤ 1) :
    ∑ j ∈ s, a j * binEnt (f j) ≤
      (∑ j ∈ s, a j) * binEnt ((∑ j ∈ s, a j * f j) / (∑ j ∈ s, a j)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    have ha_j : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have ha_s : ∀ k ∈ s, 0 ≤ a k := fun k hk => ha k (Finset.mem_insert_of_mem hk)
    have hf0_j : 0 ≤ f j := hf0 j (Finset.mem_insert_self j s)
    have hf1_j : f j ≤ 1 := hf1 j (Finset.mem_insert_self j s)
    have ih' := ih ha_s (fun k hk => hf0 k (Finset.mem_insert_of_mem hk))
      (fun k hk => hf1 k (Finset.mem_insert_of_mem hk))
    set B := ∑ k ∈ s, a k
    set F := ∑ k ∈ s, a k * f k
    have hB0 : 0 ≤ B := Finset.sum_nonneg ha_s
    have hF0 : 0 ≤ F := Finset.sum_nonneg fun k hk =>
      mul_nonneg (ha_s k hk) (hf0 k (Finset.mem_insert_of_mem hk))
    have hFB : F ≤ B := Finset.sum_le_sum fun k hk =>
      mul_le_of_le_one_right (ha_s k hk) (hf1 k (Finset.mem_insert_of_mem hk))
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    rcases eq_or_lt_of_le (add_nonneg ha_j hB0) with hAB0 | hAB_pos
    · have haj0 : a j = 0 := by linarith
      have hB0' : B = 0 := by linarith
      have hF0' : F = 0 := by
        have h0 : ∀ k ∈ s, a k = 0 := fun k hk =>
          le_antisymm (by have := Finset.single_le_sum ha_s hk; linarith) (ha_s k hk)
        exact Finset.sum_eq_zero fun k hk => by simp [h0 k hk]
      have hsum0 : ∑ k ∈ s, a k * binEnt (f k) ≤ 0 := by
        calc ∑ k ∈ s, a k * binEnt (f k) ≤ B * binEnt (F / B) := ih'
          _ = 0 := by simp [hB0']
      have hsum_nn : 0 ≤ ∑ k ∈ s, a k * binEnt (f k) := Finset.sum_nonneg fun k hk =>
        mul_nonneg (ha_s k hk) (binEnt_nonneg (hf0 k (Finset.mem_insert_of_mem hk))
          (hf1 k (Finset.mem_insert_of_mem hk)))
      have hB_eq : (∑ x ∈ s, a x) = 0 := hB0'
      simp [haj0, hB_eq, le_antisymm hsum0 hsum_nn]
    · rcases eq_or_lt_of_le hB0 with hB0' | hB_pos
      · have hF0' : F = 0 := by linarith
        have hsum0 : ∑ k ∈ s, a k * binEnt (f k) = 0 := by
          have h1 : ∑ k ∈ s, a k * binEnt (f k) ≤ B * binEnt (F / B) := ih'
          have h2 : 0 ≤ ∑ k ∈ s, a k * binEnt (f k) := Finset.sum_nonneg fun k hk =>
            mul_nonneg (ha_s k hk) (binEnt_nonneg (hf0 k (Finset.mem_insert_of_mem hk))
              (hf1 k (Finset.mem_insert_of_mem hk)))
          rw [← hB0', zero_mul] at h1
          linarith
        have hB_eq : (∑ x ∈ s, a x) = 0 := hB0'.symm
        have hF_eq : (∑ x ∈ s, a x * f x) = 0 := hF0'
        rw [hsum0, hB_eq, hF_eq, add_zero, add_zero, add_zero]
        rw [mul_div_cancel_left₀ _ (by linarith : a j ≠ 0)]
      · have hc := binEnt_concave hf0_j hf1_j (div_nonneg hF0 hB_pos.le)
          ((div_le_one hB_pos).mpr hFB) (div_nonneg hB_pos.le hAB_pos.le)
          ((div_le_one hAB_pos).mpr (by linarith))
        have h1 : 1 - B / (a j + B) = a j / (a j + B) := by
          field_simp [hAB_pos.ne']; ring
        have h2 : a j / (a j + B) * f j + B / (a j + B) * (F / B) =
            (a j * f j + F) / (a j + B) := by
          field_simp [hAB_pos.ne', hB_pos.ne']
        rw [h1, h2] at hc
        have hmul := mul_le_mul_of_nonneg_left hc hAB_pos.le
        have h3 : (a j + B) * (a j / (a j + B) * binEnt (f j) +
            B / (a j + B) * binEnt (F / B)) = a j * binEnt (f j) + B * binEnt (F / B) := by
          field_simp [hAB_pos.ne']
        linarith

@[category API, AMS 11]
private lemma bitwise_add_entropy_gain {k : ℕ} {p q : ZMod (2 ^ k) → ℝ}
    (hp : isProb p) (hq : isProb q) {i : ℕ} (hi : i < k) {m : ℝ} (hm : 16 ≤ m) :
    ((condBitEnt q i - 1 / m ^ 2) / (4 * Real.log m)) * condBitDeficit p i ≤
      condBitEnt (addDist p q) i - condBitEnt p i := by
  let w : Fin (2 ^ i) → Fin (2 ^ i) → Fin (2 ^ i) :=
    fun u v => ⟨(u.val + v.val) % 2 ^ i, Nat.mod_lt _ (by positivity)⟩
  let carry : Fin (2 ^ i) → Fin (2 ^ i) → ℕ :=
    fun u v => (u.val + v.val) / 2 ^ i
  let p0 : Fin (2 ^ i) → ℝ := fun u => prefBit0 p i u / prefDist p i u
  let q0 : Fin (2 ^ i) → ℝ := fun v => prefBit0 q i v / prefDist q i v
  let g : Fin (2 ^ i) → Fin (2 ^ i) → ℝ := fun u v =>
    if carry u v % 2 = 0 then
      p0 u * q0 v + (1 - p0 u) * (1 - q0 v)
    else
      p0 u * (1 - q0 v) + (1 - p0 u) * q0 v
  have h2i_dvd : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 hi.le
  have h2i1_dvd : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hi
  have hpref_add : ∀ (x y : ZMod (2 ^ k)),
      prefAt i (x + y).val = w (prefAt i x.val) (prefAt i y.val) := by
    intro x y
    ext
    simp only [prefAt, w, ZMod.val_add]
    rw [Nat.mod_mod_of_dvd _ h2i_dvd, Nat.add_mod]
  have hbit_add : ∀ (x y : ZMod (2 ^ k)),
      (bitAt i (x + y).val = 0) ↔
        (if carry (prefAt i x.val) (prefAt i y.val) % 2 = 0 then
          (bitAt i x.val = 0 ∧ bitAt i y.val = 0) ∨ (bitAt i x.val = 1 ∧ bitAt i y.val = 1)
        else
          (bitAt i x.val = 0 ∧ bitAt i y.val = 1) ∨ (bitAt i x.val = 1 ∧ bitAt i y.val = 0)) := by
    intro x y
    have hx_eq : x.val = x.val % 2 ^ i + 2 ^ i * (x.val / 2 ^ i) := by
      rw [add_comm, Nat.div_add_mod]
    have hy_eq : y.val = y.val % 2 ^ i + 2 ^ i * (y.val / 2 ^ i) := by
      rw [add_comm, Nat.div_add_mod]
    have hdiv_mod : ((x + y).val / 2 ^ i) % 2 =
        (carry (prefAt i x.val) (prefAt i y.val) + x.val / 2 ^ i + y.val / 2 ^ i) % 2 := by
      have h1 : (x + y).val % 2 ^ (i + 1) = (x.val + y.val) % 2 ^ (i + 1) := by
        rw [ZMod.val_add, Nat.mod_mod_of_dvd _ h2i1_dvd]
      have h2 : ((x + y).val / 2 ^ i) % 2 = ((x.val + y.val) / 2 ^ i) % 2 := by
        have ha : ∀ n : ℕ, (n % 2 ^ (i + 1)) / 2 ^ i = (n / 2 ^ i) % 2 := fun n => by
          rw [pow_succ, Nat.mod_mul_right_div_self]
        rw [← ha (x + y).val, h1, ha (x.val + y.val)]
      rw [h2]
      have hsum : x.val + y.val =
          (x.val % 2 ^ i + y.val % 2 ^ i) + 2 ^ i * (x.val / 2 ^ i + y.val / 2 ^ i) := by
        have hx' := Nat.div_add_mod x.val (2 ^ i)
        have hy' := Nat.div_add_mod y.val (2 ^ i)
        linarith
      rw [hsum, Nat.add_mul_div_left _ _ (by positivity)]
      simp only [carry, prefAt, add_assoc]
    have hbxy : bitAt i (x + y).val = 0 ↔ ((x + y).val / 2 ^ i) % 2 = 0 := by
      simp [bitAt, Fin.ext_iff]
    have hbx0 : bitAt i x.val = 0 ↔ (x.val / 2 ^ i) % 2 = 0 := by simp [bitAt, Fin.ext_iff]
    have hbx1 : bitAt i x.val = 1 ↔ (x.val / 2 ^ i) % 2 = 1 := by simp [bitAt, Fin.ext_iff]
    have hby0 : bitAt i y.val = 0 ↔ (y.val / 2 ^ i) % 2 = 0 := by simp [bitAt, Fin.ext_iff]
    have hby1 : bitAt i y.val = 1 ↔ (y.val / 2 ^ i) % 2 = 1 := by simp [bitAt, Fin.ext_iff]
    rw [hbxy, hdiv_mod, hbx0, hbx1, hby0, hby1]
    have hmod : ∀ a b c : ℕ, (a + b + c) % 2 = 0 ↔
        (if a % 2 = 0 then (b % 2 = 0 ∧ c % 2 = 0) ∨ (b % 2 = 1 ∧ c % 2 = 1)
        else (b % 2 = 0 ∧ c % 2 = 1) ∨ (b % 2 = 1 ∧ c % 2 = 0)) := fun a b c => by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
        simp [ha, hb, hc] <;> omega
    exact hmod _ _ _
  have hp_dist_nn : ∀ u, 0 ≤ prefDist p i u := fun u => Finset.sum_nonneg fun x _ => by
    split_ifs <;> [exact hp.1 x; exact le_rfl]
  have hq_dist_nn : ∀ v, 0 ≤ prefDist q i v := fun v => Finset.sum_nonneg fun y _ => by
    split_ifs <;> [exact hq.1 y; exact le_rfl]
  have hp0_b : ∀ u, 0 ≤ p0 u ∧ p0 u ≤ 1 := fun u => by
    dsimp [p0]
    rcases eq_or_lt_of_le (hp_dist_nn u) with hu0 | hu_pos
    · simp [← hu0]
    · refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => by
        split_ifs <;> [exact hp.1 x; exact le_rfl]) hu_pos.le, (div_le_one hu_pos).mpr ?_⟩
      have h1 : 0 ≤ prefBit1 p i u := Finset.sum_nonneg fun x _ => by
        split_ifs <;> [exact hp.1 x; exact le_rfl]
      linarith [prefBit0_add_prefBit1 p i u]
  have hq0_b : ∀ v, 0 ≤ q0 v ∧ q0 v ≤ 1 := fun v => by
    dsimp [q0]
    rcases eq_or_lt_of_le (hq_dist_nn v) with hv0 | hv_pos
    · simp [← hv0]
    · refine ⟨div_nonneg (Finset.sum_nonneg fun y _ => by
        split_ifs <;> [exact hq.1 y; exact le_rfl]) hv_pos.le, (div_le_one hv_pos).mpr ?_⟩
      have h1 : 0 ≤ prefBit1 q i v := Finset.sum_nonneg fun y _ => by
        split_ifs <;> [exact hq.1 y; exact le_rfl]
      linarith [prefBit0_add_prefBit1 q i v]
  have hg_b : ∀ u v, 0 ≤ g u v ∧ g u v ≤ 1 := fun u v => by
    have hp_b := hp0_b u
    have hq_b := hq0_b v
    dsimp [g]
    split_ifs <;> constructor <;> nlinarith
  have hpref_addDist : ∀ w₀ : Fin (2 ^ i),
      prefDist (addDist p q) i w₀ =
        ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
          if w uv.1 uv.2 = w₀ then prefDist p i uv.1 * prefDist q i uv.2 else 0 := by
    intro w₀
    simp only [prefDist, addDist]
    have hsum_z : ∀ x : ZMod (2 ^ k),
        ∑ z : ZMod (2 ^ k), (if prefAt i z.val = w₀ then p x * q (z - x) else 0) =
          ∑ y : ZMod (2 ^ k), (if prefAt i (x + y).val = w₀ then p x * q y else 0) := by
      intro x
      exact (Equiv.sum_comp (Equiv.addLeft x)
        (fun z => if prefAt i z.val = w₀ then p x * q (z - x) else 0)).symm.trans (by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp [add_sub_cancel_left])
    calc ∑ z : ZMod (2 ^ k), (if prefAt i z.val = w₀ then ∑ x, p x * q (z - x) else 0)
        = ∑ x : ZMod (2 ^ k), ∑ z : ZMod (2 ^ k),
            (if prefAt i z.val = w₀ then p x * q (z - x) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            split_ifs <;> simp
      _ = ∑ x : ZMod (2 ^ k), ∑ y : ZMod (2 ^ k),
            (if prefAt i (x + y).val = w₀ then p x * q y else 0) :=
            Finset.sum_congr rfl fun x _ => hsum_z x
      _ = ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
            if w uv.1 uv.2 = w₀ then prefDist p i uv.1 * prefDist q i uv.2 else 0 := by
            rw [Fintype.sum_prod_type]
            simp only [prefDist]
            have hlhs : ∀ x y : ZMod (2 ^ k),
                (if prefAt i (x + y).val = w₀ then p x * q y else 0) =
                  ∑ u : Fin (2 ^ i), ∑ v : Fin (2 ^ i),
                    if w u v = w₀ then
                      (if prefAt i x.val = u then p x else 0) *
                        (if prefAt i y.val = v then q y else 0)
                    else 0 := by
              intro x y
              rw [hpref_add]
              rw [Finset.sum_eq_single (prefAt i x.val)]
              · rw [Finset.sum_eq_single (prefAt i y.val)]
                · simp
                · intro v _ hv; simp [hv.symm]
                · simp
              · intro u _ hu
                refine Finset.sum_eq_zero fun v _ => ?_
                simp [hu.symm]
              · simp
            simp_rw [hlhs]
            calc ∑ x : ZMod (2 ^ k), ∑ y : ZMod (2 ^ k), ∑ u : Fin (2 ^ i), ∑ v : Fin (2 ^ i),
                  (if w u v = w₀ then
                    (if prefAt i x.val = u then p x else 0) *
                      (if prefAt i y.val = v then q y else 0)
                  else 0)
                = ∑ x : ZMod (2 ^ k), ∑ u : Fin (2 ^ i), ∑ v : Fin (2 ^ i), ∑ y : ZMod (2 ^ k),
                    (if w u v = w₀ then
                      (if prefAt i x.val = u then p x else 0) *
                        (if prefAt i y.val = v then q y else 0)
                    else 0) := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
              _ = ∑ u : Fin (2 ^ i), ∑ v : Fin (2 ^ i), ∑ x : ZMod (2 ^ k), ∑ y : ZMod (2 ^ k),
                    (if w u v = w₀ then
                      (if prefAt i x.val = u then p x else 0) *
                        (if prefAt i y.val = v then q y else 0)
                    else 0) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
              _ = _ := by
                    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                    by_cases hw : w u v = w₀
                    · simp only [hw, ↓reduceIte]
                      rw [Finset.sum_comm]
                      simp only [Finset.sum_mul, Finset.mul_sum]
                    · simp [hw]
  have hbit0_addDist : ∀ w₀ : Fin (2 ^ i),
      prefBit0 (addDist p q) i w₀ =
        ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
          if w uv.1 uv.2 = w₀ then
            (prefDist p i uv.1 * prefDist q i uv.2) * g uv.1 uv.2 else 0 := by
    intro w₀
    simp only [prefBit0, addDist]
    have hsum_z : ∀ x : ZMod (2 ^ k),
        ∑ z : ZMod (2 ^ k),
            (if prefAt i z.val = w₀ ∧ bitAt i z.val = 0 then p x * q (z - x) else 0) =
          ∑ y : ZMod (2 ^ k),
            (if prefAt i (x + y).val = w₀ ∧ bitAt i (x + y).val = 0 then p x * q y else 0) := by
      intro x
      exact (Equiv.sum_comp (Equiv.addLeft x)
        (fun z =>
          if prefAt i z.val = w₀ ∧ bitAt i z.val = 0 then p x * q (z - x) else 0)).symm.trans (by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp [add_sub_cancel_left])
    have hterm : ∀ u v : Fin (2 ^ i),
        (prefDist p i u * prefDist q i v) * g u v =
          if carry u v % 2 = 0 then
            prefBit0 p i u * prefBit0 q i v + prefBit1 p i u * prefBit1 q i v
          else
            prefBit0 p i u * prefBit1 q i v + prefBit1 p i u * prefBit0 q i v := by
      intro u v
      have hp1 : prefBit1 p i u = prefDist p i u - prefBit0 p i u := by
        linarith [prefBit0_add_prefBit1 p i u]
      have hq1 : prefBit1 q i v = prefDist q i v - prefBit0 q i v := by
        linarith [prefBit0_add_prefBit1 q i v]
      dsimp [g, p0, q0]
      rcases eq_or_lt_of_le (hp_dist_nn u) with hu0 | hu_pos
      · have hp0' : prefBit0 p i u = 0 := by
          have h1 : 0 ≤ prefBit0 p i u := Finset.sum_nonneg fun x _ => by
            split_ifs <;> [exact hp.1 x; exact le_rfl]
          have h2 : 0 ≤ prefBit1 p i u := Finset.sum_nonneg fun x _ => by
            split_ifs <;> [exact hp.1 x; exact le_rfl]
          linarith [prefBit0_add_prefBit1 p i u]
        have hp1' : prefBit1 p i u = 0 := by linarith
        split_ifs <;> simp [← hu0, hp0', hp1']
      · rcases eq_or_lt_of_le (hq_dist_nn v) with hv0 | hv_pos
        · have hq0' : prefBit0 q i v = 0 := by
            have h1 : 0 ≤ prefBit0 q i v := Finset.sum_nonneg fun y _ => by
              split_ifs <;> [exact hq.1 y; exact le_rfl]
            have h2 : 0 ≤ prefBit1 q i v := Finset.sum_nonneg fun y _ => by
              split_ifs <;> [exact hq.1 y; exact le_rfl]
            linarith [prefBit0_add_prefBit1 q i v]
          have hq1' : prefBit1 q i v = 0 := by linarith
          split_ifs <;> simp [← hv0, hq0', hq1']
        · rw [hp1, hq1]
          split_ifs <;> field_simp [hu_pos.ne', hv_pos.ne']
    calc ∑ z : ZMod (2 ^ k),
          (if prefAt i z.val = w₀ ∧ bitAt i z.val = 0 then ∑ x, p x * q (z - x) else 0)
        = ∑ x : ZMod (2 ^ k), ∑ z : ZMod (2 ^ k),
            (if prefAt i z.val = w₀ ∧ bitAt i z.val = 0 then p x * q (z - x) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            split_ifs <;> simp
      _ = ∑ x : ZMod (2 ^ k), ∑ y : ZMod (2 ^ k),
            (if prefAt i (x + y).val = w₀ ∧ bitAt i (x + y).val = 0 then p x * q y else 0) :=
            Finset.sum_congr rfl fun x _ => hsum_z x
      _ = ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
            if w uv.1 uv.2 = w₀ then
              (prefDist p i uv.1 * prefDist q i uv.2) * g uv.1 uv.2 else 0 := by
            rw [Fintype.sum_prod_type]
            have hlhs : ∀ x y : ZMod (2 ^ k),
                (if prefAt i (x + y).val = w₀ ∧ bitAt i (x + y).val = 0 then p x * q y else 0) =
                  ∑ u : Fin (2 ^ i), ∑ v : Fin (2 ^ i),
                    if w u v = w₀ then
                      (if carry u v % 2 = 0 then
                        (if prefAt i x.val = u ∧ bitAt i x.val = 0 then p x else 0) *
                          (if prefAt i y.val = v ∧ bitAt i y.val = 0 then q y else 0) +
                        (if prefAt i x.val = u ∧ bitAt i x.val = 1 then p x else 0) *
                          (if prefAt i y.val = v ∧ bitAt i y.val = 1 then q y else 0)
                      else
                        (if prefAt i x.val = u ∧ bitAt i x.val = 0 then p x else 0) *
                          (if prefAt i y.val = v ∧ bitAt i y.val = 1 then q y else 0) +
                        (if prefAt i x.val = u ∧ bitAt i x.val = 1 then p x else 0) *
                          (if prefAt i y.val = v ∧ bitAt i y.val = 0 then q y else 0))
                    else 0 := by
              intro x y
              simp only [hpref_add, hbit_add]
              rw [Finset.sum_eq_single (prefAt i x.val)]
              · rw [Finset.sum_eq_single (prefAt i y.val)]
                · have hbx := (bitAt i x.val).isLt
                  have hby := (bitAt i y.val).isLt
                  by_cases hw : w (prefAt i x.val) (prefAt i y.val) = w₀ <;>
                    by_cases hc : carry (prefAt i x.val) (prefAt i y.val) % 2 = 0 <;>
                    by_cases hx0 : bitAt i x.val = 0 <;>
                    by_cases hy0 : bitAt i y.val = 0
                  all_goals (
                    have hx1 : bitAt i x.val = 1 ↔ bitAt i x.val ≠ 0 := by omega
                    have hy1 : bitAt i y.val = 1 ↔ bitAt i y.val ≠ 0 := by omega
                    simp [hw, hc, hx0, hy0, hx1, hy1])
                · intro v _ hv; simp [hv.symm]
                · simp
              · intro u _ hu
                refine Finset.sum_eq_zero fun v _ => ?_
                simp [hu.symm]
              · simp
            simp_rw [hlhs]
            calc ∑ x : ZMod (2 ^ k), ∑ y : ZMod (2 ^ k), ∑ u : Fin (2 ^ i), ∑ v : Fin (2 ^ i), _
                = ∑ x : ZMod (2 ^ k), ∑ u : Fin (2 ^ i),
                    ∑ v : Fin (2 ^ i), ∑ y : ZMod (2 ^ k), _ := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
              _ = ∑ u : Fin (2 ^ i), ∑ v : Fin (2 ^ i),
                    ∑ x : ZMod (2 ^ k), ∑ y : ZMod (2 ^ k), _ := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
              _ = ∑ u : Fin (2 ^ i), ∑ v : Fin (2 ^ i),
                    if w u v = w₀ then (prefDist p i u * prefDist q i v) * g u v else 0 := by
                    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                    rw [hterm u v]
                    by_cases hw : w u v = w₀
                    · by_cases hc : carry u v % 2 = 0
                      · simp only [hw, ↓reduceIte, hc, prefBit0, prefBit1,
                          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
                      · simp only [hw, ↓reduceIte, hc, prefBit0, prefBit1,
                          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
                    · simp [hw]
  have hconc : ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
      (prefDist p i uv.1 * prefDist q i uv.2) * binEnt (g uv.1 uv.2) ≤
      condBitEnt (addDist p q) i := by
    have hsplit : ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
        (prefDist p i uv.1 * prefDist q i uv.2) * binEnt (g uv.1 uv.2) =
        ∑ w₀ : Fin (2 ^ i), ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
          (if w uv.1 uv.2 = w₀ then prefDist p i uv.1 * prefDist q i uv.2 else 0) *
            binEnt (g uv.1 uv.2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [Finset.sum_eq_single (w uv.1 uv.2)]
      · simp
      · intro w₀ _ hw; simp [hw.symm]
      · simp
    rw [hsplit, condBitEnt]
    apply Finset.sum_le_sum
    intro w₀ _
    have hle := finset_binEnt_concave Finset.univ
      (fun uv : Fin (2 ^ i) × Fin (2 ^ i) =>
        if w uv.1 uv.2 = w₀ then prefDist p i uv.1 * prefDist q i uv.2 else 0)
      (fun uv => g uv.1 uv.2)
      (fun uv _ => by
        split_ifs <;> [exact mul_nonneg (hp_dist_nn uv.1) (hq_dist_nn uv.2); exact le_rfl])
      (fun uv _ => (hg_b uv.1 uv.2).1)
      (fun uv _ => (hg_b uv.1 uv.2).2)
    rw [← hpref_addDist w₀] at hle
    have hnum : ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
        (if w uv.1 uv.2 = w₀ then prefDist p i uv.1 * prefDist q i uv.2 else 0) * g uv.1 uv.2 =
        prefBit0 (addDist p q) i w₀ := by
      rw [hbit0_addDist w₀]
      refine Finset.sum_congr rfl fun uv _ => ?_
      split_ifs <;> simp
    rwa [hnum] at hle
  have hpoint : ∀ u v : Fin (2 ^ i),
      ((binEnt (q0 v) - 1 / m ^ 2) / (4 * Real.log m)) * (Real.log 2 - binEnt (p0 u)) ≤
        binEnt (g u v) - binEnt (p0 u) := by
    intro u v
    have hp_b := hp0_b u
    have hq_b := hq0_b v
    have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith)
    have hdef_nn : 0 ≤ Real.log 2 - binEnt (p0 u) :=
      sub_nonneg.mpr (binEnt_le_log_two hp_b.1 hp_b.2)
    have hge_half : ∀ p' q' : ℝ, 0 ≤ p' → p' ≤ 1 → 0 ≤ q' → q' ≤ 1 / 2 →
        2 * q' * (Real.log 2 - binEnt p') ≤ binEnt (p' * q' + (1 - p') * (1 - q')) - binEnt p' ∧
        2 * q' * (Real.log 2 - binEnt p') ≤ binEnt (p' * (1 - q') + (1 - p') * q') - binEnt p' := by
      intro p' q' hp'0 hp'1 hq'0 hq'1
      have h1 : p' * (1 - q') + (1 - p') * q' = p' + (1 - 2 * p') * q' := by ring
      have h2 : p' * q' + (1 - p') * (1 - q') = 1 - (p' + (1 - 2 * p') * q') := by ring
      rw [h1, h2, binEnt_symm]
      exact ⟨binEnt_xor_gain hp'0 hp'1 hq'0 hq'1, binEnt_xor_gain hp'0 hp'1 hq'0 hq'1⟩
    have hgain_q : ∀ q' : ℝ, 0 ≤ q' → q' ≤ 1 / 2 →
        (q' = q0 v ∨ q' = 1 - q0 v) →
        ((binEnt (q0 v) - 1 / m ^ 2) / (4 * Real.log m)) * (Real.log 2 - binEnt (p0 u)) ≤
          binEnt (g u v) - binEnt (p0 u) := by
      intro q' hq'0 hq'1 hq_case
      have hbin_eq : binEnt q' = binEnt (q0 v) := by
        rcases hq_case with rfl | rfl
        · rfl
        · exact binEnt_symm (q0 v)
      have hsub_ge : 2 * q' * (Real.log 2 - binEnt (p0 u)) ≤ binEnt (g u v) - binEnt (p0 u) := by
        dsimp [g]
        have hpair := hge_half (p0 u) q' hp_b.1 hp_b.2 hq'0 hq'1
        rcases hq_case with hq'eq | hq'eq
        · rw [← hq'eq]; split_ifs <;> [exact hpair.1; exact hpair.2]
        · have hq0_eq : q0 v = 1 - q' := by linarith
          rw [hq0_eq, sub_sub_cancel]
          split_ifs <;> [exact hpair.2; exact hpair.1]
      have hcoeff : (binEnt (q0 v) - 1 / m ^ 2) / (4 * Real.log m) ≤ 2 * q' := by
        rw [← hbin_eq]
        by_cases hge : 1 / m ^ 2 ≤ binEnt q'
        · have hq'_pos : 0 < q' := by
            rcases eq_or_lt_of_le hq'0 with rfl | hpos
            · exfalso
              have h0 : binEnt 0 = 0 := by simp [binEnt]
              rw [h0] at hge
              have : (0 : ℝ) < 1 / m ^ 2 := by positivity
              linarith
            · exact hpos
          have hmul := binEnt_le_mul_log hq'_pos hq'1 hm hge
          have h1 : (binEnt q' - 1 / m ^ 2) / (4 * Real.log m) ≤ binEnt q' / (4 * Real.log m) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith [(by positivity : 0 ≤ 1 / m ^ 2)]
          have hmul' : binEnt q' ≤ (2 * q') * (4 * Real.log m) := by linarith
          have hm2 : (0 : ℝ) ≤ 1 / m ^ 2 := by positivity
          rw [div_le_iff₀ (by positivity : 0 < 4 * Real.log m)]
          linarith
        · push Not at hge
          have hneg : (binEnt q' - 1 / m ^ 2) / (4 * Real.log m) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          linarith
      exact (mul_le_mul_of_nonneg_right hcoeff hdef_nn).trans hsub_ge
    by_cases hq_le : q0 v ≤ 1 / 2
    · exact hgain_q (q0 v) hq_b.1 hq_le (Or.inl rfl)
    · exact hgain_q (1 - q0 v) (sub_nonneg.mpr hq_b.2) (by linarith) (Or.inr rfl)
  have hp_sum : ∑ u : Fin (2 ^ i), prefDist p i u = 1 := by
    simp only [prefDist]
    rw [Finset.sum_comm]
    calc ∑ x : ZMod (2 ^ k), ∑ u : Fin (2 ^ i), (if prefAt i x.val = u then p x else 0)
        = ∑ x : ZMod (2 ^ k), p x := Finset.sum_congr rfl fun x _ => by simp
      _ = 1 := hp.2
  have hq_sum : ∑ v : Fin (2 ^ i), prefDist q i v = 1 := by
    simp only [prefDist]
    rw [Finset.sum_comm]
    calc ∑ y : ZMod (2 ^ k), ∑ v : Fin (2 ^ i), (if prefAt i y.val = v then q y else 0)
        = ∑ y : ZMod (2 ^ k), q y := Finset.sum_congr rfl fun y _ => by simp
      _ = 1 := hq.2
  have hsum_ineq :
      ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
        (prefDist p i uv.1 * prefDist q i uv.2) *
          (((binEnt (q0 uv.2) - 1 / m ^ 2) / (4 * Real.log m)) * (Real.log 2 - binEnt (p0 uv.1))) ≤
      ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
        (prefDist p i uv.1 * prefDist q i uv.2) * (binEnt (g uv.1 uv.2) - binEnt (p0 uv.1)) := by
    apply Finset.sum_le_sum
    intro uv _
    exact mul_le_mul_of_nonneg_left (hpoint uv.1 uv.2)
      (mul_nonneg (hp_dist_nn uv.1) (hq_dist_nn uv.2))
  have hlhs_eq :
      ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
        (prefDist p i uv.1 * prefDist q i uv.2) *
          (((binEnt (q0 uv.2) - 1 / m ^ 2) / (4 * Real.log m)) * (Real.log 2 - binEnt (p0 uv.1))) =
      ((condBitEnt q i - 1 / m ^ 2) / (4 * Real.log m)) * condBitDeficit p i := by
    rw [Fintype.sum_prod_type]
    have hfactor : ∀ u v : Fin (2 ^ i),
        (prefDist p i u * prefDist q i v) *
          (((binEnt (q0 v) - 1 / m ^ 2) / (4 * Real.log m)) * (Real.log 2 - binEnt (p0 u))) =
        (prefDist p i u * (Real.log 2 - binEnt (p0 u))) *
          (prefDist q i v * ((binEnt (q0 v) - 1 / m ^ 2) / (4 * Real.log m))) := fun u v => by ring
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∑ u : Fin (2 ^ i), prefDist p i u * (Real.log 2 - binEnt (p0 u)) =
        condBitDeficit p i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      rfl
    have h2 : ∑ v : Fin (2 ^ i), prefDist q i v * ((binEnt (q0 v) - 1 / m ^ 2) / (4 * Real.log m)) =
        (condBitEnt q i - 1 / m ^ 2) / (4 * Real.log m) := by
      have hsub : ∀ v, prefDist q i v * ((binEnt (q0 v) - 1 / m ^ 2) / (4 * Real.log m)) =
          (prefDist q i v * binEnt (q0 v) - prefDist q i v * (1 / m ^ 2)) / (4 * Real.log m) := by
        intro v; ring
      simp_rw [hsub, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
      rfl
    rw [h1, h2, mul_comm]
  have hrhs_eq :
      ∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
        (prefDist p i uv.1 * prefDist q i uv.2) * (binEnt (g uv.1 uv.2) - binEnt (p0 uv.1)) =
      (∑ uv : Fin (2 ^ i) × Fin (2 ^ i),
        (prefDist p i uv.1 * prefDist q i uv.2) * binEnt (g uv.1 uv.2)) - condBitEnt p i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    calc ∑ u : Fin (2 ^ i), ∑ v : Fin (2 ^ i), prefDist p i u * prefDist q i v * binEnt (p0 u)
        = ∑ u : Fin (2 ^ i), (prefDist p i u * binEnt (p0 u)) *
            ∑ v : Fin (2 ^ i), prefDist q i v := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
      _ = condBitEnt p i := by simp [hq_sum, condBitEnt, p0]
  linarith

/- ### Section 4b: Core Divisor `Mcore`, Prime Pools, and Dyadic Contraction -/

@[category API, AMS 11]
private def Ppool (m : ℕ) : Finset ℕ := (Finset.Icc 3 (m / 8)).filter Nat.Prime

@[category API, AMS 11]
private def Qtag (m : ℕ) : Finset ℕ := (Finset.Ioc (m / 4) (m / 2)).filter Nat.Prime

@[category API, AMS 11]
private def Mcore (m : ℕ) : ℕ := 2 ^ (m / 4) * primorial m

@[category API, AMS 11]
private lemma Mcore_pos (m : ℕ) : 0 < Mcore m :=
  Nat.mul_pos (pow_pos (by omega) _) (primorial_pos m)

@[category API, AMS 11]
private lemma Mcore_le (m : ℕ) : Mcore m ≤ 2 ^ (3 * m) := by
  have h1 : 2 ^ (m / 4) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : primorial m ≤ 2 ^ (2 * m) := by
    calc primorial m ≤ 4 ^ m := primorial_le_four_pow m
      _ = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul]
  calc Mcore m = 2 ^ (m / 4) * primorial m := rfl
    _ ≤ 2 ^ m * 2 ^ (2 * m) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (3 * m) := by rw [← pow_add]; congr 1; omega

@[category API, AMS 11]
private lemma Mcore_step_dvd (m : ℕ) (hm : 8 ≤ m) :
    2 ^ (m / 8) * Mcore (m / 2) ∣ Mcore m := by
  have h1 : 2 ^ (m / 8) * 2 ^ ((m / 2) / 4) ∣ 2 ^ (m / 4) := by
    rw [← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  have h2 : primorial (m / 2) ∣ primorial m := primorial_mono (by omega)
  calc 2 ^ (m / 8) * Mcore (m / 2)
      = (2 ^ (m / 8) * 2 ^ ((m / 2) / 4)) * primorial (m / 2) := by
          dsimp [Mcore]; ring
    _ ∣ 2 ^ (m / 4) * primorial m := Nat.mul_dvd_mul h1 h2

@[category API, AMS 11]
private lemma Mcore_dvd_factorial (n : ℕ) (hn : 4 ≤ n) : Mcore n ∣ n.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlog : 1 ∈ Finset.Ico 1 (Nat.log 2 n + 1) := by
    rw [Finset.mem_Ico]
    exact ⟨le_rfl, Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le (by omega) (by omega)).mpr
      (by omega))⟩
  have h2_le : n / 2 ≤ padicValNat 2 n.factorial := by
    rw [padicValNat_factorial (Nat.lt_succ_self _)]
    calc n / 2 = n / 2 ^ 1 := by simp
      _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log 2 n + 1), n / 2 ^ i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (n / 2 ^ i)) hlog
  have h2_dvd : 2 ^ (n / 2) ∣ n.factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mpr h2_le
  set O := ∏ p ∈ (Finset.Icc 3 n).filter Nat.Prime, p
  have hO_dvd : O ∣ n.factorial := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact Nat.prime_iff.mp (Finset.mem_filter.mp hp).2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      exact hp.2.dvd_factorial.mpr (by omega)
  have hcop : Nat.Coprime (2 ^ (n / 2)) O := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have := Nat.le_of_dvd (by omega) h
      have := hp.2.eq_two_or_odd
      omega
  have hmul_dvd : 2 ^ (n / 2) * O ∣ n.factorial :=
    hcop.mul_dvd_of_dvd_of_dvd h2_dvd hO_dvd
  have hprim_eq : primorial n = 2 * O := by
    have hsplit : (Finset.Icc 1 n).filter Nat.Prime =
        insert 2 ((Finset.Icc 3 n).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact Or.inl rfl
        · have := hp.two_le; exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hnot : 2 ∉ (Finset.Icc 3 n).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    simp only [primorial, hsplit, Finset.prod_insert hnot, O]
  have hm_eq : Mcore n = 2 ^ (n / 4 + 1) * O := by
    dsimp [Mcore]; rw [hprim_eq, pow_succ]; ring
  rw [hm_eq]
  exact (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) O).trans hmul_dvd

@[category API, AMS 11]
private lemma Ppool_card_lower (m : ℕ) (hm : 2 ^ 20 ≤ m) :
    m ≤ 80 * (Nat.log 2 m + 2) * (Ppool m).card := by
  have hsub : (Finset.Ioc (m / 16) (2 * (m / 16))).filter Nat.Prime ⊆ Ppool m := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Ppool] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hcard : ((Finset.Ioc (m / 16) (2 * (m / 16))).filter Nat.Prime).card ≤ (Ppool m).card :=
    Finset.card_le_card hsub
  have hlow := primes_Ioc_card_lower (m / 16) (by omega)
  have hlog : Nat.log 2 (m / 16) ≤ Nat.log 2 m := Nat.log_mono_right (by omega)
  have hm16 : m ≤ 20 * (m / 16) := by omega
  nlinarith

@[category API, AMS 11]
private lemma Qtag_card_lower (m : ℕ) (hm : 2 ^ 20 ≤ m) :
    m ≤ 20 * (Nat.log 2 m + 2) * (Qtag m).card := by
  have hsub : (Finset.Ioc (m / 4) (2 * (m / 4))).filter Nat.Prime ⊆ Qtag m := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Qtag] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hcard : ((Finset.Ioc (m / 4) (2 * (m / 4))).filter Nat.Prime).card ≤ (Qtag m).card :=
    Finset.card_le_card hsub
  have hlow := primes_Ioc_card_lower (m / 4) (by omega)
  have hlog : Nat.log 2 (m / 4) ≤ Nat.log 2 m := Nat.log_mono_right (by omega)
  have hm4 : m ≤ 5 * (m / 4) := by omega
  nlinarith

@[category API, AMS 11]
private lemma Qtag_disjoint_Ppool (m : ℕ) : Disjoint (Ppool m) (Qtag m) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Ppool, Qtag, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
  omega

@[category API, AMS 11]
private lemma Ppool_dvd_Mcore {m p : ℕ} (hp : p ∈ Ppool m) : p ∣ Mcore m := by
  simp only [Ppool, Finset.mem_filter, Finset.mem_Icc] at hp
  have hdvd : p ∣ primorial m := Finset.dvd_prod_of_mem _ (by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩)
  exact hdvd.trans (dvd_mul_left _ _)

@[category API, AMS 11]
private lemma Qtag_dvd_Mcore {m p : ℕ} (hp : p ∈ Qtag m) : p ∣ Mcore m := by
  simp only [Qtag, Finset.mem_filter, Finset.mem_Ioc] at hp
  have hdvd : p ∣ primorial m := Finset.dvd_prod_of_mem _ (by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩)
  exact hdvd.trans (dvd_mul_left _ _)

@[category API, AMS 11]
private lemma finset_negMulLog_concave {ι : Type*} (s : Finset ι) (a f : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hf0 : ∀ j ∈ s, 0 ≤ f j) :
    ∑ j ∈ s, a j * Real.negMulLog (f j) ≤
      (∑ j ∈ s, a j) * Real.negMulLog ((∑ j ∈ s, a j * f j) / (∑ j ∈ s, a j)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    have ha_j : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have ha_s : ∀ k ∈ s, 0 ≤ a k := fun k hk => ha k (Finset.mem_insert_of_mem hk)
    have hf0_j : 0 ≤ f j := hf0 j (Finset.mem_insert_self j s)
    have hf0_s : ∀ k ∈ s, 0 ≤ f k := fun k hk => hf0 k (Finset.mem_insert_of_mem hk)
    have ih' := ih ha_s hf0_s
    set B := ∑ k ∈ s, a k
    set F := ∑ k ∈ s, a k * f k
    have hB0 : 0 ≤ B := Finset.sum_nonneg ha_s
    have hF0 : 0 ≤ F := Finset.sum_nonneg fun k hk => mul_nonneg (ha_s k hk) (hf0_s k hk)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    rcases eq_or_lt_of_le (add_nonneg ha_j hB0) with hAB0 | hAB_pos
    · have haj0 : a j = 0 := by linarith
      have hB0' : B = 0 := by linarith
      have hF0' : F = 0 := by
        have h0 : ∀ k ∈ s, a k = 0 := fun k hk =>
          le_antisymm (by have := Finset.single_le_sum ha_s hk; linarith) (ha_s k hk)
        exact Finset.sum_eq_zero fun k hk => by simp [h0 k hk]
      have hB_eq : (∑ x ∈ s, a x) = 0 := hB0'
      have hsum_le : ∑ k ∈ s, a k * Real.negMulLog (f k) ≤ 0 := by
        calc ∑ k ∈ s, a k * Real.negMulLog (f k) ≤ B * Real.negMulLog (F / B) := ih'
          _ = 0 := by simp [hB0']
      have haj_eq : a j * Real.negMulLog (f j) = 0 := by simp [haj0]
      have hrhs_eq : (a j + ∑ x ∈ s, a x) *
          Real.negMulLog ((a j * f j + ∑ x ∈ s, a x * f x) / (a j + ∑ x ∈ s, a x)) = 0 := by
        simp [haj0, hB_eq]
      linarith
    · rcases eq_or_lt_of_le hB0 with hB0' | hB_pos
      · have hB_eq : (∑ x ∈ s, a x) = 0 := hB0'.symm
        have hF0' : F = 0 := by
          have : ∀ k ∈ s, a k = 0 := fun k hk =>
            le_antisymm (by
              have hle := Finset.single_le_sum ha_s hk
              linarith [hB0']) (ha_s k hk)
          exact Finset.sum_eq_zero fun k hk => by simp [this k hk]
        have hF_eq : (∑ x ∈ s, a x * f x) = 0 := hF0'
        have hsum_le : ∑ k ∈ s, a k * Real.negMulLog (f k) ≤ 0 := by
          calc ∑ k ∈ s, a k * Real.negMulLog (f k) ≤ B * Real.negMulLog (F / B) := ih'
            _ = 0 := by simp [← hB0']
        rw [hB_eq, hF_eq, add_zero, add_zero, mul_div_cancel_left₀ _ (by linarith : a j ≠ 0)]
        linarith
      · have hc := negMulLog_concave hf0_j (div_nonneg hF0 hB_pos.le)
          (div_nonneg hB_pos.le hAB_pos.le) ((div_le_one hAB_pos).mpr (by linarith))
        have h1 : 1 - B / (a j + B) = a j / (a j + B) := by
          field_simp [hAB_pos.ne']; ring
        have h2 : a j / (a j + B) * f j + B / (a j + B) * (F / B) =
            (a j * f j + F) / (a j + B) := by
          field_simp [hAB_pos.ne', hB_pos.ne']
        rw [h1, h2] at hc
        have hmul := mul_le_mul_of_nonneg_left hc hAB_pos.le
        have h3 : (a j + B) * (a j / (a j + B) * Real.negMulLog (f j) +
            B / (a j + B) * Real.negMulLog (F / B)) =
            a j * Real.negMulLog (f j) + B * Real.negMulLog (F / B) := by
          field_simp [hAB_pos.ne']
        linarith

@[category API, AMS 11]
private lemma finset_ent_concave {α ι : Type*} [Fintype α] (s : Finset ι)
    (w : ι → ℝ) (ps : ι → α → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hw1 : ∑ j ∈ s, w j = 1) (hps : ∀ j ∈ s, isProb (ps j)) :
    ∑ j ∈ s, w j * ent (ps j) ≤ ent (fun x => ∑ j ∈ s, w j * ps j x) := by
  have hpoint : ∀ x : α,
      ∑ j ∈ s, w j * Real.negMulLog (ps j x) ≤
        Real.negMulLog (∑ j ∈ s, w j * ps j x) := fun x => by
    have h := finset_negMulLog_concave s w (fun j => ps j x) hw (fun j hj => (hps j hj).1 x)
    rwa [hw1, one_mul, div_one] at h
  calc ∑ j ∈ s, w j * ent (ps j)
      = ∑ j ∈ s, ∑ x : α, w j * Real.negMulLog (ps j x) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [ent, Finset.mul_sum]
    _ = ∑ x : α, ∑ j ∈ s, w j * Real.negMulLog (ps j x) := Finset.sum_comm
    _ ≤ ∑ x : α, Real.negMulLog (∑ j ∈ s, w j * ps j x) :=
          Finset.sum_le_sum fun x _ => hpoint x
    _ = ent (fun x => ∑ j ∈ s, w j * ps j x) := rfl

@[category API, AMS 11]
private lemma addDist_avg {k : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (p : ZMod (2 ^ k) → ℝ) (qs : ι → ZMod (2 ^ k) → ℝ) :
    addDist p (fun y => ∑ j ∈ s, w j * qs j y) =
      fun z => ∑ j ∈ s, w j * addDist p (qs j) z := by
  ext z
  simp only [addDist]
  calc ∑ x : ZMod (2 ^ k), p x * ∑ j ∈ s, w j * qs j (z - x)
      = ∑ x : ZMod (2 ^ k), ∑ j ∈ s, w j * (p x * qs j (z - x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ s, ∑ x : ZMod (2 ^ k), w j * (p x * qs j (z - x)) := Finset.sum_comm
    _ = ∑ j ∈ s, w j * ∑ x : ZMod (2 ^ k), p x * qs j (z - x) := by
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

@[category API, AMS 11]
private lemma support_card_lower_of_deficit {k : ℕ} {p : ZMod (2 ^ k) → ℝ}
    (hp : isProb p) (hdef : deficit p < 1 / 4) :
    2 ^ k < 2 * (Finset.univ.filter (fun z : ZMod (2 ^ k) => 0 < p z)).card := by
  set S := Finset.univ.filter (fun z : ZMod (2 ^ k) => 0 < p z)
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∀ z : ZMod (2 ^ k), p z = 0 := fun z => by
      have hz : z ∉ S := by rw [h]; exact Finset.notMem_empty z
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz
      exact le_antisymm hz (hp.1 z)
    have hsum : ∑ z : ZMod (2 ^ k), p z = 0 := Finset.sum_eq_zero fun z _ => h0 z
    linarith [hp.2]
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hent_le : ent p ≤ Real.log S.card := by
    have hsum_S : ∑ z ∈ S, p z = 1 := by
      have hsub : ∑ z : ZMod (2 ^ k), p z = ∑ z ∈ S, p z := by
        refine (Finset.sum_subset
          (Finset.filter_subset (fun z : ZMod (2 ^ k) => 0 < p z) Finset.univ)
          (fun (z : ZMod (2 ^ k)) _ hz => ?_)).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz
        exact le_antisymm hz (hp.1 z)
      linarith [hp.2]
    have h1 : ent p - Real.log S.card =
        ∑ z ∈ S, p z * Real.log (1 / (p z * S.card)) := by
      have hent_S : ent p = ∑ z ∈ S, Real.negMulLog (p z) := by
        simp only [ent]
        refine (Finset.sum_subset (Finset.filter_subset (fun z => 0 < p z) Finset.univ)
          fun z _ hz => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz
        have hp0 : p z = 0 := le_antisymm hz (hp.1 z)
        simp [hp0]
      rw [hent_S]
      calc ∑ z ∈ S, Real.negMulLog (p z) - Real.log S.card
          = ∑ z ∈ S, (p z * (-Real.log (p z)) - p z * Real.log S.card) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_S, one_mul]
              simp only [Real.negMulLog, neg_mul, mul_neg]
        _ = ∑ z ∈ S, p z * Real.log (1 / (p z * S.card)) := by
              refine Finset.sum_congr rfl fun z hz => ?_
              have hpz : 0 < p z := (Finset.mem_filter.mp hz).2
              rw [one_div, Real.log_inv, Real.log_mul hpz.ne' hS_pos.ne']
              ring
    have h2 : ∑ z ∈ S, p z * Real.log (1 / (p z * S.card)) ≤ 0 := by
      calc ∑ z ∈ S, p z * Real.log (1 / (p z * S.card))
          ≤ ∑ z ∈ S, p z * (1 / (p z * S.card) - 1) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hpz : 0 < p z := (Finset.mem_filter.mp hz).2
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos hpz hS_pos))) hpz.le
        _ = ∑ z ∈ S, (1 / (S.card : ℝ) - p z) := by
            refine Finset.sum_congr rfl fun z hz => ?_
            have hpz : 0 < p z := (Finset.mem_filter.mp hz).2
            field_simp [hpz.ne', hS_pos.ne']
        _ = 1 - 1 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_S]
            field_simp [hS_pos.ne']
        _ = 0 := by ring
    linarith
  have hdef_eq : deficit p = k * Real.log 2 - ent p := by
    simp [deficit, ZMod.card, Real.log_pow]
  have hlog_lt : k * Real.log 2 - 1 / 4 < Real.log S.card := by linarith
  have hexp : Real.exp (k * Real.log 2 - 1 / 4) < S.card := by
    calc Real.exp (k * Real.log 2 - 1 / 4) < Real.exp (Real.log S.card) :=
          Real.exp_lt_exp.mpr hlog_lt
      _ = S.card := Real.exp_log hS_pos
  have hexp_eq : Real.exp (k * Real.log 2 - 1 / 4) = (2 : ℝ) ^ k * Real.exp (-(1 / 4)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp_lo : (1 / 2 : ℝ) < Real.exp (-(1 / 4)) := by
    have hinv : Real.exp (-(1 / 4)) = (Real.exp (1 / 4))⁻¹ := Real.exp_neg (1 / 4)
    have hle : Real.exp (1 / 4) < 2 := by
      have h1 := Real.exp_one_lt_d9
      have h4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      by_contra hge
      push Not at hge
      have h16 : (16 : ℝ) ≤ Real.exp (1 / 4 : ℝ) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ Real.exp (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      linarith
    rw [hinv, one_div]
    exact inv_lt_inv₀ (by norm_num) (Real.exp_pos _) |>.mpr hle
  have hcast : ((2 ^ k : ℕ) : ℝ) < 2 * (S.card : ℝ) := by
    have hpow : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
    rw [hpow]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  exact_mod_cast hcast

@[category API, AMS 11]
private def mulPow2Dist {k : ℕ} (a : ℕ) (p₀ : ZMod (2 ^ k) → ℝ)
    (y : ZMod (2 ^ k)) : ℝ :=
  ∑ x : ZMod (2 ^ k), if (2 ^ a : ZMod (2 ^ k)) * x = y then p₀ x else 0

@[category API, AMS 11]
private lemma isProb_mulPow2Dist {k : ℕ} (a : ℕ) {p₀ : ZMod (2 ^ k) → ℝ}
    (hp₀ : isProb p₀) : isProb (mulPow2Dist a p₀) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => by
    split_ifs <;> [exact hp₀.1 x; exact le_rfl], ?_⟩
  simp only [mulPow2Dist]
  rw [Finset.sum_comm]
  calc ∑ x : ZMod (2 ^ k), ∑ y : ZMod (2 ^ k),
        (if (2 ^ a : ZMod (2 ^ k)) * x = y then p₀ x else 0)
      = ∑ x : ZMod (2 ^ k), p₀ x := Finset.sum_congr rfl fun x _ => by simp
    _ = 1 := hp₀.2

@[category API, AMS 11]
private lemma condBitEnt_mulPow2Dist {k : ℕ} (a i : ℕ) (hai : a ≤ i) (hik : i < k)
    (p₀ : ZMod (2 ^ k) → ℝ) :
    condBitEnt (mulPow2Dist a p₀) i = condBitEnt p₀ (i - a) := by
  have h2a_dvd_i : 2 ^ a ∣ 2 ^ i := Nat.pow_dvd_pow 2 hai
  have h2i_dvd_k : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 hik.le
  have h2i1_dvd_k : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hik
  have hdiv_lt : ∀ u : Fin (2 ^ i), u.val / 2 ^ a < 2 ^ (i - a) := fun u => by
    have hu := u.isLt
    have hpow : 2 ^ i = 2 ^ a * 2 ^ (i - a) := by rw [← pow_add]; congr 1; omega
    exact Nat.div_lt_of_lt_mul (by omega)
  have h2a_val : ((2 ^ a : ZMod (2 ^ k))).val = 2 ^ a % 2 ^ k := by
    have h2a_eq : (2 : ZMod (2 ^ k)) ^ a = ((2 ^ a : ℕ) : ZMod (2 ^ k)) := by push_cast; rfl
    rw [h2a_eq, ZMod.val_natCast]
  have hpref_shift : ∀ x : ZMod (2 ^ k),
      (prefAt i ((2 ^ a : ZMod (2 ^ k)) * x).val).val =
        2 ^ a * (prefAt (i - a) x.val).val := by
    intro x
    simp only [prefAt, ZMod.val_mul, h2a_val]
    have hmod_k : (2 ^ a % 2 ^ k * x.val) % 2 ^ k % 2 ^ i = (2 ^ a * x.val) % 2 ^ i := by
      rw [Nat.mod_mod_of_dvd _ h2i_dvd_k, Nat.mul_mod, Nat.mod_mod_of_dvd (2 ^ a) h2i_dvd_k,
        ← Nat.mul_mod]
    rw [hmod_k]
    have hi_eq : i = a + (i - a) := by omega
    conv_lhs => rw [hi_eq, pow_add, Nat.mul_mod_mul_left]
  have hbit_shift : ∀ x : ZMod (2 ^ k),
      bitAt i ((2 ^ a : ZMod (2 ^ k)) * x).val = bitAt (i - a) x.val := by
    intro x
    ext
    simp only [bitAt, ZMod.val_mul, h2a_val]
    have h1 : (((2 ^ a % 2 ^ k * x.val) % 2 ^ k) / 2 ^ i) % 2 =
        ((2 ^ a * x.val) / 2 ^ i) % 2 := by
      have ha : ∀ n : ℕ, (n % 2 ^ (i + 1)) / 2 ^ i = (n / 2 ^ i) % 2 := fun n => by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [← ha, Nat.mod_mod_of_dvd _ h2i1_dvd_k, Nat.mul_mod,
        Nat.mod_mod_of_dvd (2 ^ a) h2i1_dvd_k, ← Nat.mul_mod, ha]
    rw [h1]
    have hi_eq : i = a + (i - a) := by omega
    conv_lhs => rw [hi_eq, pow_add, Nat.mul_div_mul_left _ _ (by positivity)]
  have hpd : ∀ u : Fin (2 ^ i),
      prefDist (mulPow2Dist a p₀) i u =
        if u.val % 2 ^ a = 0 then
          prefDist p₀ (i - a) ⟨u.val / 2 ^ a, hdiv_lt u⟩
        else 0 := by
    intro u
    simp only [prefDist, mulPow2Dist]
    have hsplit : ∀ x : ZMod (2 ^ k),
        (if prefAt i x.val = u then
          ∑ x_1 : ZMod (2 ^ k), if (2 ^ a : ZMod (2 ^ k)) * x_1 = x then p₀ x_1 else 0 else 0) =
        ∑ x_1 : ZMod (2 ^ k), if prefAt i x.val = u then
          (if (2 ^ a : ZMod (2 ^ k)) * x_1 = x then p₀ x_1 else 0) else 0 := fun x => by
      split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod (2 ^ k),
        (∑ y : ZMod (2 ^ k), if prefAt i y.val = u then
          if (2 ^ a : ZMod (2 ^ k)) * x = y then p₀ x else 0 else 0) =
        if prefAt i ((2 ^ a : ZMod (2 ^ k)) * x).val = u then p₀ x else 0 := by
      intro x
      rw [Finset.sum_eq_single ((2 ^ a : ZMod (2 ^ k)) * x)]
      · simp
      · intro y _ hy; simp [hy.symm]
      · simp
    simp_rw [hinner]
    by_cases hmod0 : u.val % 2 ^ a = 0
    · simp only [hmod0, ↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => ?_
      have heq : prefAt i ((2 ^ a : ZMod (2 ^ k)) * x).val = u ↔
          prefAt (i - a) x.val = ⟨u.val / 2 ^ a, hdiv_lt u⟩ := by
        rw [Fin.ext_iff, Fin.ext_iff, hpref_shift x]
        dsimp
        have hu_eq : u.val = 2 ^ a * (u.val / 2 ^ a) := by
          have := Nat.div_add_mod u.val (2 ^ a)
          omega
        constructor
        · intro h
          rw [hu_eq] at h
          exact Nat.mul_left_cancel (by positivity) h
        · intro h
          rw [h, ← hu_eq]
      simp [heq]
    · simp only [hmod0, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : prefAt i ((2 ^ a : ZMod (2 ^ k)) * x).val ≠ u := by
        intro heq
        have hval := congrArg Fin.val heq
        rw [hpref_shift x] at hval
        apply hmod0
        rw [← hval, Nat.mul_mod_right]
      simp [hne]
  have hpb : ∀ u : Fin (2 ^ i),
      prefBit0 (mulPow2Dist a p₀) i u =
        if u.val % 2 ^ a = 0 then
          prefBit0 p₀ (i - a) ⟨u.val / 2 ^ a, hdiv_lt u⟩
        else 0 := by
    intro u
    simp only [prefBit0, mulPow2Dist]
    have hsplit : ∀ x : ZMod (2 ^ k),
        (if prefAt i x.val = u ∧ bitAt i x.val = 0 then
          ∑ x_1 : ZMod (2 ^ k), if (2 ^ a : ZMod (2 ^ k)) * x_1 = x then p₀ x_1 else 0 else 0) =
        ∑ x_1 : ZMod (2 ^ k), if prefAt i x.val = u ∧ bitAt i x.val = 0 then
          (if (2 ^ a : ZMod (2 ^ k)) * x_1 = x then p₀ x_1 else 0) else 0 := fun x => by
      split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod (2 ^ k),
        (∑ y : ZMod (2 ^ k), if prefAt i y.val = u ∧ bitAt i y.val = 0 then
          if (2 ^ a : ZMod (2 ^ k)) * x = y then p₀ x else 0 else 0) =
        if prefAt i ((2 ^ a : ZMod (2 ^ k)) * x).val = u ∧
            bitAt i ((2 ^ a : ZMod (2 ^ k)) * x).val = 0 then p₀ x else 0 := by
      intro x
      rw [Finset.sum_eq_single ((2 ^ a : ZMod (2 ^ k)) * x)]
      · simp
      · intro y _ hy; simp [hy.symm]
      · simp
    simp_rw [hinner]
    by_cases hmod0 : u.val % 2 ^ a = 0
    · simp only [hmod0, ↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => ?_
      have heq : prefAt i ((2 ^ a : ZMod (2 ^ k)) * x).val = u ↔
          prefAt (i - a) x.val = ⟨u.val / 2 ^ a, hdiv_lt u⟩ := by
        rw [Fin.ext_iff, Fin.ext_iff, hpref_shift x]
        dsimp
        have hu_eq : u.val = 2 ^ a * (u.val / 2 ^ a) := by
          have := Nat.div_add_mod u.val (2 ^ a)
          omega
        constructor
        · intro h
          rw [hu_eq] at h
          exact Nat.mul_left_cancel (by positivity) h
        · intro h
          rw [h, ← hu_eq]
      have heq' : (prefAt i ((2 ^ a : ZMod (2 ^ k)) * x).val = u ∧ bitAt (i - a) x.val = 0) ↔
          (prefAt (i - a) x.val = ⟨u.val / 2 ^ a, hdiv_lt u⟩ ∧ bitAt (i - a) x.val = 0) :=
        and_congr_left' heq
      rw [hbit_shift x]
      simp only [heq']
    · simp only [hmod0, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : prefAt i ((2 ^ a : ZMod (2 ^ k)) * x).val ≠ u := by
        intro heq
        have hval := congrArg Fin.val heq
        rw [hpref_shift x] at hval
        apply hmod0
        rw [← hval, Nat.mul_mod_right]
      simp [hne]
  simp only [condBitEnt]
  let f : Fin (2 ^ (i - a)) → Fin (2 ^ i) := fun v =>
    ⟨2 ^ a * v.val, by
      have hv := v.isLt
      have hpow : 2 ^ i = 2 ^ a * 2 ^ (i - a) := by rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_left hv (by positivity)⟩
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hv
    ext
    have hval := congrArg Fin.val hv
    exact Nat.mul_left_cancel (by positivity) hval
  have hzero : ∀ u : Fin (2 ^ i), u ∉ Finset.univ.image f →
      prefDist (mulPow2Dist a p₀) i u *
        binEnt (prefBit0 (mulPow2Dist a p₀) i u / prefDist (mulPow2Dist a p₀) i u) = 0 := by
    intro u hu
    have hmod : u.val % 2 ^ a ≠ 0 := by
      intro h0
      apply hu
      rw [Finset.mem_image]
      refine ⟨⟨u.val / 2 ^ a, hdiv_lt u⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp [f]
      have := Nat.div_add_mod u.val (2 ^ a)
      omega
    simp [hpd u, hmod]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun u _ hu => hzero u hu)]
  rw [Finset.sum_image (fun v₁ _ v₂ _ h => hf_inj h)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hmod : (f v).val % 2 ^ a = 0 := Nat.mul_mod_right _ _
  have hdiv : (f v).val / 2 ^ a = v.val := Nat.mul_div_cancel_left _ (by positivity)
  have hfin : (⟨(f v).val / 2 ^ a, hdiv_lt (f v)⟩ : Fin (2 ^ (i - a))) = v := by
    ext; exact hdiv
  simp [hpd (f v), hpb (f v), hmod, hfin]

@[category API, AMS 11]
private lemma sum_condBitEnt_range {k : ℕ} {p : ZMod (2 ^ k) → ℝ} (hp : isProb p) (L : ℕ) :
    ∑ j ∈ Finset.range L, condBitEnt p j = ent (prefDist p L) := by
  have h : ∑ j ∈ Finset.range L, condBitEnt p j =
      ∑ j ∈ Finset.range L, (ent (prefDist p (j + 1)) - ent (prefDist p j)) :=
    Finset.sum_congr rfl fun j _ => condBitEnt_eq_sub hp j
  rw [h, Finset.sum_range_sub (fun j => ent (prefDist p j)) L, ent_prefDist_zero hp, sub_zero]

@[category API, AMS 11]
private noncomputable def uniformDist {k : ℕ} (S : Finset ℕ) (f : ℕ → ZMod (2 ^ k))
    (z : ZMod (2 ^ k)) : ℝ :=
  ((S.filter (fun y => f y = z)).card : ℝ) / (S.card : ℝ)

@[category API, AMS 11]
private lemma isProb_uniformDist {k : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (f : ℕ → ZMod (2 ^ k)) : isProb (uniformDist S f) := by
  refine ⟨fun z => by dsimp [uniformDist]; positivity, ?_⟩
  simp only [uniformDist, ← Finset.sum_div]
  have hsum : ∑ z : ZMod (2 ^ k), ((S.filter (fun y => f y = z)).card : ℝ) = (S.card : ℝ) := by
    have hnat : ∑ z : ZMod (2 ^ k), (S.filter (fun y => f y = z)).card = S.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hy⟩ => hy.1, fun hy => ⟨f y, hy, rfl⟩⟩
      · intro z₁ _ z₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        simp only [Finset.mem_filter] at hy₁ hy₂
        exact hne (hy₁.2.symm.trans hy₂.2)
    exact_mod_cast hnat
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hS.card_pos.ne')]

@[category API, AMS 11]
private lemma ent_prefDist_uniformDist {k L : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (f : ℕ → ZMod (2 ^ k))
    (hinj : ∀ y₁ ∈ S, ∀ y₂ ∈ S, (f y₁).val % 2 ^ L = (f y₂).val % 2 ^ L → y₁ = y₂) :
    ent (prefDist (uniformDist S f) L) = Real.log S.card := by
  have hpref : ∀ u : Fin (2 ^ L),
      prefDist (uniformDist S f) L u =
        if ∃ y ∈ S, (f y).val % 2 ^ L = u.val then (1 : ℝ) / S.card else 0 := by
    intro u
    simp only [prefDist, uniformDist]
    have h1 : ∀ z : ZMod (2 ^ k),
        (if prefAt L z.val = u then ((S.filter (fun y => f y = z)).card : ℝ) / S.card else 0) =
          (∑ y ∈ S, if f y = z ∧ prefAt L z.val = u then (1 : ℝ) / S.card else 0) := by
      intro z
      by_cases hz : prefAt L z.val = u
      · simp only [hz, ↓reduceIte, and_true]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      · simp [hz]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ y ∈ S,
        (∑ z : ZMod (2 ^ k), if f y = z ∧ prefAt L z.val = u then (1 : ℝ) / S.card else 0) =
          if (f y).val % 2 ^ L = u.val then (1 : ℝ) / S.card else 0 := by
      intro y _
      rw [Finset.sum_eq_single (f y)]
      · have heq : prefAt L (f y).val = u ↔ (f y).val % 2 ^ L = u.val := by
          simp [prefAt, Fin.ext_iff]
        simp only [heq, true_and]
      · intro z _ hz
        have hne : f y ≠ z := hz.symm
        simp [hne]
      · simp
    rw [Finset.sum_congr rfl h2]
    by_cases hex : ∃ y ∈ S, (f y).val % 2 ^ L = u.val
    · rw [if_pos hex]
      obtain ⟨y₀, hy₀, hu₀⟩ := hex
      rw [Finset.sum_eq_single y₀]
      · simp [hu₀]
      · intro y hy hy0
        have hne : (f y).val % 2 ^ L ≠ u.val := fun h =>
          hy0 (hinj y hy y₀ hy₀ (h.trans hu₀.symm))
        simp [hne]
      · intro h; exact absurd hy₀ h
    · simp only [hex, ↓reduceIte]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hne : (f y).val % 2 ^ L ≠ u.val := fun h => hex ⟨y, hy, h⟩
      simp [hne]
  let g : ℕ → Fin (2 ^ L) := fun y => ⟨(f y).val % 2 ^ L, Nat.mod_lt _ (by positivity)⟩
  have hg_inj : ∀ y₁ ∈ S, ∀ y₂ ∈ S, g y₁ = g y₂ → y₁ = y₂ := fun y₁ hy₁ y₂ hy₂ h =>
    hinj y₁ hy₁ y₂ hy₂ (congrArg Fin.val h)
  simp only [ent]
  have hzero : ∀ u : Fin (2 ^ L), u ∉ S.image g →
      Real.negMulLog (prefDist (uniformDist S f) L u) = 0 := by
    intro u hu
    have hno : ¬ ∃ y ∈ S, (f y).val % 2 ^ L = u.val := by
      rintro ⟨y, hy, hyu⟩
      apply hu
      rw [Finset.mem_image]
      exact ⟨y, hy, Fin.ext hyu⟩
    rw [hpref u]
    simp [hno]
  rw [← Finset.sum_subset (Finset.subset_univ (S.image g)) (fun u _ hu => hzero u hu)]
  rw [Finset.sum_image hg_inj]
  have hterm : ∀ y ∈ S, Real.negMulLog (prefDist (uniformDist S f) L (g y)) =
      Real.negMulLog ((1 : ℝ) / S.card) := by
    intro y hy
    rw [hpref (g y)]
    have hex : ∃ y' ∈ S, (f y').val % 2 ^ L = (g y).val := ⟨y, hy, rfl⟩
    rw [if_pos hex]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  rw [Real.negMulLog, one_div, Real.log_inv]
  field_simp [hS_pos.ne']

@[category API, AMS 11]
private lemma prod_id_inj_on_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {Z₁ Z₂ : Finset ℕ} (hZ₁ : Z₁ ⊆ P) (hZ₂ : Z₂ ⊆ P)
    (heq : Z₁.prod id = Z₂.prod id) : Z₁ = Z₂ := by
  ext p
  constructor
  · intro hp
    have hp_prime := hP p (hZ₁ hp)
    have hdvd : p ∣ Z₂.prod id := heq ▸ Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff (g := id)).mp hdvd
    have hq_prime := hP q (hZ₂ hq)
    have h1 := (Nat.dvd_prime hq_prime).mp hpq
    rcases h1 with h1 | h1
    · exact absurd h1 hp_prime.ne_one
    · rwa [h1]
  · intro hp
    have hp_prime := hP p (hZ₂ hp)
    have hdvd : p ∣ Z₁.prod id := heq.symm ▸ Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff (g := id)).mp hdvd
    have hq_prime := hP q (hZ₁ hq)
    have h1 := (Nat.dvd_prime hq_prime).mp hpq
    rcases h1 with h1 | h1
    · exact absurd h1 hp_prime.ne_one
    · rwa [h1]

@[category API, AMS 11]
private lemma log_lt_m_div_1000 {m : ℕ} (hm : 2 ^ 20 ≤ m) :
    Real.log m < (m : ℝ) / 1000 := by
  have hm_real : (2 ^ 20 : ℝ) ≤ m := by exact_mod_cast hm
  have hle : Real.log ((m : ℝ) / 2000) ≤ (m : ℝ) / 2000 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hle
  have h2000 : Real.log 2000 < 8 := by
    have : (2000 : ℝ) < Real.exp 8 := by
      have := Real.exp_one_gt_d9
      calc (2000 : ℝ) < 2 ^ 11 := by norm_num
        _ < (2.7 : ℝ) ^ 8 := by norm_num
        _ < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
        _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    rwa [← Real.log_lt_iff_lt_exp (by positivity)] at this
  linarith only [hle, h2000, hm_real]

@[category API, AMS 11]
private lemma dyadic_hm2_small {m : ℕ} (hm : 2 ^ 20 ≤ m) (hlogm_pos : 0 < Real.log m) :
    (1 / (m : ℝ) ^ 2) / (4 * Real.log m) ≤ 1 / (2 * 10 ^ 6 * (Real.log m) ^ 3) := by
  have hlog_lt : Real.log m < (m : ℝ) / 1000 := log_lt_m_div_1000 hm
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : 2 * (10 : ℝ) ^ 6 * (Real.log m) ^ 3 ≤
      2 * (10 : ℝ) ^ 6 * (Real.log m * ((m : ℝ) / 1000) ^ 2) := by
    have hsq : (Real.log m) ^ 2 ≤ ((m : ℝ) / 1000) ^ 2 :=
      pow_le_pow_left₀ hlogm_pos.le hlog_lt.le 2
    calc 2 * (10 : ℝ) ^ 6 * (Real.log m) ^ 3
        = (2 * (10 : ℝ) ^ 6 * Real.log m) * (Real.log m) ^ 2 := by ring
      _ ≤ (2 * (10 : ℝ) ^ 6 * Real.log m) * ((m : ℝ) / 1000) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * (10 : ℝ) ^ 6 * (Real.log m * ((m : ℝ) / 1000) ^ 2) := by ring
  have h2 : 2 * (10 : ℝ) ^ 6 * (Real.log m * ((m : ℝ) / 1000) ^ 2) =
      2 * Real.log m * (m : ℝ) ^ 2 := by ring
  have h3 : 2 * Real.log m * (m : ℝ) ^ 2 ≤ 4 * Real.log m * (m : ℝ) ^ 2 := by
    have : 0 ≤ Real.log m * (m : ℝ) ^ 2 := by positivity
    linarith only [this]
  linarith only [h1, h2, h3]

@[category API, AMS 11]
private lemma dyadic_block_gain_coeff {m A r : ℕ} (hm : 2 ^ 20 ≤ m) (hA_pos : (0 : ℝ) < A)
    (hlogm_pos : 0 < Real.log m) (hlog_nat : (Nat.log 2 m + 2 : ℝ) ≤ 2 * Real.log m)
    (hr_div_A : 1 / (120 * (Nat.log 2 m + 2 : ℝ)) ≤ (r : ℝ) / A) :
    1 / (240000 * (Real.log m) ^ 3) ≤
      ((r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) /
        (4 * (Nat.log 2 m + 1 : ℝ)) := by
  have hm_real : (2 ^ 20 : ℝ) ≤ m := by exact_mod_cast hm
  have hr_lo : 1 / (240 * Real.log m) ≤ (r : ℝ) / A := by
    calc 1 / (240 * Real.log m) ≤ 1 / (120 * (Nat.log 2 m + 2 : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          linarith only [hlog_nat]
      _ ≤ (r : ℝ) / A := hr_div_A
  have hm2_le : 1 / (m : ℝ) ^ 2 ≤ (r : ℝ) * Real.log 2 / (2 * A) := by
    have h1 : 1 / (m : ℝ) ^ 2 ≤ 1 / (720 * Real.log m * (m : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hlog_lt : Real.log m < (m : ℝ) / 1000 := log_lt_m_div_1000 hm
      have h720 : 720 * Real.log m ≤ m := by linarith only [hlog_lt, hm_real]
      nlinarith only [h720, hm_real]
    have h2 : 1 / (720 * Real.log m) ≤ (r : ℝ) * Real.log 2 / (2 * A) := by
      have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hmul_le : (1 / (240 * Real.log m)) * (1 / 3) ≤ ((r : ℝ) / A) * (Real.log 2 / 2) :=
        mul_le_mul hr_lo (by linarith only [hlog2]) (by positivity) (by positivity)
      calc 1 / (720 * Real.log m) = (1 / (240 * Real.log m)) * (1 / 3) := by ring
        _ ≤ ((r : ℝ) / A) * (Real.log 2 / 2) := hmul_le
        _ = (r : ℝ) * Real.log 2 / (2 * A) := by ring
    have h3 : 1 / (720 * Real.log m * (m : ℝ)) ≤ 1 / (720 * Real.log m) :=
      one_div_le_one_div_of_le (by positivity)
        (le_mul_of_one_le_right (by positivity) (by linarith only [hm_real]))
    linarith only [h1, h2, h3]
  have hnum : (r : ℝ) * Real.log 2 / (2 * A) ≤ (r : ℝ) * Real.log 2 / A - 1 / (m : ℝ) ^ 2 := by
    linarith only [hm2_le,
      show (r : ℝ) * Real.log 2 / A = 2 * ((r : ℝ) * Real.log 2 / (2 * A)) from by ring]
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h4 : 1 / (720 * Real.log m) ≤ (r : ℝ) * Real.log 2 / A - 1 / (m : ℝ) ^ 2 := by
    have h2 : 1 / (720 * Real.log m) ≤ (r : ℝ) * Real.log 2 / (2 * A) := by
      have hmul_le : (1 / (240 * Real.log m)) * (1 / 3) ≤ ((r : ℝ) / A) * (Real.log 2 / 2) :=
        mul_le_mul hr_lo (by linarith only [hlog2]) (by positivity) (by positivity)
      calc 1 / (720 * Real.log m) = (1 / (240 * Real.log m)) * (1 / 3) := by ring
        _ ≤ ((r : ℝ) / A) * (Real.log 2 / 2) := hmul_le
        _ = (r : ℝ) * Real.log 2 / (2 * A) := by ring
    linarith only [h2, hnum]
  have h5 : 1 / (240000 * (Real.log m) ^ 3) ≤
      (1 / (720 * Real.log m)) / (4 * Real.log m) / (4 * (Nat.log 2 m + 1 : ℝ)) := by
    have hnat_pos : (0 : ℝ) < Nat.log 2 m + 1 := by positivity
    have hnat_le : (Nat.log 2 m + 1 : ℝ) ≤ 2 * Real.log m := by linarith only [hlog_nat]
    rw [div_div, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc 720 * Real.log m * (4 * Real.log m * (4 * (Nat.log 2 m + 1 : ℝ)))
        ≤ 720 * Real.log m * (4 * Real.log m * (4 * (2 * Real.log m))) := by gcongr
      _ = 23040 * (Real.log m) ^ 3 := by ring
      _ ≤ 240000 * (Real.log m) ^ 3 := by gcongr; norm_num
  have h6 : (1 / (720 * Real.log m)) / (4 * Real.log m) / (4 * (Nat.log 2 m + 1 : ℝ)) ≤
      ((r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) /
        (4 * (Nat.log 2 m + 1 : ℝ)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right h4 (by positivity)
  linarith only [h5, h6]

@[category API, AMS 11]
private lemma dyadic_block_gain {m k L A : ℕ} (hm : 2 ^ 20 ≤ m) (hk_hi : k ≤ m / 8)
    (hL_lo : Nat.log 2 m + 2 ≤ L) (hLA : L < A) (hAk : A ≤ k) (hA_le_3L : A ≤ 3 * L)
    {p_tag : ℕ} (hp_tag : p_tag ∈ Qtag m) {p : ZMod (2 ^ k) → ℝ} (hp : isProb p)
    (hblock : deficit p / (4 * (Nat.log 2 m + 1 : ℝ)) ≤
      ∑ i ∈ Finset.Ico L A, condBitDeficit p i) :
    ∃ (S : Finset ℕ) (q : ZMod (2 ^ k) → ℝ),
      isProb q ∧
      (∀ y ∈ S, 0 < y ∧ y < m * 2 ^ A * 2 ^ L ∧ y ∣ Mcore m ∧
        (p_tag ∣ y ∧ ∀ qt ∈ Qtag m, qt ∣ y → qt = p_tag)) ∧
      (∀ z : ZMod (2 ^ k), 0 < q z → ∃ y ∈ S, (y : ZMod (2 ^ k)) = z) ∧
      deficit (addDist p q) ≤ (1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) * deficit p := by
  have hp_tag_prime : p_tag.Prime := (Finset.mem_filter.mp hp_tag).2
  have hp_tag_bounds : m / 4 < p_tag ∧ p_tag ≤ m / 2 := by
    simp only [Qtag, Finset.mem_filter, Finset.mem_Ioc] at hp_tag
    exact hp_tag.1
  have hp_tag_odd : p_tag % 2 = 1 := by
    rcases hp_tag_prime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hPpool_card : 100 ≤ (Ppool m).card := by
    have hlow := Ppool_card_lower m hm
    have hlog_le : Nat.log 2 m ≤ m / 20000 := by
      have h1 : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
      by_contra hlt
      push Not at hlt
      have h3 : 20000 * (m / 20000 + 1) > m := by omega
      have h4 : 2 ^ (Nat.log 2 m) ≥ 2 ^ (m / 20000 + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : ∀ n ≥ 19, 20000 * n < 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ k _ ih => rw [pow_succ']; omega
      have h6 := h5 (m / 20000 + 1) (by omega)
      omega
    by_contra hlt
    push Not at hlt
    have hmul : 80 * (Nat.log 2 m + 2) * (Ppool m).card ≤ 80 * (m / 20000 + 2) * 99 := by
      gcongr; omega
    omega
  set N := (Ppool m).card
  set r := min (N / 2) (L / (Nat.log 2 m + 1))
  have hr_pos : 1 ≤ r := by
    refine le_min (by omega) ?_
    exact Nat.div_pos (by omega) (by omega)
  have hr_le_N2 : r ≤ N / 2 := min_le_left _ _
  have hr_le_L : r * (Nat.log 2 m + 1) ≤ L := by
    calc r * (Nat.log 2 m + 1) ≤ (L / (Nat.log 2 m + 1)) * (Nat.log 2 m + 1) :=
          Nat.mul_le_mul_right _ (min_le_right _ _)
      _ ≤ L := Nat.div_mul_le_self L (Nat.log 2 m + 1)
  set Zset := ((Ppool m).powersetCard r).image (fun Z => Z.prod id)
  have hZset_ne : Zset.Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.powersetCard_nonempty.mpr (by omega)
  have hZ_lt : ∀ z ∈ Zset, 0 < z ∧ z < 2 ^ L ∧ z ∣ primorial m ∧
      (∀ q ∈ Qtag m, ¬ q ∣ z) := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨Z, hZ, rfl⟩ := hz
    rw [Finset.mem_powersetCard] at hZ
    have hZ_sub : Z ⊆ Ppool m := hZ.1
    have hZ_card : Z.card = r := hZ.2
    have hZ_pos : 0 < Z.prod id := Finset.prod_pos fun p hp =>
      (Finset.mem_filter.mp (hZ_sub hp)).2.pos
    have hZ_lt_pow : Z.prod id < 2 ^ L := by
      have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
      have hle1 : Z.prod id ≤ (m / 8) ^ r := by
        calc Z.prod id ≤ ∏ _p ∈ Z, (m / 8) := by
              apply Finset.prod_le_prod'
              intro p hp
              have hp' := hZ_sub hp
              simp only [Ppool, Finset.mem_filter, Finset.mem_Icc] at hp'
              exact hp'.1.2
          _ = (m / 8) ^ Z.card := Finset.prod_const _
          _ = (m / 8) ^ r := by rw [hZ_card]
      have hm8_lt : m / 8 < 2 ^ (Nat.log 2 m + 1) := by omega
      have hlt2 : (m / 8) ^ r < (2 ^ (Nat.log 2 m + 1)) ^ r :=
        Nat.pow_lt_pow_left hm8_lt (by omega)
      have hpow_le : (2 ^ (Nat.log 2 m + 1)) ^ r ≤ 2 ^ L := by
        rw [← pow_mul, mul_comm]
        exact Nat.pow_le_pow_right (by omega) hr_le_L
      omega
    have hZ_dvd : Z.prod id ∣ primorial m := by
      apply Finset.prod_primes_dvd
      · intro p hp; exact Nat.prime_iff.mp (Finset.mem_filter.mp (hZ_sub hp)).2
      · intro p hp
        have hp' := hZ_sub hp
        simp only [Ppool, Finset.mem_filter, Finset.mem_Icc] at hp'
        exact Finset.dvd_prod_of_mem _ (by
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hp'.2⟩)
    have hZ_nodvd : ∀ q ∈ Qtag m, ¬ q ∣ Z.prod id := by
      intro q hq hdvd
      have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
      obtain ⟨p, hp, hqp⟩ := (hq_prime.prime.dvd_finsetProd_iff (g := id)).mp hdvd
      have hp_prime : p.Prime := (Finset.mem_filter.mp (hZ_sub hp)).2
      have h1 := (Nat.dvd_prime hp_prime).mp hqp
      rcases h1 with h1 | h1
      · exact absurd h1 hq_prime.ne_one
      · have := Finset.disjoint_left.mp (Qtag_disjoint_Ppool m) (hZ_sub hp)
        exact this (h1 ▸ hq)
    exact ⟨hZ_pos, hZ_lt_pow, hZ_dvd, hZ_nodvd⟩
  have hZ_card : Zset.card = N.choose r := by
    rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
    intro Z₁ hZ₁ Z₂ hZ₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hZ₁ hZ₂
    exact prod_id_inj_on_primes (fun p hp => (Finset.mem_filter.mp hp).2)
      hZ₁.1 hZ₂.1 heq
  let p₀ : ZMod (2 ^ k) → ℝ := uniformDist Zset (fun z => (p_tag * z : ZMod (2 ^ k)))
  have hp₀ : isProb p₀ := isProb_uniformDist hZset_ne _
  let q_a : ℕ → ZMod (2 ^ k) → ℝ := fun a => mulPow2Dist a p₀
  have hqa_prob : ∀ a, isProb (q_a a) := fun a => isProb_mulPow2Dist a hp₀
  let q : ZMod (2 ^ k) → ℝ := fun y => ∑ a ∈ Finset.range A, (1 / (A : ℝ)) * q_a a y
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
  have hsum_w : ∑ _a ∈ Finset.range A, (1 / (A : ℝ)) = 1 := by
    simp [hA_pos.ne']
  have hq_prob : isProb q := by
    refine ⟨fun y => Finset.sum_nonneg fun a _ =>
      mul_nonneg (by positivity) ((hqa_prob a).1 y), ?_⟩
    rw [Finset.sum_comm]
    calc ∑ a ∈ Finset.range A, ∑ y : ZMod (2 ^ k), (1 / (A : ℝ)) * q_a a y
        = ∑ a ∈ Finset.range A, (1 / (A : ℝ)) * ∑ y : ZMod (2 ^ k), q_a a y := by
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a ∈ Finset.range A, (1 / (A : ℝ)) * 1 := by
            refine Finset.sum_congr rfl fun a _ => by rw [(hqa_prob a).2]
      _ = 1 := by simp [hA_pos.ne']
  set S := (Finset.range A ×ˢ Zset).image (fun az => p_tag * 2 ^ az.1 * az.2)
  refine ⟨S, q, hq_prob, ?_, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨⟨a, z⟩, haz, rfl⟩ := hy
    rw [Finset.mem_product, Finset.mem_range] at haz
    obtain ⟨hz_pos, hz_lt, hz_dvd, hz_nodvd⟩ := hZ_lt z haz.2
    have hp_tag_pos : 0 < p_tag := hp_tag_prime.pos
    have hm2_pos : 0 < m / 2 := by omega
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have h1 : p_tag ≤ m / 2 := hp_tag_bounds.2
      have h2 : 2 ^ a ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) haz.1.le
      calc p_tag * 2 ^ a * z ≤ (m / 2) * 2 ^ A * z := by gcongr
        _ < (m / 2) * 2 ^ A * 2 ^ L := Nat.mul_lt_mul_of_pos_left hz_lt (by positivity)
        _ ≤ m * 2 ^ A * 2 ^ L := by gcongr; omega
    · have h2_dvd : 2 ^ a ∣ 2 ^ (m / 4) := Nat.pow_dvd_pow 2 (by omega)
      have hp_dvd : p_tag ∣ primorial m := by
        refine Finset.dvd_prod_of_mem _ (by
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hp_tag_prime⟩)
      have hcop : Nat.Coprime p_tag z :=
        hp_tag_prime.coprime_iff_not_dvd.mpr (hz_nodvd p_tag hp_tag)
      have hpz_dvd : p_tag * z ∣ primorial m := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hz_dvd
      calc p_tag * 2 ^ a * z = 2 ^ a * (p_tag * z) := by ring
        _ ∣ 2 ^ (m / 4) * primorial m := Nat.mul_dvd_mul h2_dvd hpz_dvd
    · refine ⟨dvd_mul_of_dvd_left (dvd_mul_right p_tag _) _, fun qt hqt hdvd => ?_⟩
      have hqt_prime : qt.Prime := (Finset.mem_filter.mp hqt).2
      have hqt_gt2 : 2 < qt := by
        simp only [Qtag, Finset.mem_filter, Finset.mem_Ioc] at hqt
        omega
      have hnodvd2 : ¬ qt ∣ 2 ^ a := fun h => by
        have := hqt_prime.dvd_of_dvd_pow h
        have := Nat.le_of_dvd (by omega) this
        omega
      rcases hqt_prime.dvd_mul.mp hdvd with h1 | h2
      · rcases hqt_prime.dvd_mul.mp h1 with h11 | h12
        · exact ((Nat.dvd_prime hp_tag_prime).mp h11).resolve_left hqt_prime.ne_one
        · exact absurd h12 hnodvd2
      · exact absurd h2 (hz_nodvd qt hqt)
  · intro w hw
    have hex : ∃ a ∈ Finset.range A, 0 < q_a a w := by
      by_contra h
      push Not at h
      have h0 : q w = 0 := Finset.sum_eq_zero fun a ha => by
        have hle : q_a a w ≤ 0 := h a ha
        have hge : 0 ≤ q_a a w := (hqa_prob a).1 w
        simp [le_antisymm hle hge]
      linarith
    obtain ⟨a, ha, hqa_pos⟩ := hex
    simp only [q_a, mulPow2Dist] at hqa_pos
    have hex_x : ∃ x : ZMod (2 ^ k), (2 ^ a : ZMod (2 ^ k)) * x = w ∧ 0 < p₀ x := by
      by_contra h
      push Not at h
      have h0 : ∑ x : ZMod (2 ^ k),
          (if (2 ^ a : ZMod (2 ^ k)) * x = w then p₀ x else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          split_ifs with hx
          · exact le_antisymm (h x hx) (hp₀.1 x)
          · rfl
      linarith
    obtain ⟨x, hx_eq, hpx_pos⟩ := hex_x
    simp only [p₀, uniformDist] at hpx_pos
    have hfilt_ne :
        (Zset.filter (fun z : ℕ => (p_tag : ZMod (2 ^ k)) * (z : ZMod (2 ^ k)) = x)).Nonempty := by
      rw [← Finset.card_pos]
      by_contra h0
      rw [not_lt, Nat.le_zero] at h0
      have h0' : (Zset.filter (fun z : ℕ =>
          (p_tag : ZMod (2 ^ k)) * (z : ZMod (2 ^ k)) = x)).card = 0 := h0
      simp only [Finset.card_filter] at h0'
      have h0'' : (Zset.filter (fun z : ℕ => (p_tag * z : ZMod (2 ^ k)) = x)).card = 0 := by
        rw [Finset.card_filter]
        convert h0' using 2
      simp [h0''] at hpx_pos
    obtain ⟨z, hz⟩ := hfilt_ne
    rw [Finset.mem_filter] at hz
    refine ⟨p_tag * 2 ^ a * z, Finset.mem_image.mpr ⟨(a, z),
      Finset.mem_product.mpr ⟨ha, hz.1⟩, rfl⟩, ?_⟩
    push_cast
    calc (p_tag : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ a * (z : ZMod (2 ^ k))
        = (2 : ZMod (2 ^ k)) ^ a * ((p_tag : ZMod (2 ^ k)) * (z : ZMod (2 ^ k))) := by ring
      _ = (2 : ZMod (2 ^ k)) ^ a * x := by rw [hz.2]
      _ = w := hx_eq
  · have hent_p0_L : r * Real.log 2 ≤ ent (prefDist p₀ L) := by
      have hinj : ∀ z₁ ∈ Zset, ∀ z₂ ∈ Zset,
          ((p_tag * z₁ : ZMod (2 ^ k)).val % 2 ^ L) =
            ((p_tag * z₂ : ZMod (2 ^ k)).val % 2 ^ L) → z₁ = z₂ := by
        intro z₁ hz₁ z₂ hz₂ heq
        have h2L_dvd : 2 ^ L ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        have hmod1 : (p_tag * z₁ : ZMod (2 ^ k)).val % 2 ^ L = (p_tag * z₁) % 2 ^ L := by
          rw [← Nat.cast_mul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2L_dvd]
        have hmod2 : (p_tag * z₂ : ZMod (2 ^ k)).val % 2 ^ L = (p_tag * z₂) % 2 ^ L := by
          rw [← Nat.cast_mul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2L_dvd]
        rw [hmod1, hmod2] at heq
        have hcop : Nat.Coprime p_tag (2 ^ L) := by
          apply Nat.Coprime.pow_right
          exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hp_tag_odd)
        have h1_lt := (hZ_lt z₁ hz₁).2.1
        have h2_lt := (hZ_lt z₂ hz₂).2.1
        have hdvd_z : ((2 ^ L : ℕ) : ℤ) ∣ (p_tag : ℤ) * ((z₁ : ℤ) - z₂) := by
          have hmodeq : ((p_tag * z₁ : ℕ) : ℤ) ≡ ((p_tag * z₂ : ℕ) : ℤ) [ZMOD ((2 ^ L : ℕ) : ℤ)] :=
            by exact_mod_cast heq
          have hdvd_sub : ((2 ^ L : ℕ) : ℤ) ∣ (p_tag : ℤ) * (z₁ : ℤ) - (p_tag : ℤ) * (z₂ : ℤ) := by
            have := Int.modEq_iff_dvd.mp hmodeq.symm
            push_cast at this
            exact this
          rwa [← mul_sub] at hdvd_sub
        have hcop_z : IsCoprime (p_tag : ℤ) ((2 ^ L : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr hcop
        have hdvd_diff_z : ((2 ^ L : ℕ) : ℤ) ∣ (z₁ : ℤ) - z₂ :=
          hcop_z.symm.dvd_of_dvd_mul_left hdvd_z
        by_contra hne
        have hlt_abs : |(z₁ : ℤ) - z₂| < ((2 ^ L : ℕ) : ℤ) := by
          rw [abs_lt]
          omega
        have hne_z : (z₁ : ℤ) - z₂ ≠ 0 := by omega
        have hdvd_abs : ((2 ^ L : ℕ) : ℤ) ∣ |(z₁ : ℤ) - z₂| := by
          rcases abs_choice ((z₁ : ℤ) - z₂) with h | h <;> rw [h]
          · exact hdvd_diff_z
          · exact dvd_neg.mpr hdvd_diff_z
        have hle_abs : ((2 ^ L : ℕ) : ℤ) ≤ |(z₁ : ℤ) - z₂| :=
          Int.le_of_dvd (abs_pos.mpr hne_z) hdvd_abs
        omega
      have heq := ent_prefDist_uniformDist hZset_ne (fun z => (p_tag * z : ZMod (2 ^ k))) hinj
      rw [heq, hZ_card]
      have h2r_le : 2 ^ r ≤ N.choose r := by
        have hdesc : 2 ^ r * r.factorial ≤ N.descFactorial r := by
          have hprod1 : N.descFactorial r = ∏ j ∈ Finset.range r, (N - j) := by
            clear * -
            induction r with
            | zero => simp
            | succ r ih =>
              rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih]
              ring
          have hprod2 : 2 ^ r * r.factorial = ∏ j ∈ Finset.range r, (2 * (r - j)) := by
            clear * -
            induction r with
            | zero => simp
            | succ r ih =>
              rw [Finset.prod_range_succ']
              have hshift : ∏ k ∈ Finset.range r, 2 * (r + 1 - (k + 1)) =
                  ∏ k ∈ Finset.range r, 2 * (r - k) := by
                refine Finset.prod_congr rfl fun k _ => by omega
              rw [hshift, ← ih, Nat.factorial_succ, pow_succ]
              simp only [Nat.sub_zero]
              ring
          rw [hprod1, hprod2]
          apply Finset.prod_le_prod'
          intro j hj
          rw [Finset.mem_range] at hj
          omega
        have hmul := Nat.descFactorial_eq_factorial_mul_choose N r
        rw [hmul] at hdesc
        nlinarith [Nat.factorial_pos r]
      have h2r_real : (r : ℝ) * Real.log 2 ≤ Real.log ((N.choose r : ℕ) : ℝ) := by
        have h1 : ((2 ^ r : ℕ) : ℝ) ≤ (N.choose r : ℝ) := by exact_mod_cast h2r_le
        have h2 : Real.log ((2 ^ r : ℕ) : ℝ) ≤ Real.log (N.choose r : ℝ) :=
          Real.log_le_log (by positivity) h1
        rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
      linarith
    have hlogm_gt : (13 : ℝ) ≤ Real.log m := by
      have hm20 : ((2 ^ 20 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : (20 : ℝ) * Real.log 2 ≤ Real.log m := by
        calc (20 : ℝ) * Real.log 2 = Real.log ((2 ^ 20 : ℕ) : ℝ) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
          _ ≤ Real.log m := Real.log_le_log (by positivity) hm20
      nlinarith [Real.log_two_gt_d9]
    have hlogm_pos : 0 < Real.log m := by linarith
    have hcond_nn : ∀ a i, 0 ≤ condBitEnt (q_a a) i := fun a i => by
      simp only [condBitEnt]
      apply Finset.sum_nonneg
      intro u _
      have hu_nn : 0 ≤ prefDist (q_a a) i u := Finset.sum_nonneg fun x _ => by
        split_ifs <;> [exact (hqa_prob a).1 x; exact le_rfl]
      rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
      · simp [← hu0]
      · refine mul_nonneg hu_pos.le (binEnt_nonneg ?_ ?_)
        · exact div_nonneg (Finset.sum_nonneg fun x _ => by
            split_ifs <;> [exact (hqa_prob a).1 x; exact le_rfl]) hu_pos.le
        · rw [div_le_one hu_pos]
          have h1_nn : 0 ≤ prefBit1 (q_a a) i u := Finset.sum_nonneg fun x _ => by
            split_ifs <;> [exact (hqa_prob a).1 x; exact le_rfl]
          linarith [prefBit0_add_prefBit1 (q_a a) i u]
    have havg_ent : ∑ a ∈ Finset.range A, (1 / (A : ℝ)) * ent (addDist p (q_a a)) ≤
        ent (addDist p q) := by
      rw [show q = fun y => ∑ a ∈ Finset.range A, (1 / (A : ℝ)) * q_a a y from rfl]
      rw [addDist_avg]
      exact finset_ent_concave (Finset.range A) (fun _ => 1 / (A : ℝ))
        (fun a => addDist p (q_a a)) (fun _ _ => by positivity) hsum_w
        (fun a _ => isProb_addDist hp (hqa_prob a))
    have hstep_a : ∀ a ∈ Finset.range A,
        ∑ i ∈ Finset.range k, ((condBitEnt (q_a a) i - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) *
          condBitDeficit p i ≤ ent (addDist p (q_a a)) - ent p := by
      intro a _
      have heq : ent (addDist p (q_a a)) - ent p =
          ∑ i ∈ Finset.range k, (condBitEnt (addDist p (q_a a)) i - condBitEnt p i) := by
        rw [Finset.sum_sub_distrib, sum_condBitEnt (isProb_addDist hp (hqa_prob a)),
          sum_condBitEnt hp]
      rw [heq]
      refine Finset.sum_le_sum fun i hi => ?_
      exact bitwise_add_entropy_gain hp (hqa_prob a) (Finset.mem_range.mp hi) (by
        have h20 : (1048576 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1048576 ≤ m)
        linarith)
    have hsum_gain :
        ∑ i ∈ Finset.range k,
          (((∑ a ∈ Finset.range A, (1 / (A : ℝ)) * condBitEnt (q_a a) i) - 1 / (m : ℝ) ^ 2) /
            (4 * Real.log m)) * condBitDeficit p i ≤
        ent (addDist p q) - ent p := by
      have h1 : ∑ a ∈ Finset.range A, (1 / (A : ℝ)) *
          ∑ i ∈ Finset.range k, ((condBitEnt (q_a a) i - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) *
            condBitDeficit p i ≤ ent (addDist p q) - ent p := by
        calc ∑ a ∈ Finset.range A, (1 / (A : ℝ)) *
              ∑ i ∈ Finset.range k,
                ((condBitEnt (q_a a) i - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) *
                  condBitDeficit p i
            ≤ ∑ a ∈ Finset.range A, (1 / (A : ℝ)) * (ent (addDist p (q_a a)) - ent p) := by
              refine Finset.sum_le_sum fun a ha =>
                mul_le_mul_of_nonneg_left (hstep_a a ha) (by positivity)
          _ = (∑ a ∈ Finset.range A, (1 / (A : ℝ)) * ent (addDist p (q_a a))) - ent p := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_w, one_mul]
          _ ≤ ent (addDist p q) - ent p := by linarith
      have h2 :
          ∑ i ∈ Finset.range k,
            (((∑ a ∈ Finset.range A, (1 / (A : ℝ)) * condBitEnt (q_a a) i) - 1 / (m : ℝ) ^ 2) /
              (4 * Real.log m)) * condBitDeficit p i =
          ∑ a ∈ Finset.range A, (1 / (A : ℝ)) *
            ∑ i ∈ Finset.range k,
              ((condBitEnt (q_a a) i - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) *
                condBitDeficit p i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : ∀ a,
            (1 / (A : ℝ)) * (((condBitEnt (q_a a) i - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) *
              condBitDeficit p i) =
            ((1 / (A : ℝ)) * condBitEnt (q_a a) i - (1 / (A : ℝ)) * (1 / (m : ℝ) ^ 2)) /
              (4 * Real.log m) * condBitDeficit p i := fun a => by ring
        simp_rw [hsub, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hsum_w, one_mul]
      linarith
    have hblock_ent : ∀ i ∈ Finset.Ico L A,
        (r : ℝ) * Real.log 2 / A ≤ ∑ a ∈ Finset.range A, (1 / (A : ℝ)) * condBitEnt (q_a a) i := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hsub_rng : Finset.Ioc (i - L) i ⊆ Finset.range A := by
        intro a ha
        rw [Finset.mem_Ioc] at ha
        rw [Finset.mem_range]
        omega
      have hle_sum : ∑ a ∈ Finset.Ioc (i - L) i, condBitEnt (q_a a) i ≤
          ∑ a ∈ Finset.range A, condBitEnt (q_a a) i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_rng (fun a _ _ => hcond_nn a i)
      have hshift_sum : ∑ a ∈ Finset.Ioc (i - L) i, condBitEnt (q_a a) i =
          ∑ j ∈ Finset.range L, condBitEnt p₀ j := by
        have hterm : ∀ a ∈ Finset.Ioc (i - L) i,
            condBitEnt (q_a a) i = condBitEnt p₀ (i - a) := fun a ha => by
          rw [Finset.mem_Ioc] at ha
          exact condBitEnt_mulPow2Dist a i ha.2 (by omega) p₀
        rw [Finset.sum_congr rfl hterm]
        refine Finset.sum_nbij' (fun a => i - a) (fun j => i - j) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a ha; rw [Finset.mem_Ioc] at ha; rw [Finset.mem_range]; omega
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ioc]; omega
        · intro a ha; rw [Finset.mem_Ioc] at ha; omega
        · intro j hj; rw [Finset.mem_range] at hj; omega
      rw [sum_condBitEnt_range hp₀ L] at hshift_sum
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hent_p0_L.trans (hshift_sum.symm.trans_le hle_sum))
        hA_pos.le
    have hIco_sub : Finset.Ico L A ⊆ Finset.range k := fun i hi => by
      rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
    have hsplit_sum :
        (r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m) *
            ∑ i ∈ Finset.Ico L A, condBitDeficit p i -
          (1 / (m : ℝ) ^ 2) / (4 * Real.log m) * deficit p ≤
        ent (addDist p q) - ent p := by
      have h1 : ∑ i ∈ Finset.Ico L A,
            ((r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i +
          ∑ i ∈ (Finset.range k) \ Finset.Ico L A,
            (-(1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i ≤
          ∑ i ∈ Finset.range k,
            (((∑ a ∈ Finset.range A, (1 / (A : ℝ)) * condBitEnt (q_a a) i) - 1 / (m : ℝ) ^ 2) /
              (4 * Real.log m)) * condBitDeficit p i := by
        rw [← Finset.sum_sdiff hIco_sub, add_comm]
        apply add_le_add
        · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
            (condBitDeficit_nonneg hp i)
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hnn : 0 ≤ ∑ a ∈ Finset.range A, (1 / (A : ℝ)) * condBitEnt (q_a a) i :=
            Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) (hcond_nn a i)
          linarith
        · refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_
            (condBitDeficit_nonneg hp i)
          exact div_le_div_of_nonneg_right (sub_le_sub_right (hblock_ent i hi) _)
            (by positivity)
      have h2 : ∑ i ∈ (Finset.range k) \ Finset.Ico L A,
            (-(1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i ≥
          -(1 / (m : ℝ) ^ 2) / (4 * Real.log m) * deficit p := by
        rw [← Finset.mul_sum]
        have hle_def : ∑ i ∈ (Finset.range k) \ Finset.Ico L A, condBitDeficit p i ≤ deficit p := by
          rw [← sum_condBitDeficit hp]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun i _ _ => condBitDeficit_nonneg hp i)
        have hneg : -(1 / (m : ℝ) ^ 2) / (4 * Real.log m) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
        nlinarith
      rw [← Finset.mul_sum, neg_div] at h1
      rw [neg_div, neg_mul] at h2
      linarith [show -(1 / (m : ℝ) ^ 2) / (4 * Real.log m) =
        -(1 / (m : ℝ) ^ 2 / (4 * Real.log m)) from by ring,
        show -(1 / (m : ℝ) ^ 2 / (4 * Real.log m) * deficit p) =
        -(1 / (m : ℝ) ^ 2 / (4 * Real.log m)) * deficit p from by ring]
    have hr_div_A : 1 / (120 * (Nat.log 2 m + 2 : ℝ)) ≤ (r : ℝ) / A := by
      have hr_ge : (L : ℝ) / (2 * (Nat.log 2 m + 1 : ℝ)) ≤ r ∨
          (N : ℝ) / 3 ≤ r := by
        by_cases h : N / 2 ≤ L / (Nat.log 2 m + 1)
        · right
          have hr_eq : r = N / 2 := min_eq_left h
          have h3 : 3 * r ≥ N := by rw [hr_eq]; omega
          have hcast : (N : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast h3
          linarith
        · left
          push Not at h
          have hr_eq : r = L / (Nat.log 2 m + 1) := min_eq_right h.le
          have hle : L ≤ 2 * (Nat.log 2 m + 1) * r := by
            have hdiv : L < (Nat.log 2 m + 1) * (L / (Nat.log 2 m + 1) + 1) :=
              Nat.lt_mul_div_succ L (by omega)
            have h1 : 1 ≤ L / (Nat.log 2 m + 1) := Nat.div_pos (by omega) (by omega)
            rw [hr_eq]
            nlinarith
          have hcast : (L : ℝ) ≤ 2 * (Nat.log 2 m + 1 : ℝ) * (r : ℝ) := by exact_mod_cast hle
          rw [div_le_iff₀ (by positivity)]
          linarith
      rcases hr_ge with hL | hN
      · have hA_cast : (A : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast hA_le_3L
        rw [div_le_div_iff₀ (by positivity) hA_pos]
        have h1 : (L : ℝ) ≤ 2 * (Nat.log 2 m + 1 : ℝ) * (r : ℝ) := by
          rw [div_le_iff₀ (by positivity)] at hL
          linarith
        linarith
      · have hN_low : (m : ℝ) ≤ 80 * (Nat.log 2 m + 2 : ℝ) * (N : ℝ) := by
          exact_mod_cast Ppool_card_lower m hm
        have hAk_cast : (A : ℝ) ≤ (m : ℝ) / 8 := by
          have : 8 * A ≤ m := by omega
          have hcast : 8 * (A : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        rw [div_le_div_iff₀ (by positivity) hA_pos]
        nlinarith
    have hlog_nat : (Nat.log 2 m + 2 : ℝ) ≤ 2 * Real.log m := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 m) ≤ m := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
        calc (Nat.log 2 m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 m)) := by
              rw [Real.log_pow]
          _ ≤ Real.log m := Real.log_le_log (by positivity) h1
      nlinarith [Real.log_two_gt_d9]
    have hcoeff_main :
        1 / (240000 * (Real.log m) ^ 3) ≤
          ((r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) /
            (4 * (Nat.log 2 m + 1 : ℝ)) :=
      dyadic_block_gain_coeff hm hA_pos hlogm_pos hlog_nat hr_div_A
    have hm2_small : (1 / (m : ℝ) ^ 2) / (4 * Real.log m) ≤ 1 / (2 * 10 ^ 6 * (Real.log m) ^ 3) :=
      dyadic_hm2_small hm hlogm_pos
    have hdef_nn : 0 ≤ deficit p := deficit_nonneg hp
    have hmain_ge :
        1 / (240000 * (Real.log m) ^ 3) * deficit p ≤
          (r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m) *
            ∑ i ∈ Finset.Ico L A, condBitDeficit p i := by
      have hnn : 0 ≤ (r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m) := by
        have hpos : 0 < 1 / (240000 * (Real.log m) ^ 3) := by positivity
        have hdiv : 0 ≤ ((r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) /
            (4 * (Nat.log 2 m + 1 : ℝ)) := by linarith only [hcoeff_main, hpos]
        exact (div_nonneg_iff.mp hdiv).elim (fun h => h.1)
          (fun h => absurd h.2 (not_le.mpr (by positivity)))
      calc 1 / (240000 * (Real.log m) ^ 3) * deficit p
          ≤ ((r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) /
              (4 * (Nat.log 2 m + 1 : ℝ)) * deficit p :=
            mul_le_mul_of_nonneg_right hcoeff_main hdef_nn
        _ = (r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m) *
              (deficit p / (4 * (Nat.log 2 m + 1 : ℝ))) := by ring
        _ ≤ (r * Real.log 2 / A - 1 / (m : ℝ) ^ 2) / (4 * Real.log m) *
              ∑ i ∈ Finset.Ico L A, condBitDeficit p i :=
            mul_le_mul_of_nonneg_left hblock hnn
    have hdef_diff : deficit (addDist p q) - deficit p = -(ent (addDist p q) - ent p) := by
      simp only [deficit]; ring
    have hgain_final : 1 / (10 ^ 6 * (Real.log m) ^ 3) * deficit p ≤ ent (addDist p q) - ent p := by
      have h1 : (1 / (240000 * (Real.log m) ^ 3) -
          1 / (2 * 10 ^ 6 * (Real.log m) ^ 3)) * deficit p ≤
          ent (addDist p q) - ent p := by
        have hmul : (1 / (m : ℝ) ^ 2 / (4 * Real.log m)) * deficit p ≤
            (1 / (2 * 10 ^ 6 * (Real.log m) ^ 3)) * deficit p :=
          mul_le_mul_of_nonneg_right hm2_small hdef_nn
        linarith only [hsplit_sum, hmain_ge, hmul]
      have h2 : 1 / (10 ^ 6 * (Real.log m) ^ 3) ≤
          1 / (240000 * (Real.log m) ^ 3) - 1 / (2 * 10 ^ 6 * (Real.log m) ^ 3) := by
        have hpos : (0 : ℝ) < (Real.log m) ^ 3 := by positivity
        rw [show (1 : ℝ) / (240000 * (Real.log m) ^ 3) - 1 / (2 * 10 ^ 6 * (Real.log m) ^ 3) =
            (1 / 240000 - 1 / 2000000) / (Real.log m) ^ 3 from by ring]
        rw [show (1 : ℝ) / (10 ^ 6 * (Real.log m) ^ 3) =
          (1 / 1000000) / (Real.log m) ^ 3 from by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hpos.le
      nlinarith only [h1, h2, hdef_nn]
    linarith only [hdef_diff, hgain_final]

@[category API, AMS 11]
private lemma dyadic_contraction_step {m k : ℕ} (hm : 2 ^ 20 ≤ m)
    (hk_lo : 2 * (Nat.log 2 m + 2) ≤ k) (hk_hi : k ≤ m / 8)
    {p_tag : ℕ} (hp_tag : p_tag ∈ Qtag m) {p : ZMod (2 ^ k) → ℝ} (hp : isProb p) :
    ∃ (S : Finset ℕ) (q : ZMod (2 ^ k) → ℝ),
      isProb q ∧
      (∀ y ∈ S, 0 < y ∧ y < m * 2 ^ (3 * k / 2) ∧ y ∣ Mcore m ∧
        (p_tag ∣ y ∧ ∀ qt ∈ Qtag m, qt ∣ y → qt = p_tag)) ∧
      (∀ z : ZMod (2 ^ k), 0 < q z → z = 0 ∨ ∃ y ∈ S, (y : ZMod (2 ^ k)) = z) ∧
      deficit (addDist p q) ≤ (1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) * deficit p := by
  set K₀ := 2 * (Nat.log 2 m + 2)
  have hK₀_pos : 0 < K₀ := by omega
  have hlogm_gt : (13 : ℝ) ≤ Real.log m := by
    have hm20 : ((2 ^ 20 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : (20 : ℝ) * Real.log 2 ≤ Real.log m := by
      calc (20 : ℝ) * Real.log 2 = Real.log ((2 ^ 20 : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
        _ ≤ Real.log m := Real.log_le_log (by positivity) hm20
    linarith [Real.log_two_gt_d9]
  have hlogm_pos : 0 < Real.log m := by linarith
  have hdef_nn : 0 ≤ deficit p := deficit_nonneg hp
  by_cases hcase1 : deficit p / 2 ≤ ∑ i ∈ Finset.range K₀, condBitDeficit p i
  · obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.range K₀) (condBitDeficit p)
        (Finset.nonempty_range_iff.mpr hK₀_pos.ne')
    have hi₀_lt : i₀ < K₀ := Finset.mem_range.mp hi₀_mem
    have hdi₀ : deficit p / (2 * (K₀ : ℝ)) ≤ condBitDeficit p i₀ := by
      have hsum_le : ∑ i ∈ Finset.range K₀, condBitDeficit p i ≤
          (K₀ : ℝ) * condBitDeficit p i₀ := by
        calc ∑ i ∈ Finset.range K₀, condBitDeficit p i
            ≤ ∑ _i ∈ Finset.range K₀, condBitDeficit p i₀ :=
              Finset.sum_le_sum fun i hi => hi₀_max i hi
          _ = (K₀ : ℝ) * condBitDeficit p i₀ := by simp
      have hK₀_real : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀_pos
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hp_tag_prime : p_tag.Prime := (Finset.mem_filter.mp hp_tag).2
    have hp_tag_bounds : m / 4 < p_tag ∧ p_tag ≤ m / 2 := by
      simp only [Qtag, Finset.mem_filter, Finset.mem_Ioc] at hp_tag
      exact hp_tag.1
    have hp_tag_odd : p_tag % 2 = 1 := by
      rcases hp_tag_prime.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    set y₀ := p_tag * 2 ^ i₀
    let q : ZMod (2 ^ k) → ℝ := fun z =>
      if z = 0 then 1 / 2 else if z = (y₀ : ZMod (2 ^ k)) then 1 / 2 else 0
    have hy₀_ne : (y₀ : ZMod (2 ^ k)) ≠ 0 := by
      intro h0
      have hdvd : 2 ^ k ∣ p_tag * 2 ^ i₀ := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hcop : Nat.Coprime (2 ^ k) p_tag :=
        Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_tag_odd))
      have hdvd2 : 2 ^ k ∣ 2 ^ i₀ := hcop.dvd_of_dvd_mul_left hdvd
      have hle : 2 ^ k ≤ 2 ^ i₀ := Nat.le_of_dvd (by positivity) hdvd2
      have := Nat.pow_le_pow_iff_right (by omega : 1 < 2) |>.mp hle
      omega
    have hq_prob : isProb q := by
      refine ⟨fun z => by dsimp [q]; split_ifs <;> norm_num, ?_⟩
      dsimp [q]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (2 ^ k)))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hy₀_ne, Finset.mem_univ _⟩)]
      have hrest0 : ∑ x ∈ (Finset.univ.erase (0 : ZMod (2 ^ k))).erase (y₀ : ZMod (2 ^ k)),
          q x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        dsimp [q]; rw [if_neg hx.2.1, if_neg hx.1]
      rw [hrest0]
      norm_num
    have hcond_i0 : condBitEnt q i₀ = Real.log 2 := by
      have hy0_pref : prefAt i₀ (y₀ : ZMod (2 ^ k)).val = 0 := by
        ext
        simp only [prefAt, ZMod.val_natCast, Fin.val_zero]
        have h2i_dvd : 2 ^ i₀ ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.mod_mod_of_dvd _ h2i_dvd]
        exact Nat.mul_mod_left p_tag (2 ^ i₀)
      have hy0_bit : bitAt i₀ (y₀ : ZMod (2 ^ k)).val = 1 := by
        ext
        simp only [bitAt, ZMod.val_natCast, Fin.val_one]
        have h2i1_dvd : 2 ^ (i₀ + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        have ha : ((y₀ % 2 ^ k) / 2 ^ i₀) % 2 = (y₀ / 2 ^ i₀) % 2 := by
          have h1 : ∀ n : ℕ, (n % 2 ^ (i₀ + 1)) / 2 ^ i₀ = (n / 2 ^ i₀) % 2 := fun n => by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          rw [← h1 (y₀ % 2 ^ k), Nat.mod_mod_of_dvd y₀ h2i1_dvd, h1 y₀]
        rw [ha]
        dsimp only [y₀]
        rw [Nat.mul_div_cancel _ (by positivity)]
        exact hp_tag_odd
      have h0_pref : prefAt i₀ (0 : ZMod (2 ^ k)).val = 0 := by
        ext; simp [prefAt]
      have h0_bit : bitAt i₀ (0 : ZMod (2 ^ k)).val = 0 := by
        ext; simp [bitAt]
      have hpd0 : prefDist q i₀ 0 = 1 := by
        simp only [prefDist, q]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (2 ^ k)))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hy₀_ne, Finset.mem_univ _⟩)]
        have hrest0 : ∑ x ∈ (Finset.univ.erase (0 : ZMod (2 ^ k))).erase (y₀ : ZMod (2 ^ k)),
            (if prefAt i₀ x.val = 0 then if x = 0 then (1 / 2 : ℝ) else
              if x = (y₀ : ZMod (2 ^ k)) then 1 / 2 else 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          rw [if_neg hx.2.1, if_neg hx.1, ite_self]
        rw [hrest0, if_pos h0_pref, if_pos hy0_pref]
        norm_num
      have hpb0 : prefBit0 q i₀ 0 = 1 / 2 := by
        simp only [prefBit0, q]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (2 ^ k)))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hy₀_ne, Finset.mem_univ _⟩)]
        have hrest0 : ∑ x ∈ (Finset.univ.erase (0 : ZMod (2 ^ k))).erase (y₀ : ZMod (2 ^ k)),
            (if prefAt i₀ x.val = 0 ∧ bitAt i₀ x.val = 0 then if x = 0 then (1 / 2 : ℝ) else
              if x = (y₀ : ZMod (2 ^ k)) then 1 / 2 else 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          rw [if_neg hx.2.1, if_neg hx.1, ite_self]
        have hy0_bit_ne : ¬(prefAt i₀ (y₀ : ZMod (2 ^ k)).val = 0 ∧
            bitAt i₀ (y₀ : ZMod (2 ^ k)).val = 0) := by
          intro h
          have h1 : (1 : Fin 2) = 0 := hy0_bit.symm.trans h.2
          exact absurd h1 (by decide)
        rw [hrest0, if_pos ⟨h0_pref, h0_bit⟩, if_neg hy0_bit_ne, if_pos rfl]
        norm_num
      have hpd_other : ∀ u : Fin (2 ^ i₀), u ≠ 0 → prefDist q i₀ u = 0 := by
        intro u hu
        simp only [prefDist, q]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (2 ^ k)))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hy₀_ne, Finset.mem_univ _⟩)]
        have hrest0 : ∑ x ∈ (Finset.univ.erase (0 : ZMod (2 ^ k))).erase (y₀ : ZMod (2 ^ k)),
            (if prefAt i₀ x.val = u then if x = 0 then (1 / 2 : ℝ) else
              if x = (y₀ : ZMod (2 ^ k)) then 1 / 2 else 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          rw [if_neg hx.2.1, if_neg hx.1, ite_self]
        rw [hrest0, if_neg (h0_pref.symm ▸ hu.symm), if_neg (hy0_pref.symm ▸ hu.symm)]
        norm_num
      simp only [condBitEnt]
      rw [Finset.sum_eq_single (0 : Fin (2 ^ i₀))]
      · rw [hpd0, hpb0, div_one, one_mul, binEnt_half]
      · intro u _ hu; simp [hpd_other u hu]
      · simp
    have hcond_nn : ∀ i, 0 ≤ condBitEnt q i := fun i => by
      simp only [condBitEnt]
      refine Finset.sum_nonneg fun u _ => ?_
      have hu_nn : 0 ≤ prefDist q i u := Finset.sum_nonneg fun x _ => by
        split_ifs <;> [exact hq_prob.1 x; exact le_rfl]
      rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
      · simp [← hu0]
      · refine mul_nonneg hu_pos.le (binEnt_nonneg ?_ ?_)
        · exact div_nonneg (Finset.sum_nonneg fun x _ => by
            split_ifs <;> [exact hq_prob.1 x; exact le_rfl]) hu_pos.le
        · rw [div_le_one hu_pos]
          have h1_nn : 0 ≤ prefBit1 q i u := Finset.sum_nonneg fun x _ => by
            split_ifs <;> [exact hq_prob.1 x; exact le_rfl]
          linarith [prefBit0_add_prefBit1 q i u]
    have hsum_gain :
        ((Real.log 2 - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i₀ -
          ((1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * deficit p ≤
        ent (addDist p q) - ent p := by
      have heq : ent (addDist p q) - ent p =
          ∑ i ∈ Finset.range k, (condBitEnt (addDist p q) i - condBitEnt p i) := by
        rw [Finset.sum_sub_distrib, sum_condBitEnt (isProb_addDist hp hq_prob), sum_condBitEnt hp]
      rw [heq]
      have hpt : ∀ i ∈ Finset.range k,
          ((condBitEnt q i - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i ≤
            condBitEnt (addDist p q) i - condBitEnt p i := fun i hi =>
        bitwise_add_entropy_gain hp hq_prob (Finset.mem_range.mp hi) (by
          have h20 : (1048576 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1048576 ≤ m)
          linarith)
      have h1 : ∑ i ∈ Finset.range k,
            ((condBitEnt q i - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i ≥
          ((Real.log 2 - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i₀ -
            ((1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * deficit p := by
        have hi₀_k : i₀ ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase (Finset.range k) _ hi₀_k]
        have hrest : ∑ i ∈ (Finset.range k).erase i₀,
              ((condBitEnt q i - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i ≥
            -((1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * deficit p := by
          have hle1 : ∑ i ∈ (Finset.range k).erase i₀,
                (-(1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i ≤
              ∑ i ∈ (Finset.range k).erase i₀,
                ((condBitEnt q i - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
              (condBitDeficit_nonneg hp i)
            exact div_le_div_of_nonneg_right (by linarith [hcond_nn i]) (by positivity)
          rw [← Finset.mul_sum] at hle1
          have hle_def : ∑ i ∈ (Finset.range k).erase i₀, condBitDeficit p i ≤ deficit p := by
            rw [← sum_condBitDeficit hp]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun i _ _ => condBitDeficit_nonneg hp i)
          have hneg : -(1 / (m : ℝ) ^ 2) / (4 * Real.log m) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
          nlinarith [show -(1 / (m : ℝ) ^ 2) / (4 * Real.log m) =
            -(1 / (m : ℝ) ^ 2 / (4 * Real.log m)) from neg_div _ _]
        rw [hcond_i0]
        linarith
      linarith [Finset.sum_le_sum hpt]
    have hK₀_le : (K₀ : ℝ) ≤ 4 * Real.log m := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 m) ≤ m := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
        calc (Nat.log 2 m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 m)) := by
              rw [Real.log_pow]
          _ ≤ Real.log m := Real.log_le_log (by positivity) h1
      have hK₀_eq : (K₀ : ℝ) = 2 * ((Nat.log 2 m : ℝ) + 2) := by
        dsimp [K₀]; push_cast; ring
      nlinarith [Real.log_two_gt_d9]
    have hgain_final : 1 / (10 ^ 6 * (Real.log m) ^ 3) * deficit p ≤ ent (addDist p q) - ent p := by
      have hm_real : (2 ^ 20 : ℝ) ≤ m := by exact_mod_cast hm
      have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm2 : 1 / (m : ℝ) ^ 2 ≤ 1 / 100 := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have hnum : (1 / 2 : ℝ) ≤ Real.log 2 - 1 / (m : ℝ) ^ 2 := by linarith
      have hcoeff : 1 / (64 * (Real.log m) ^ 2) ≤
          ((Real.log 2 - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) / (2 * (K₀ : ℝ)) := by
        have hK₀_pos_r : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀_pos
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hK_mul : 4 * Real.log m * (2 * (K₀ : ℝ)) ≤
            4 * Real.log m * (2 * (4 * Real.log m)) := by
          gcongr
        calc 1 * (4 * Real.log m * (2 * (K₀ : ℝ)))
            = 4 * Real.log m * (2 * (K₀ : ℝ)) := one_mul _
          _ ≤ 4 * Real.log m * (2 * (4 * Real.log m)) := hK_mul
          _ = 32 * (Real.log m) ^ 2 := by ring
          _ ≤ (Real.log 2 - 1 / (m : ℝ) ^ 2) * (64 * (Real.log m) ^ 2) := by nlinarith
      have hm2_small : (1 / (m : ℝ) ^ 2) / (4 * Real.log m) ≤
          1 / (128 * (Real.log m) ^ 2) := by
        have hlog_lt : Real.log m < (m : ℝ) / 1000 := by
          have hle : Real.log ((m : ℝ) / 2000) ≤ (m : ℝ) / 2000 - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_div (by positivity) (by positivity)] at hle
          have h2000 : Real.log 2000 < 8 := by
            have : (2000 : ℝ) < Real.exp 8 := by
              have := Real.exp_one_gt_d9
              calc (2000 : ℝ) < 2 ^ 11 := by norm_num
                _ < (2.7 : ℝ) ^ 8 := by norm_num
                _ < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
                _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
            rwa [← Real.log_lt_iff_lt_exp (by positivity)] at this
          linarith
        rw [div_div]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have h1 : 1 / (128 * (Real.log m) ^ 2) * deficit p ≤
          ((Real.log 2 - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i₀ -
            ((1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * deficit p := by
        have hnn : 0 ≤ (Real.log 2 - 1 / (m : ℝ) ^ 2) / (4 * Real.log m) := by positivity
        have hterm1 : 1 / (64 * (Real.log m) ^ 2) * deficit p ≤
            ((Real.log 2 - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i₀ := by
          calc 1 / (64 * (Real.log m) ^ 2) * deficit p
              ≤ ((Real.log 2 - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) / (2 * K₀) * deficit p :=
                mul_le_mul_of_nonneg_right hcoeff hdef_nn
            _ = ((Real.log 2 - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * (deficit p / (2 * K₀)) := by
                ring
            _ ≤ ((Real.log 2 - 1 / (m : ℝ) ^ 2) / (4 * Real.log m)) * condBitDeficit p i₀ :=
                mul_le_mul_of_nonneg_left hdi₀ hnn
        have hsub : 1 / (128 * (Real.log m) ^ 2) =
            1 / (64 * (Real.log m) ^ 2) - 1 / (128 * (Real.log m) ^ 2) := by ring
        nlinarith
      have h2 : 1 / (10 ^ 6 * (Real.log m) ^ 3) ≤ 1 / (128 * (Real.log m) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      nlinarith
    refine ⟨{y₀}, q, hq_prob, ?_, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      have hp_tag_pos : 0 < p_tag := hp_tag_prime.pos
      refine ⟨by positivity, ?_, ?_, ?_⟩
      · have h1 : p_tag ≤ m / 2 := hp_tag_bounds.2
        have h2 : 2 ^ i₀ < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
        have h3 : 2 ^ k ≤ 2 ^ (3 * k / 2) := Nat.pow_le_pow_right (by omega) (by omega)
        calc p_tag * 2 ^ i₀ < (m / 2 + 1) * 2 ^ k :=
              Nat.mul_lt_mul_of_le_of_lt (by omega) h2 (by positivity)
          _ ≤ m * 2 ^ (3 * k / 2) := Nat.mul_le_mul (by omega) h3
      · have h2_dvd : 2 ^ i₀ ∣ 2 ^ (m / 4) := Nat.pow_dvd_pow 2 (by omega)
        have hp_dvd : p_tag ∣ primorial m := Finset.dvd_prod_of_mem _ (by
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hp_tag_prime⟩)
        calc p_tag * 2 ^ i₀ = 2 ^ i₀ * p_tag := by ring
          _ ∣ 2 ^ (m / 4) * primorial m := Nat.mul_dvd_mul h2_dvd hp_dvd
      · refine ⟨dvd_mul_right p_tag _, fun qt hqt hdvd => ?_⟩
        have hqt_prime : qt.Prime := (Finset.mem_filter.mp hqt).2
        have hqt_gt2 : 2 < qt := by
          simp only [Qtag, Finset.mem_filter, Finset.mem_Ioc] at hqt
          omega
        have hnodvd2 : ¬ qt ∣ 2 ^ i₀ := fun h => by
          have := hqt_prime.dvd_of_dvd_pow h
          have := Nat.le_of_dvd (by omega) this
          omega
        rcases hqt_prime.dvd_mul.mp hdvd with h1 | h2
        · exact ((Nat.dvd_prime hp_tag_prime).mp h1).resolve_left hqt_prime.ne_one
        · exact absurd h2 hnodvd2
    · intro z hz
      dsimp [q] at hz
      split_ifs at hz with h0 hy0
      · exact Or.inl h0
      · exact Or.inr ⟨y₀, Finset.mem_singleton_self y₀, hy0.symm⟩
      · linarith
    · have hdef_diff : deficit (addDist p q) - deficit p = -(ent (addDist p q) - ent p) := by
        simp only [deficit]; ring
      linarith
  · push Not at hcase1
    by_cases hcase2 : deficit p / 4 ≤ ∑ i ∈ Finset.Ico (k / 2) k, condBitDeficit p i
    · have hblock : deficit p / (4 * (Nat.log 2 m + 1 : ℝ)) ≤
          ∑ i ∈ Finset.Ico (k / 2) k, condBitDeficit p i := by
        have h1 : deficit p / (4 * (Nat.log 2 m + 1 : ℝ)) ≤ deficit p / 4 := by
          apply div_le_div_of_nonneg_left hdef_nn (by positivity)
          have : (1 : ℝ) ≤ Nat.log 2 m + 1 := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 m + 1)
          linarith
        exact h1.trans hcase2
      obtain ⟨S, q, hq_prob, hS, hsupp, hdef_le⟩ := dyadic_block_gain hm hk_hi
        (by omega : Nat.log 2 m + 2 ≤ k / 2) (by omega) le_rfl (by omega : k ≤ 3 * (k / 2))
        hp_tag hp hblock
      refine ⟨S, q, hq_prob, ?_, fun z hz => Or.inr (hsupp z hz), hdef_le⟩
      intro y hy
      obtain ⟨h1, h2, h3, h4⟩ := hS y hy
      refine ⟨h1, ?_, h3, h4⟩
      have hpow : 2 ^ k * 2 ^ (k / 2) = 2 ^ (3 * k / 2) := by
        rw [← pow_add]; congr 1; omega
      rwa [mul_assoc, hpow] at h2
    · push Not at hcase2
      have hdef_pos : 0 < deficit p := by
        have h0 : 0 ≤ ∑ i ∈ Finset.range K₀, condBitDeficit p i :=
          Finset.sum_nonneg fun i _ => condBitDeficit_nonneg hp i
        linarith
      have hsum_range : deficit p =
          (∑ i ∈ Finset.range K₀, condBitDeficit p i) +
            (∑ i ∈ Finset.Ico K₀ (k / 2), condBitDeficit p i) +
              (∑ i ∈ Finset.Ico (k / 2) k, condBitDeficit p i) := by
        rw [← sum_condBitDeficit hp]
        have h1 : K₀ ≤ k / 2 := by
          by_contra hlt
          push Not at hlt
          have hsub : Finset.range k ⊆ Finset.range K₀ ∪ Finset.Ico (k / 2) k := by
            intro i hi
            rw [Finset.mem_range] at hi
            rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          have hsum_le : ∑ i ∈ Finset.range k, condBitDeficit p i ≤
              (∑ i ∈ Finset.range K₀, condBitDeficit p i) +
                (∑ i ∈ Finset.Ico (k / 2) k, condBitDeficit p i) := by
            calc ∑ i ∈ Finset.range k, condBitDeficit p i
                ≤ ∑ i ∈ Finset.range K₀ ∪ Finset.Ico (k / 2) k, condBitDeficit p i :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub
                    (fun i _ _ => condBitDeficit_nonneg hp i)
              _ ≤ (∑ i ∈ Finset.range K₀, condBitDeficit p i) +
                    (∑ i ∈ Finset.Ico (k / 2) k, condBitDeficit p i) := by
                  have hsui := Finset.sum_union_inter (s₁ := Finset.range K₀)
                    (s₂ := Finset.Ico (k / 2) k) (f := condBitDeficit p)
                  linarith [Finset.sum_nonneg (s := Finset.range K₀ ∩ Finset.Ico (k / 2) k)
                    (fun i _ => condBitDeficit_nonneg hp i)]
          rw [sum_condBitDeficit hp] at hsum_le
          linarith
        have hdisj : Disjoint (Finset.range K₀) (Finset.Ico K₀ (k / 2)) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
        have hunion1 : Finset.range K₀ ∪ Finset.Ico K₀ (k / 2) = Finset.range (k / 2) := by
          ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj2 : Disjoint (Finset.range (k / 2)) (Finset.Ico (k / 2) k) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
        have hunion2 : Finset.range (k / 2) ∪ Finset.Ico (k / 2) k = Finset.range k := by
          ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        rw [← Finset.sum_union hdisj, hunion1, ← Finset.sum_union hdisj2, hunion2]
      have hIco_ge : deficit p / 4 ≤ ∑ i ∈ Finset.Ico K₀ (k / 2), condBitDeficit p i := by
        linarith
      have hK₀_lt_half : K₀ < k / 2 := by
        by_contra hle
        push Not at hle
        have hemp : Finset.Ico K₀ (k / 2) = ∅ := Finset.Ico_eq_empty_of_le hle
        rw [hemp, Finset.sum_empty] at hIco_ge
        linarith
      obtain ⟨Ls, hLs_eq⟩ : ∃ Ls : Finset ℕ, Ls = insert K₀ ((Finset.Ico (Nat.log 2 K₀ + 1)
          (Nat.log 2 (k / 2) + 1)).image (fun j => 2 ^ j)) := ⟨_, rfl⟩
      have hLs_sub : Finset.Ico K₀ (k / 2) ⊆ Ls.biUnion (fun L => Finset.Ico L (2 * L)) := by
        rw [hLs_eq]
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_biUnion]
        by_cases hi2 : i < 2 * K₀
        · exact ⟨K₀, Finset.mem_insert_self _ _, Finset.mem_Ico.mpr ⟨hi.1, hi2⟩⟩
        · push Not at hi2
          refine ⟨2 ^ Nat.log 2 i, Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨Nat.log 2 i, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩), Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
          · have h2 : K₀ < 2 ^ Nat.log 2 i := by
              have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) i
              rw [pow_succ'] at hlt
              omega
            by_contra hle; push Not at hle
            have hpow : 2 ^ Nat.log 2 i ≤ 2 ^ Nat.log 2 K₀ :=
              Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
            have h1 : 2 ^ Nat.log 2 K₀ ≤ K₀ := Nat.pow_log_le_self 2 (by omega)
            omega
          · exact Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
          · exact Nat.pow_log_le_self 2 (by omega)
          · rw [← pow_succ']
            exact Nat.lt_pow_succ_log_self (by omega) i
      have hLs_card : Ls.card ≤ Nat.log 2 m + 1 := by
        rw [hLs_eq]
        have hins : (insert K₀ ((Finset.Ico (Nat.log 2 K₀ + 1)
            (Nat.log 2 (k / 2) + 1)).image (fun j => 2 ^ j))).card ≤ 1 +
            ((Finset.Ico (Nat.log 2 K₀ + 1)
              (Nat.log 2 (k / 2) + 1)).image (fun j => 2 ^ j)).card :=
          (Finset.card_insert_le K₀ ((Finset.Ico (Nat.log 2 K₀ + 1)
            (Nat.log 2 (k / 2) + 1)).image (fun j => 2 ^ j))).trans_eq (Nat.add_comm _ 1)
        have himg : ((Finset.Ico (Nat.log 2 K₀ + 1)
            (Nat.log 2 (k / 2) + 1)).image (fun j => 2 ^ j)).card ≤
            (Finset.Ico (Nat.log 2 K₀ + 1) (Nat.log 2 (k / 2) + 1)).card :=
          Finset.card_image_le
        have h2 : (Finset.Ico (Nat.log 2 K₀ + 1) (Nat.log 2 (k / 2) + 1)).card ≤ Nat.log 2 m := by
          rw [Nat.card_Ico, Nat.add_sub_add_right]
          exact (Nat.sub_le _ _).trans (Nat.log_mono_right (by omega))
        exact hins.trans ((Nat.add_le_add_left (himg.trans h2) 1).trans_eq (Nat.add_comm _ _))
      have hsum_bi : ∑ i ∈ Finset.Ico K₀ (k / 2), condBitDeficit p i ≤
          ∑ L ∈ Ls, ∑ i ∈ Finset.Ico L (2 * L), condBitDeficit p i := by
        have hbi : ∀ T : Finset ℕ,
            ∑ i ∈ T.biUnion (fun L => Finset.Ico L (2 * L)), condBitDeficit p i ≤
              ∑ L ∈ T, ∑ i ∈ Finset.Ico L (2 * L), condBitDeficit p i := by
          intro T
          induction T using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hun := Finset.sum_union_inter (s₁ := Finset.Ico a (2 * a))
              (s₂ := s.biUnion (fun L => Finset.Ico L (2 * L))) (f := condBitDeficit p)
            have hinter_nn : 0 ≤ ∑ i ∈ Finset.Ico a (2 * a) ∩
                s.biUnion (fun L => Finset.Ico L (2 * L)), condBitDeficit p i :=
              Finset.sum_nonneg fun i _ => condBitDeficit_nonneg hp i
            linarith only [hun, hinter_nn, ih]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hLs_sub
          (fun i _ _ => condBitDeficit_nonneg hp i)).trans (hbi Ls)
      have hLs_ne : Ls.Nonempty := by rw [hLs_eq]; exact Finset.insert_nonempty _ _
      obtain ⟨L, hL_mem, hL_max⟩ := Finset.exists_max_image Ls
        (fun L => ∑ i ∈ Finset.Ico L (2 * L), condBitDeficit p i) hLs_ne
      have hL_block : deficit p / (4 * (Nat.log 2 m + 1 : ℝ)) ≤
          ∑ i ∈ Finset.Ico L (2 * L), condBitDeficit p i := by
        have hsum_le : ∑ L' ∈ Ls, ∑ i ∈ Finset.Ico L' (2 * L'), condBitDeficit p i ≤
            (Ls.card : ℝ) * ∑ i ∈ Finset.Ico L (2 * L), condBitDeficit p i :=
          (Finset.sum_le_sum fun L' hL' => hL_max L' hL').trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
        have hLs_cast : (Ls.card : ℝ) ≤ (Nat.log 2 m + 1 : ℝ) := by exact_mod_cast hLs_card
        have hnn : 0 ≤ ∑ i ∈ Finset.Ico L (2 * L), condBitDeficit p i :=
          Finset.sum_nonneg fun i _ => condBitDeficit_nonneg hp i
        rw [div_le_iff₀ (by positivity)]
        calc deficit p ≤ 4 * ∑ i ∈ Finset.Ico K₀ (k / 2), condBitDeficit p i := by linarith
          _ ≤ 4 * ((Ls.card : ℝ) * ∑ i ∈ Finset.Ico L (2 * L), condBitDeficit p i) := by linarith
          _ ≤ 4 * ((Nat.log 2 m + 1 : ℝ) * ∑ i ∈ Finset.Ico L (2 * L), condBitDeficit p i) := by
              gcongr
          _ = (∑ i ∈ Finset.Ico L (2 * L), condBitDeficit p i) * (4 * (Nat.log 2 m + 1 : ℝ)) := by
              ring
      have hL_bounds : K₀ ≤ L ∧ 2 * L ≤ k := by
        rw [hLs_eq, Finset.mem_insert] at hL_mem
        rcases hL_mem with rfl | hL_img
        · exact ⟨le_rfl, by omega⟩
        · rw [Finset.mem_image] at hL_img
          obtain ⟨j, hj, rfl⟩ := hL_img
          rw [Finset.mem_Ico] at hj
          have h1 : K₀ ≤ 2 ^ j := by
            have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) K₀
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hj.1
            omega
          have h2 : 2 ^ j ≤ k / 2 := by
            have := Nat.pow_log_le_self 2 (by omega : k / 2 ≠ 0)
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.lt_succ_iff.mp hj.2)
            omega
          exact ⟨h1, by omega⟩
      obtain ⟨S, q, hq_prob, hS, hsupp, hdef_le⟩ := dyadic_block_gain hm hk_hi
        (by omega : Nat.log 2 m + 2 ≤ L) (by omega : L < 2 * L)
        hL_bounds.2 (by omega : 2 * L ≤ 3 * L)
        hp_tag hp hL_block
      refine ⟨S, q, hq_prob, ?_, fun z hz => Or.inr (hsupp z hz), hdef_le⟩
      intro y hy
      obtain ⟨h1, h2, h3, h4⟩ := hS y hy
      refine ⟨h1, ?_, h3, h4⟩
      have hpow : 2 ^ (2 * L) * 2 ^ L ≤ 2 ^ (3 * k / 2) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have h2' : y < m * (2 ^ (2 * L) * 2 ^ L) := by nlinarith
      exact h2'.trans_le (Nat.mul_le_mul_left m hpow)

@[category API, AMS 11]
private def coverSteps (m : ℕ) : ℕ := 2 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4

@[category API, AMS 11]
private lemma mod_pow2_covering_half {m k : ℕ} (hm : 2 ^ 20 ≤ m)
    (hk_lo : 2 * (Nat.log 2 m + 2) ≤ k) (hk_hi : k ≤ m / 8)
    (tags : List ℕ) (htags_len : tags.length = coverSteps m)
    (htags_mem : ∀ p ∈ tags, p ∈ Qtag m) (htags_nodup : tags.Nodup) :
    ∃ (p : ZMod (2 ^ k) → ℝ),
      isProb p ∧
      deficit p < 1 / 4 ∧
      (∀ z : ZMod (2 ^ k), 0 < p z →
        ∃ D : Finset ℕ, D.card ≤ coverSteps m ∧
          (∀ d ∈ D, 0 < d ∧ d < m * 2 ^ (3 * k / 2) ∧ d ∣ Mcore m ∧
            ∃ pt ∈ tags, pt ∣ d ∧ ∀ qt ∈ Qtag m, qt ∣ d → qt = pt) ∧
          ((D.sum id : ℕ) : ZMod (2 ^ k)) = z) := by
  have hrec : ∀ (l : List ℕ), (∀ p ∈ l, p ∈ Qtag m) → l.Nodup →
      ∃ (p : ZMod (2 ^ k) → ℝ),
        isProb p ∧
        deficit p ≤ (1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) ^ l.length * (k * Real.log 2) ∧
        (∀ z : ZMod (2 ^ k), 0 < p z →
          ∃ D : Finset ℕ, D.card ≤ l.length ∧
            (∀ d ∈ D, 0 < d ∧ d < m * 2 ^ (3 * k / 2) ∧ d ∣ Mcore m ∧
              ∃ pt ∈ l, pt ∣ d ∧ ∀ qt ∈ Qtag m, qt ∣ d → qt = pt) ∧
            ((D.sum id : ℕ) : ZMod (2 ^ k)) = z) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      let p₀ : ZMod (2 ^ k) → ℝ := fun z => if z = 0 then 1 else 0
      have hp₀ : isProb p₀ := by
        refine ⟨fun z => by dsimp [p₀]; split_ifs <;> norm_num, ?_⟩
        dsimp [p₀]; simp
      refine ⟨p₀, hp₀, ?_, ?_⟩
      · simp only [List.length_nil, pow_zero, one_mul, deficit, ZMod.card, Nat.cast_pow,
          Nat.cast_ofNat, Real.log_pow]
        have hent0 : ent p₀ = 0 := by
          simp only [ent, p₀]
          rw [Finset.sum_eq_single (0 : ZMod (2 ^ k))]
          · simp
          · intro z _ hz; simp [hz]
          · simp
        linarith
      · intro z hz
        dsimp [p₀] at hz
        split_ifs at hz with hz0
        · exact ⟨∅, by simp, fun d hd => by simp at hd, by simp [hz0]⟩
        · linarith
    | cons pt rest ih =>
      intro hmem hnodup
      rw [List.nodup_cons] at hnodup
      have hpt_mem : pt ∈ Qtag m := hmem pt List.mem_cons_self
      have hrest_mem : ∀ q ∈ rest, q ∈ Qtag m := fun q hq => hmem q (List.mem_cons_of_mem _ hq)
      obtain ⟨p, hp, hdef_le, hsupp⟩ := ih hrest_mem hnodup.2
      obtain ⟨S, q, hq, hS, hq_supp, hstep⟩ :=
        dyadic_contraction_step hm hk_lo hk_hi hpt_mem hp
      refine ⟨addDist p q, isProb_addDist hp hq, ?_, ?_⟩
      · have h1 : 0 ≤ 1 - 1 / (10 ^ 6 * (Real.log m) ^ 3) := by
          have hm20 : ((2 ^ 20 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
          have hlogm_gt : (13 : ℝ) ≤ Real.log m := by
            have h1 : (20 : ℝ) * Real.log 2 ≤ Real.log m := by
              calc (20 : ℝ) * Real.log 2 = Real.log ((2 ^ 20 : ℕ) : ℝ) := by
                    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
                _ ≤ Real.log m := Real.log_le_log (by positivity) hm20
            nlinarith [Real.log_two_gt_d9]
          have hpow : 1 ≤ 10 ^ 6 * (Real.log m) ^ 3 := by nlinarith [sq_nonneg (Real.log m)]
          have hle : 1 / (10 ^ 6 * (Real.log m) ^ 3) ≤ 1 :=
            div_le_one_of_le₀ hpow (by positivity)
          linarith
        rw [List.length_cons, pow_succ']
        calc deficit (addDist p q)
            ≤ (1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) * deficit p := hstep
          _ ≤ (1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) *
                ((1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) ^ rest.length * (k * Real.log 2)) :=
              mul_le_mul_of_nonneg_left hdef_le h1
          _ = (1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) *
                (1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) ^ rest.length * (k * Real.log 2) := by ring
      · intro z hz
        simp only [addDist] at hz
        have hex : ∃ x : ZMod (2 ^ k), 0 < p x * q (z - x) := by
          by_contra h
          push Not at h
          have h0 : ∑ x : ZMod (2 ^ k), p x * q (z - x) ≤ 0 :=
            Finset.sum_nonpos fun x _ => h x
          linarith
        obtain ⟨x, hx⟩ := hex
        have hpx : 0 < p x := by
          by_contra hle; push Not at hle
          have h0 : p x = 0 := le_antisymm hle (hp.1 x)
          simp [h0] at hx
        have hqx : 0 < q (z - x) := by
          by_contra hle; push Not at hle
          have h0 : q (z - x) = 0 := le_antisymm hle (hq.1 (z - x))
          simp [h0] at hx
        obtain ⟨D, hD_card, hD_prop, hD_sum⟩ := hsupp x hpx
        rcases hq_supp (z - x) hqx with hz0 | ⟨y, hyS, hy_eq⟩
        · refine ⟨D, ?_, fun d hd => ?_, ?_⟩
          · rw [List.length_cons]; omega
          · obtain ⟨hd1, hd2, hd3, pt', hpt', hval⟩ := hD_prop d hd
            exact ⟨hd1, hd2, hd3, pt', List.mem_cons_of_mem _ hpt', hval⟩
          · have hzx : z = x := sub_eq_zero.mp hz0
            rw [hzx, hD_sum]
        · have hy_not_mem : y ∉ D := by
            intro hyD
            obtain ⟨_, _, _, pt', hpt', hpt'_dvd, _⟩ := hD_prop y hyD
            obtain ⟨_, _, _, _, hqt_unique⟩ := hS y hyS
            have heq := hqt_unique pt' (hrest_mem pt' hpt') hpt'_dvd
            exact hnodup.1 (heq ▸ hpt')
          refine ⟨insert y D, ?_, fun d hd => ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hy_not_mem, List.length_cons]
            omega
          · rw [Finset.mem_insert] at hd
            rcases hd with hd_eq | hdD
            · subst hd_eq
              obtain ⟨h1, h2, h3, h4⟩ := hS d hyS
              exact ⟨h1, h2, h3, pt, List.mem_cons_self, h4⟩
            · obtain ⟨h1, h2, h3, pt', hpt', h4⟩ := hD_prop d hdD
              exact ⟨h1, h2, h3, pt', List.mem_cons_of_mem _ hpt', h4⟩
          · rw [Finset.sum_insert hy_not_mem, id_eq, Nat.cast_add]
            rw [hD_sum, hy_eq]
            ring
  obtain ⟨p, hp, hdef_le, hsupp⟩ := hrec tags htags_mem htags_nodup
  refine ⟨p, hp, ?_, fun z hz => ?_⟩
  · have hm20 : ((2 ^ 20 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    have hlogm_gt : (13 : ℝ) ≤ Real.log m := by
      have h1 : (20 : ℝ) * Real.log 2 ≤ Real.log m := by
        calc (20 : ℝ) * Real.log 2 = Real.log ((2 ^ 20 : ℕ) : ℝ) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
          _ ≤ Real.log m := Real.log_le_log (by positivity) hm20
      nlinarith [Real.log_two_gt_d9]
    have hlogm_pos : 0 < Real.log m := by linarith
    have hexp_bound :
        (1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) ^ tags.length ≤
          Real.exp (- (tags.length : ℝ) / (10 ^ 6 * (Real.log m) ^ 3)) := by
      have h1 : 1 - 1 / (10 ^ 6 * (Real.log m) ^ 3) ≤
          Real.exp (- 1 / (10 ^ 6 * (Real.log m) ^ 3)) := by
        have h := Real.add_one_le_exp (- 1 / (10 ^ 6 * (Real.log m) ^ 3))
        linarith [show -1 / (10 ^ 6 * (Real.log m) ^ 3) + 1 =
          1 - 1 / (10 ^ 6 * (Real.log m) ^ 3) from by ring]
      have hnn : 0 ≤ 1 - 1 / (10 ^ 6 * (Real.log m) ^ 3) := by
        have hpow : 1 ≤ 10 ^ 6 * (Real.log m) ^ 3 := by nlinarith [sq_nonneg (Real.log m)]
        have hle : 1 / (10 ^ 6 * (Real.log m) ^ 3) ≤ 1 :=
          div_le_one_of_le₀ hpow (by positivity)
        linarith
      calc (1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) ^ tags.length
          ≤ (Real.exp (- 1 / (10 ^ 6 * (Real.log m) ^ 3))) ^ tags.length :=
            pow_le_pow_left₀ hnn h1 _
        _ = Real.exp (- (tags.length : ℝ) / (10 ^ 6 * (Real.log m) ^ 3)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hlog_nat : Real.log m ≤ (Nat.log 2 m + 2 : ℝ) := by
      have hm_lt : (m : ℝ) < 2 ^ (Nat.log 2 m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by omega) m
      have h1 : Real.log m < (Nat.log 2 m + 1 : ℝ) * Real.log 2 := by
        calc Real.log m < Real.log ((2 : ℝ) ^ (Nat.log 2 m + 1)) :=
              Real.log_lt_log (by positivity) hm_lt
          _ = (Nat.log 2 m + 1 : ℝ) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith
    have hrate : 2 * (Nat.log 2 m + 2 : ℝ) ≤ (tags.length : ℝ) / (10 ^ 6 * (Real.log m) ^ 3) := by
      rw [htags_len]
      have hcast : (coverSteps m : ℝ) = 2 * 10 ^ 6 * (Nat.log 2 m + 2 : ℝ) ^ 4 := by
        dsimp [coverSteps]; push_cast; ring
      rw [hcast, le_div_iff₀ (by positivity)]
      calc 2 * (Nat.log 2 m + 2 : ℝ) * (10 ^ 6 * (Real.log m) ^ 3)
          ≤ 2 * (Nat.log 2 m + 2 : ℝ) * (10 ^ 6 * (Nat.log 2 m + 2 : ℝ) ^ 3) := by
            gcongr
        _ = 2 * 10 ^ 6 * (Nat.log 2 m + 2 : ℝ) ^ 4 := by ring
    have hexp_le : Real.exp (- (tags.length : ℝ) / (10 ^ 6 * (Real.log m) ^ 3)) ≤
        1 / (4 * (m : ℝ) ^ 2) := by
      have h1 : Real.exp (- (tags.length : ℝ) / (10 ^ 6 * (Real.log m) ^ 3)) ≤
          Real.exp (- (2 * (Nat.log 2 m + 2 : ℝ))) := by
        apply Real.exp_le_exp.mpr
        linarith [show (- (tags.length : ℝ)) / (10 ^ 6 * (Real.log m) ^ 3) =
          - ((tags.length : ℝ) / (10 ^ 6 * (Real.log m) ^ 3)) from by ring]
      have h2 : 2 * (m : ℝ) < Real.exp (Nat.log 2 m + 2 : ℝ) := by
        have hm_lt : (m : ℝ) < 2 ^ (Nat.log 2 m + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by omega) m
        have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow_gt : (2 : ℝ) ^ (Nat.log 2 m + 2) < (Real.exp 1) ^ (Nat.log 2 m + 2) :=
          pow_lt_pow_left₀ hexp_gt2 (by positivity) (by omega)
        rw [← Real.exp_nat_mul, mul_one] at hpow_gt
        have hpow_eq : (2 : ℝ) ^ (Nat.log 2 m + 2) = 2 * (2 : ℝ) ^ (Nat.log 2 m + 1) := by
          rw [pow_succ']
        have hcast : ((Nat.log 2 m + 2 : ℕ) : ℝ) = (Nat.log 2 m + 2 : ℝ) := by push_cast; ring
        rw [hcast] at hpow_gt
        linarith
      have h3 : 4 * (m : ℝ) ^ 2 < Real.exp (2 * (Nat.log 2 m + 2 : ℝ)) := by
        have hsq : (2 * (m : ℝ)) ^ 2 < (Real.exp (Nat.log 2 m + 2 : ℝ)) ^ 2 :=
          sq_lt_sq' (by linarith) h2
        calc 4 * (m : ℝ) ^ 2 = (2 * (m : ℝ)) ^ 2 := by ring
          _ < (Real.exp (Nat.log 2 m + 2 : ℝ)) ^ 2 := hsq
          _ = Real.exp (2 * (Nat.log 2 m + 2 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_cast
      exact h1.trans (by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) h3.le)
    have hk_le : (k : ℝ) * Real.log 2 ≤ m := by
      have hk_r : (k : ℝ) ≤ (m : ℝ) / 8 := by
        have : 8 * k ≤ m := by omega
        have h8 : (8 : ℝ) * k ≤ m := by exact_mod_cast this
        linarith
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith
    calc deficit p
        ≤ (1 - 1 / (10 ^ 6 * (Real.log m) ^ 3)) ^ tags.length * (k * Real.log 2) := hdef_le
      _ ≤ (1 / (4 * (m : ℝ) ^ 2)) * m :=
          mul_le_mul (hexp_bound.trans hexp_le) hk_le (by positivity) (by positivity)
      _ = 1 / (4 * m) := by field_simp
      _ < 1 / 4 := by
          apply one_div_lt_one_div_of_lt (by norm_num)
          have : (2 : ℝ) ^ 20 ≤ m := by exact_mod_cast hm
          linarith
  · obtain ⟨D, hD_card, hD_prop, hD_sum⟩ := hsupp z hz
    exact ⟨D, htags_len ▸ hD_card, hD_prop, hD_sum⟩

@[category API, AMS 11]
private lemma mod_pow2_covering {m k : ℕ} (hm : 2 ^ 20 ≤ m)
    (hk_lo : 2 * (Nat.log 2 m + 2) ≤ k) (hk_hi : k ≤ m / 8)
    (tags₁ tags₂ : List ℕ) (hlen₁ : tags₁.length = coverSteps m)
    (hlen₂ : tags₂.length = coverSteps m)
    (hmem₁ : ∀ p ∈ tags₁, p ∈ Qtag m) (hmem₂ : ∀ p ∈ tags₂, p ∈ Qtag m)
    (hnodup₁ : tags₁.Nodup) (hnodup₂ : tags₂.Nodup)
    (hdisj : Disjoint tags₁.toFinset tags₂.toFinset)
    (z : ZMod (2 ^ k)) :
    ∃ D : Finset ℕ, D.card ≤ 2 * coverSteps m ∧
      (∀ d ∈ D, 0 < d ∧ d < m * 2 ^ (3 * k / 2) ∧ d ∣ Mcore m ∧
        ∃ pt ∈ tags₁ ++ tags₂, pt ∣ d ∧ ∀ qt ∈ Qtag m, qt ∣ d → qt = pt) ∧
      ((D.sum id : ℕ) : ZMod (2 ^ k)) = z := by
  obtain ⟨p₁, hp₁, hdef₁, hsupp₁⟩ :=
    mod_pow2_covering_half hm hk_lo hk_hi tags₁ hlen₁ hmem₁ hnodup₁
  obtain ⟨p₂, hp₂, hdef₂, hsupp₂⟩ :=
    mod_pow2_covering_half hm hk_lo hk_hi tags₂ hlen₂ hmem₂ hnodup₂
  set S₁ := Finset.univ.filter (fun x : ZMod (2 ^ k) => 0 < p₁ x)
  set S₂ := Finset.univ.filter (fun y : ZMod (2 ^ k) => 0 < p₂ y)
  have hcard₁ := support_card_lower_of_deficit hp₁ hdef₁
  have hcard₂ := support_card_lower_of_deficit hp₂ hdef₂
  set S₂' := S₂.image (fun y => z - y)
  have hcard₂' : S₂'.card = S₂.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact sub_right_injective hab
  have hinter : (S₁ ∩ S₂').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
    have hunion : (S₁ ∪ S₂').card ≤ 2 ^ k := by
      calc (S₁ ∪ S₂').card ≤ (Finset.univ : Finset (ZMod (2 ^ k))).card :=
            Finset.card_le_univ _
        _ = 2 ^ k := ZMod.card (2 ^ k)
    rw [Finset.card_union_of_disjoint hemp, hcard₂'] at hunion
    change 2 ^ k < 2 * S₁.card at hcard₁
    change 2 ^ k < 2 * S₂.card at hcard₂
    omega
  obtain ⟨x, hx⟩ := hinter
  rw [Finset.mem_inter, Finset.mem_image] at hx
  obtain ⟨hx₁, y, hy₂, hxy⟩ := hx
  rw [Finset.mem_filter] at hx₁ hy₂
  obtain ⟨D₁, hD₁_card, hD₁_prop, hD₁_sum⟩ := hsupp₁ x hx₁.2
  obtain ⟨D₂, hD₂_card, hD₂_prop, hD₂_sum⟩ := hsupp₂ y hy₂.2
  have hD_disj : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    obtain ⟨_, _, _, pt₁, hpt₁, hpt₁_dvd, huniq₁⟩ := hD₁_prop d hd₁
    obtain ⟨_, _, _, pt₂, hpt₂, hpt₂_dvd, _⟩ := hD₂_prop d hd₂
    have heq : pt₂ = pt₁ := huniq₁ pt₂ (hmem₂ pt₂ hpt₂) hpt₂_dvd
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hpt₁)
      (List.mem_toFinset.mpr (heq ▸ hpt₂))
  refine ⟨D₁ ∪ D₂, ?_, fun d hd => ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hD_disj]; omega
  · rw [Finset.mem_union] at hd
    rcases hd with hd₁ | hd₂
    · obtain ⟨h1, h2, h3, pt, hpt, h4⟩ := hD₁_prop d hd₁
      exact ⟨h1, h2, h3, pt, List.mem_append_left _ hpt, h4⟩
    · obtain ⟨h1, h2, h3, pt, hpt, h4⟩ := hD₂_prop d hd₂
      exact ⟨h1, h2, h3, pt, List.mem_append_right _ hpt, h4⟩
  · rw [Finset.sum_union hD_disj, Nat.cast_add]
    simp only [id_eq] at hD₁_sum hD₂_sum ⊢
    rw [hD₁_sum, hD₂_sum, ← hxy]
    ring



@[category API, AMS 11]
private lemma Qtag_take_blocks {m k : ℕ} (hm : 2 ^ 80 ≤ m) (hk : k ≤ Nat.log 2 m + 2) :
    ∃ tags : List ℕ, tags.length = k * (2 * coverSteps m) ∧
      (∀ p ∈ tags, p ∈ Qtag m) ∧ tags.Nodup := by
  have hlog80 : 80 ≤ Nat.log 2 m :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hm
  have hpow_bound : ∀ t ≥ 80, 8 * 10 ^ 7 * (t + 2) ^ 6 ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      have h1 : (t + 3) ^ 6 ≤ 2 * (t + 2) ^ 6 := by
        have h10 : 10 * (t + 3) ≤ 11 * (t + 2) := by omega
        have hpow6 : (10 * (t + 3)) ^ 6 ≤ (11 * (t + 2)) ^ 6 :=
          Nat.pow_le_pow_left h10 6
        have h11 : 11 ^ 6 ≤ 2 * 10 ^ 6 := by norm_num
        have hmul : (t + 3) ^ 6 * 10 ^ 6 ≤ (2 * (t + 2) ^ 6) * 10 ^ 6 := by
          calc (t + 3) ^ 6 * 10 ^ 6 = (10 * (t + 3)) ^ 6 := by ring
            _ ≤ (11 * (t + 2)) ^ 6 := hpow6
            _ = 11 ^ 6 * (t + 2) ^ 6 := by ring
            _ ≤ 2 * 10 ^ 6 * (t + 2) ^ 6 := Nat.mul_le_mul_right _ h11
            _ = (2 * (t + 2) ^ 6) * 10 ^ 6 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      calc 8 * 10 ^ 7 * (t + 1 + 2) ^ 6 = 8 * 10 ^ 7 * (t + 3) ^ 6 := by ring
        _ ≤ 8 * 10 ^ 7 * (2 * (t + 2) ^ 6) := Nat.mul_le_mul_left _ h1
        _ = 2 * (8 * 10 ^ 7 * (t + 2) ^ 6) := by ring
        _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (t + 1) := (pow_succ' 2 t).symm
  have hq_low : m ≤ 20 * (Nat.log 2 m + 2) * (Qtag m).card :=
    Qtag_card_lower m (le_trans (by norm_num : 2 ^ 20 ≤ 2 ^ 80) hm)
  have h2pow : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hcard_ge : k * (2 * coverSteps m) ≤ (Qtag m).card := by
    have hmul : 20 * (Nat.log 2 m + 2) * (k * (2 * coverSteps m)) ≤
        8 * 10 ^ 7 * (Nat.log 2 m + 2) ^ 6 := by
      dsimp [coverSteps]
      calc 20 * (Nat.log 2 m + 2) * (k * (2 * (2 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4)))
          ≤ 20 * (Nat.log 2 m + 2) *
              ((Nat.log 2 m + 2) * (2 * (2 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4))) := by
            gcongr
        _ = 8 * 10 ^ 7 * (Nat.log 2 m + 2) ^ 6 := by ring
    have hle_m : 20 * (Nat.log 2 m + 2) * (k * (2 * coverSteps m)) ≤ m :=
      hmul.trans ((hpow_bound (Nat.log 2 m) hlog80).trans h2pow)
    nlinarith [hq_low]
  refine ⟨(Qtag m).toList.take (k * (2 * coverSteps m)), ?_, ?_, ?_⟩
  · rw [List.length_take_of_le (by simpa [Finset.length_toList] using hcard_ge)]
  · intro p hp
    exact Finset.mem_toList.mp (List.mem_of_mem_take hp)
  · exact (Finset.nodup_toList (Qtag m)).take

@[category API, AMS 11]
private lemma binary_rep {x : ℕ} (hx : 0 < x) :
    ∃ D : Finset ℕ, D.card ≤ Nat.log 2 x + 1 ∧
      (∀ d ∈ D, ∃ j ≤ Nat.log 2 x, d = 2 ^ j) ∧ D.sum id = x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hx) with h1 | hx2
    · subst h1; exact ⟨{1}, by simp, fun d hd => ⟨0, by simp, by simp_all⟩, by simp⟩
    · have hx2_pos : 0 < x / 2 := Nat.div_pos (by omega) (by omega)
      have hlog_eq : Nat.log 2 x = Nat.log 2 (x / 2) + 1 := by
        rw [Nat.log_of_one_lt_of_le (by omega) (by omega), add_comm]
      obtain ⟨D', hD'_card, hD'_pow, hD'_sum⟩ := ih (x / 2) (Nat.div_lt_self hx (by omega)) hx2_pos
      let D₁ := D'.image (· * 2)
      have hD₁_card : D₁.card ≤ D'.card := Finset.card_image_le
      have hD₁_pow : ∀ d ∈ D₁, ∃ j ≤ Nat.log 2 x, d = 2 ^ j ∧ 0 < j := by
        intro d hd
        rw [Finset.mem_image] at hd
        obtain ⟨d', hd', rfl⟩ := hd
        obtain ⟨j, hj, rfl⟩ := hD'_pow d' hd'
        exact ⟨j + 1, by rw [hlog_eq]; omega, by rw [pow_succ], by omega⟩
      have hD₁_sum : D₁.sum id = 2 * (x / 2) := by
        rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ (by omega) h)]
        change (∑ i ∈ D', i * 2) = 2 * (x / 2)
        rw [← Finset.sum_mul]
        change D'.sum id * 2 = 2 * (x / 2)
        rw [hD'_sum, mul_comm]
      by_cases hmod : x % 2 = 0
      · refine ⟨D₁, hD₁_card.trans (by rw [hlog_eq]; omega), ?_, by omega⟩
        intro d hd
        obtain ⟨j, hj, rfl, _⟩ := hD₁_pow d hd
        exact ⟨j, hj, rfl⟩
      · have h1_not : 1 ∉ D₁ := by
          intro h1
          obtain ⟨j, _, hj_eq, hj_pos⟩ := hD₁_pow 1 h1
          have : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hj_pos
          omega
        refine ⟨insert 1 D₁, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem h1_not]; rw [hlog_eq]; omega
        · intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd1
          · exact ⟨0, Nat.zero_le _, rfl⟩
          · obtain ⟨j, hj, rfl, _⟩ := hD₁_pow d hd1
            exact ⟨j, hj, rfl⟩
        · rw [Finset.sum_insert h1_not, id_eq, hD₁_sum]; omega

@[category API, AMS 11]
private def halvingSteps (T b : ℕ) : ℕ :=
  if h : T ≤ b ∧ 4 ≤ b then 1 + halvingSteps T ((b + 1) / 2) else 0
termination_by b
decreasing_by omega

@[category API, AMS 11]
private lemma halvingSteps_le_log {T b : ℕ} (hT : 10 ≤ T) (hb : T ≤ b) :
    halvingSteps T b ≤ Nat.log 2 (b - 3) + 1 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    unfold halvingSteps
    split_ifs with h
    · have hb' : (b + 1) / 2 < b := by omega
      by_cases hT' : T ≤ (b + 1) / 2
      · have hih := ih ((b + 1) / 2) hb' hT'
        have h2le : 2 * ((b + 1) / 2 - 3) ≤ b - 3 := by omega
        have hpos : 0 < (b + 1) / 2 - 3 := by omega
        have hlog_lt : Nat.log 2 ((b + 1) / 2 - 3) + 1 ≤ Nat.log 2 (b - 3) := by
          have h1 := Nat.pow_log_le_self 2 hpos.ne'
          have h2 : 2 ^ (Nat.log 2 ((b + 1) / 2 - 3) + 1) ≤ b - 3 := by
            rw [pow_succ']; omega
          exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h2
        omega
      · have h0 : halvingSteps T ((b + 1) / 2) = 0 := by
          unfold halvingSteps; simp [hT']
        omega
    · omega

@[category API, AMS 11]
private lemma halvingSteps_mono {T a b : ℕ} (hab : a ≤ b) :
    halvingSteps T a ≤ halvingSteps T b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    unfold halvingSteps
    split_ifs with ha hb
    · have hih := ih ((b + 1) / 2) (by omega) (a := (a + 1) / 2) (by omega)
      omega
    · exfalso; exact hb ⟨ha.1.trans hab, ha.2.trans hab⟩
    · omega
    · exact le_rfl

@[category API, AMS 11]
private lemma exact_digit_rep_aux {m x : ℕ} (hm : 2 ^ 80 ≤ m) (hx1 : 1 ≤ x)
    (hx2 : x < 2 ^ (m / 8)) (tags : List ℕ) (htags_mem : ∀ p ∈ tags, p ∈ Qtag m)
    (htags_nodup : tags.Nodup)
    (htags_len : halvingSteps (8 * Nat.log 2 m + 100) (Nat.log 2 x) *
      (2 * coverSteps m) ≤ tags.length) :
    ∃ D : Finset ℕ,
      D.card ≤ halvingSteps (8 * Nat.log 2 m + 100) (Nat.log 2 x) * (2 * coverSteps m) +
        (8 * Nat.log 2 m + 100) ∧
      (∀ d ∈ D, 0 < d ∧ d ≤ x ∧ d ∣ 2 ^ (Nat.log 2 x) * primorial m ∧
        (∀ q ∈ Qtag m, q ∣ d → q ∈ tags)) ∧
      D.sum id = x := by
  induction x using Nat.strong_induction_on generalizing tags with
  | h x ih =>
    set T := 8 * Nat.log 2 m + 100
    by_cases hbase : Nat.log 2 x < T
    · obtain ⟨D, hD_card, hD_pow, hD_sum⟩ := binary_rep hx1
      refine ⟨D, hD_card.trans (by omega), fun d hd => ?_, hD_sum⟩
      obtain ⟨j, hj, rfl⟩ := hD_pow d hd
      refine ⟨pow_pos (by omega) j, ?_, ?_, fun q hq hqd => ?_⟩
      · exact (Nat.pow_le_pow_right (by omega) hj).trans (Nat.pow_log_le_self 2 (by omega))
      · exact (Nat.pow_dvd_pow 2 hj).trans (dvd_mul_right _ _)
      · have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
        have hq_gt : m / 4 < q := by
          simp only [Qtag, Finset.mem_filter, Finset.mem_Ioc] at hq
          exact hq.1.1
        have hq_eq2 := hq_prime.dvd_of_dvd_pow hqd
        have : q = 2 := (Nat.dvd_prime Nat.prime_two).mp hq_eq2 |>.resolve_left hq_prime.ne_one
        omega
    · push Not at hbase
      have hstep_pos : 0 < halvingSteps T (Nat.log 2 x) := by
        unfold halvingSteps
        rw [dif_pos ⟨hbase, by omega⟩]
        omega
      have hstep_eq : halvingSteps T (Nat.log 2 x) =
          1 + halvingSteps T ((Nat.log 2 x + 1) / 2) := by
        conv_lhs => unfold halvingSteps
        rw [dif_pos ⟨hbase, by omega⟩]
      set cS := coverSteps m
      set tags₁ := tags.take cS
      set tags₂ := (tags.drop cS).take cS
      set tags_rest := tags.drop (2 * cS)
      have h2cS_le : 2 * cS ≤ tags.length := by
        have : 1 * (2 * cS) ≤ tags.length :=
          (Nat.mul_le_mul_right (2 * cS) hstep_pos).trans htags_len
        omega
      have hlen₁ : tags₁.length = cS := List.length_take_of_le (by omega)
      have hlen₂ : tags₂.length = cS := by
        rw [List.length_take_of_le]
        rw [List.length_drop]; omega
      have hnodup_take2 : (tags.take (2 * cS)).Nodup := htags_nodup.take
      have hsplit_take : tags.take (2 * cS) = tags₁ ++ tags₂ := by
        rw [show 2 * cS = cS + cS from by omega, List.take_add]
      have hnodup_app : (tags₁ ++ tags₂).Nodup := hsplit_take ▸ hnodup_take2
      have hnodup₁ : tags₁.Nodup := (List.nodup_append.mp hnodup_app).1
      have hnodup₂ : tags₂.Nodup := (List.nodup_append.mp hnodup_app).2.1
      have hdisj : Disjoint tags₁.toFinset tags₂.toFinset := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (List.nodup_append.mp hnodup_app).2.2 p (List.mem_toFinset.mp hp1) p
          (List.mem_toFinset.mp hp2) rfl
      have hmem₁ : ∀ p ∈ tags₁, p ∈ Qtag m := fun p hp => htags_mem p (List.mem_of_mem_take hp)
      have hmem₂ : ∀ p ∈ tags₂, p ∈ Qtag m := fun p hp =>
        htags_mem p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
      set k' := Nat.log 2 x / 2
      have hk'_lo : 2 * (Nat.log 2 m + 2) ≤ k' := by omega
      have hlogx_lt : Nat.log 2 x < m / 8 := by
        by_contra hge
        push Not at hge
        have h1 : 2 ^ (m / 8) ≤ 2 ^ (Nat.log 2 x) := Nat.pow_le_pow_right (by omega) hge
        have h2 : 2 ^ (Nat.log 2 x) ≤ x := Nat.pow_log_le_self 2 (by omega)
        omega
      have hk'_hi : k' ≤ m / 8 := by omega
      obtain ⟨D₁, hD₁_card, hD₁_prop, hD₁_sum⟩ :=
        mod_pow2_covering (le_trans (by norm_num : 2 ^ 20 ≤ 2 ^ 80) hm)
          hk'_lo hk'_hi tags₁ tags₂ hlen₁ hlen₂ hmem₁ hmem₂ hnodup₁ hnodup₂ hdisj
          (x : ZMod (2 ^ k'))
      have hcover_lt : 2 * cS * m < 2 ^ (2 * Nat.log 2 m + 24) := by
        have hlog80 : 80 ≤ Nat.log 2 m :=
          (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hm
        have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
        have hpow_t : ∀ t ≥ 80, (t + 2) ^ 4 ≤ 2 ^ t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => norm_num
          | succ t ht ih =>
            have h1 : (t + 3) ^ 4 ≤ 2 * (t + 2) ^ 4 := by
              have h10 : 6 * (t + 3) ≤ 7 * (t + 2) := by omega
              have hpow4 : (6 * (t + 3)) ^ 4 ≤ (7 * (t + 2)) ^ 4 :=
                Nat.pow_le_pow_left h10 4
              have h7 : 7 ^ 4 ≤ 2 * 6 ^ 4 := by norm_num
              have hmul : (t + 3) ^ 4 * 6 ^ 4 ≤ (2 * (t + 2) ^ 4) * 6 ^ 4 := by
                calc (t + 3) ^ 4 * 6 ^ 4 = (6 * (t + 3)) ^ 4 := by ring
                  _ ≤ (7 * (t + 2)) ^ 4 := hpow4
                  _ = 7 ^ 4 * (t + 2) ^ 4 := by ring
                  _ ≤ 2 * 6 ^ 4 * (t + 2) ^ 4 := Nat.mul_le_mul_right _ h7
                  _ = (2 * (t + 2) ^ 4) * 6 ^ 4 := by ring
              exact Nat.le_of_mul_le_mul_right hmul (by positivity)
            calc (t + 1 + 2) ^ 4 = (t + 3) ^ 4 := by ring
              _ ≤ 2 * (t + 2) ^ 4 := h1
              _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (t + 1) := (pow_succ' 2 t).symm
        have h4c : 2 * cS < 2 ^ (Nat.log 2 m + 23) := by
          have h22 : 4 * 10 ^ 6 < 2 ^ 22 := by norm_num
          have ht := hpow_t (Nat.log 2 m) hlog80
          calc 2 * cS = 4 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4 := by dsimp [cS, coverSteps]; ring
            _ < 2 ^ 22 * 2 ^ (Nat.log 2 m) := by
                calc 4 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4
                    ≤ 4 * 10 ^ 6 * 2 ^ (Nat.log 2 m) := Nat.mul_le_mul_left _ ht
                  _ < 2 ^ 22 * 2 ^ (Nat.log 2 m) := Nat.mul_lt_mul_of_pos_right h22 (by positivity)
            _ ≤ 2 ^ (Nat.log 2 m + 23) := by
                rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        calc 2 * cS * m ≤ 2 ^ (Nat.log 2 m + 23) * m := Nat.mul_le_mul_right m h4c.le
          _ < 2 ^ (Nat.log 2 m + 23) * 2 ^ (Nat.log 2 m + 1) :=
              Nat.mul_lt_mul_of_pos_left hm_lt (by positivity)
          _ = 2 ^ (2 * Nat.log 2 m + 24) := by rw [← pow_add]; congr 1; omega
      have hD₁_sum_lt : D₁.sum id < x := by
        have hbound : D₁.sum id ≤ D₁.card * (m * 2 ^ (3 * k' / 2)) := by
          calc D₁.sum id ≤ ∑ _d ∈ D₁, m * 2 ^ (3 * k' / 2) :=
                Finset.sum_le_sum fun d hd => (hD₁_prop d hd).2.1.le
            _ = D₁.card * (m * 2 ^ (3 * k' / 2)) := by simp
        have h1 : D₁.card * (m * 2 ^ (3 * k' / 2)) ≤ 2 * cS * m * 2 ^ (3 * k' / 2) := by
          calc D₁.card * (m * 2 ^ (3 * k' / 2))
              ≤ (2 * cS) * (m * 2 ^ (3 * k' / 2)) := Nat.mul_le_mul_right _ hD₁_card
            _ = 2 * cS * m * 2 ^ (3 * k' / 2) := by ring
        have h2 : 2 * cS * m * 2 ^ (3 * k' / 2) <
            2 ^ (2 * Nat.log 2 m + 24) * 2 ^ (3 * k' / 2) :=
          Nat.mul_lt_mul_of_pos_right hcover_lt (by positivity)
        have hk'_half : 2 * Nat.log 2 m + 24 + 3 * k' / 2 ≤ 2 * k' := by omega
        have h3 : 2 ^ (2 * Nat.log 2 m + 24) * 2 ^ (3 * k' / 2) ≤ 2 ^ (2 * k') := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hk'_half
        have h4 : 2 ^ (2 * k') ≤ x :=
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 * k' ≤ Nat.log 2 x)).trans
            (Nat.pow_log_le_self 2 (by omega))
        omega
      have hdvd_diff : 2 ^ k' ∣ x - D₁.sum id := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hD₁_sum_lt.le, hD₁_sum, sub_self]
      set x' := (x - D₁.sum id) / 2 ^ k'
      have hx'_mul : 2 ^ k' * x' = x - D₁.sum id := Nat.mul_div_cancel' hdvd_diff
      have hx'_pos : 1 ≤ x' :=
        Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hD₁_sum_lt) hdvd_diff) (by positivity)
      have hx'_lt : x' < x := by
        have h1 : 2 ≤ 2 ^ k' := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k')
        calc x' < 2 * x' := by omega
          _ ≤ 2 ^ k' * x' := Nat.mul_le_mul_right x' h1
          _ = x - D₁.sum id := hx'_mul
          _ ≤ x := Nat.sub_le _ _
      have hx'_lt2 : x' < 2 ^ (m / 8) := hx'_lt.trans hx2
      have hlog_x' : k' + Nat.log 2 x' ≤ Nat.log 2 x := by
        have h1 : 2 ^ (k' + Nat.log 2 x') ≤ x := by
          rw [pow_add]
          calc 2 ^ k' * 2 ^ (Nat.log 2 x') ≤ 2 ^ k' * x' :=
                Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
            _ = x - D₁.sum id := hx'_mul
            _ ≤ x := Nat.sub_le _ _
        have h2 : 2 ^ (k' + Nat.log 2 x') < 2 ^ (Nat.log 2 x + 1) :=
          h1.trans_lt (Nat.lt_pow_succ_log_self (by omega) x)
        have h3 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
        omega
      have hstep_x' : halvingSteps T (Nat.log 2 x') ≤ halvingSteps T ((Nat.log 2 x + 1) / 2) :=
        halvingSteps_mono (by omega)
      have hrest_mem : ∀ p ∈ tags_rest, p ∈ Qtag m := fun p hp =>
        htags_mem p (List.mem_of_mem_drop hp)
      have hrest_nodup : tags_rest.Nodup := htags_nodup.sublist (List.drop_sublist _ _)
      have hstep_mul : halvingSteps T (Nat.log 2 x') * (2 * cS) + 2 * cS ≤
          halvingSteps T (Nat.log 2 x) * (2 * cS) := by
        rw [hstep_eq, add_mul, one_mul, add_comm (2 * cS)]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right (2 * cS) hstep_x') (2 * cS)
      have hrest_len : halvingSteps T (Nat.log 2 x') * (2 * cS) ≤ tags_rest.length := by
        rw [List.length_drop]
        omega
      obtain ⟨D₂, hD₂_card, hD₂_prop, hD₂_sum⟩ :=
        ih x' hx'_lt hx'_pos hx'_lt2 tags_rest hrest_mem hrest_nodup hrest_len
      let D₂' := D₂.image (· * 2 ^ k')
      have hD_disj : Disjoint D₁ D₂' := by
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        rw [Finset.mem_image] at hy₂
        obtain ⟨d₂, hd₂, rfl⟩ := hy₂
        obtain ⟨_, _, _, pt, hpt, hpt_dvd, _⟩ := hD₁_prop (d₂ * 2 ^ k') hy₁
        have hpt_q : pt ∈ Qtag m := by
          rcases List.mem_append.mp hpt with h1 | h2
          · exact hmem₁ pt h1
          · exact hmem₂ pt h2
        have hpt_prime : pt.Prime := (Finset.mem_filter.mp hpt_q).2
        have hpt_gt : m / 4 < pt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpt_q).1).1
        have hpt_dvd_d₂ : pt ∣ d₂ := by
          rcases hpt_prime.dvd_mul.mp hpt_dvd with h | h
          · exact h
          · exfalso
            have := hpt_prime.dvd_of_dvd_pow h
            have : pt = 2 := (Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left
              hpt_prime.ne_one
            omega
        have hpt_rest := (hD₂_prop d₂ hd₂).2.2.2 pt hpt_q hpt_dvd_d₂
        have hsplit_all : tags = tags.take (2 * cS) ++ tags_rest := (List.take_append_drop _ _).symm
        have hnodup_all : (tags.take (2 * cS) ++ tags_rest).Nodup := hsplit_all ▸ htags_nodup
        rw [hsplit_take] at hnodup_all
        exact (List.nodup_append.mp hnodup_all).2.2 pt hpt pt hpt_rest rfl
      have hD₂'_card : D₂'.card ≤ D₂.card := Finset.card_image_le
      have hD₂'_sum : D₂'.sum id = 2 ^ k' * x' := by
        rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ (by positivity) h)]
        change (∑ i ∈ D₂, i * 2 ^ k') = 2 ^ k' * x'
        rw [← Finset.sum_mul]
        change D₂.sum id * 2 ^ k' = 2 ^ k' * x'
        rw [hD₂_sum, mul_comm]
      have hsum_eq : (D₁ ∪ D₂').sum id = x := by
        rw [Finset.sum_union hD_disj, hD₂'_sum, hx'_mul]
        exact Nat.add_sub_cancel' hD₁_sum_lt.le
      refine ⟨D₁ ∪ D₂', ?_, fun d hd => ?_, hsum_eq⟩
      · rw [Finset.card_union_of_disjoint hD_disj]
        calc D₁.card + D₂'.card
            ≤ 2 * cS + D₂.card := Nat.add_le_add hD₁_card hD₂'_card
          _ ≤ 2 * cS + (halvingSteps T (Nat.log 2 x') * (2 * cS) + T) :=
              Nat.add_le_add_left hD₂_card _
          _ ≤ halvingSteps T (Nat.log 2 x) * (2 * cS) + T := by omega
      · have hd_pos : 0 < d := by
          rcases Finset.mem_union.mp hd with h1 | h2
          · exact (hD₁_prop d h1).1
          · rw [Finset.mem_image] at h2
            obtain ⟨d₂, hd₂, rfl⟩ := h2
            exact Nat.mul_pos (hD₂_prop d₂ hd₂).1 (by positivity)
        have hd_le : d ≤ x := by
          rw [← hsum_eq]
          exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
        refine ⟨hd_pos, hd_le, ?_, fun q hq hqd => ?_⟩
        · rcases Finset.mem_union.mp hd with h1 | h2
          · obtain ⟨_, hd_lt, hd_dvd, _⟩ := hD₁_prop d h1
            have hd_ne : d ≠ 0 := hd_pos.ne'
            have hM_ne : Mcore m ≠ 0 := (Mcore_pos m).ne'
            have hT_ne : 2 ^ Nat.log 2 x * primorial m ≠ 0 :=
              Nat.mul_ne_zero (by positivity) (primorial_pos m).ne'
            rw [← Nat.factorization_le_iff_dvd hd_ne hT_ne]
            intro p
            rcases eq_or_ne p 2 with rfl | hp2
            · have hp2_lt : 2 ^ d.factorization 2 ≤ d :=
                Nat.ordProj_le 2 hd_ne
              have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
              have hd_lt2 : d < 2 ^ (Nat.log 2 m + 1 + 3 * k' / 2) := by
                calc d < m * 2 ^ (3 * k' / 2) := hd_lt
                  _ < 2 ^ (Nat.log 2 m + 1) * 2 ^ (3 * k' / 2) :=
                      Nat.mul_lt_mul_of_pos_right hm_lt (by positivity)
                  _ = 2 ^ (Nat.log 2 m + 1 + 3 * k' / 2) := (pow_add 2 _ _).symm
              have hfac_lt : d.factorization 2 < Nat.log 2 x := by
                have : 2 ^ d.factorization 2 < 2 ^ (Nat.log 2 m + 1 + 3 * k' / 2) :=
                  hp2_lt.trans_lt hd_lt2
                have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp this
                omega
              rw [Nat.factorization_mul (by positivity) (primorial_pos m).ne', Finsupp.coe_add,
                Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                Nat.Prime.factorization_self Nat.prime_two, mul_one]
              omega
            · have hle := (Nat.factorization_le_iff_dvd hd_ne hM_ne).mpr hd_dvd p
              have hfac_pow : (2 ^ (m / 4) : ℕ).factorization p = 0 := by
                rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                  Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hp2),
                  mul_zero]
              have hfac_pow2 : (2 ^ Nat.log 2 x : ℕ).factorization p = 0 := by
                rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                  Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hp2),
                  mul_zero]
              rw [Mcore, Nat.factorization_mul (by positivity) (primorial_pos m).ne',
                Finsupp.coe_add, Pi.add_apply, hfac_pow, zero_add] at hle
              rw [Nat.factorization_mul (by positivity) (primorial_pos m).ne',
                Finsupp.coe_add, Pi.add_apply, hfac_pow2, zero_add]
              exact hle
          · rw [Finset.mem_image] at h2
            obtain ⟨d₂, hd₂, rfl⟩ := h2
            have hd₂_dvd := (hD₂_prop d₂ hd₂).2.2.1
            calc d₂ * 2 ^ k' ∣ (2 ^ Nat.log 2 x' * primorial m) * 2 ^ k' :=
                  Nat.mul_dvd_mul_right hd₂_dvd _
              _ = 2 ^ (k' + Nat.log 2 x') * primorial m := by rw [pow_add]; ring
              _ ∣ 2 ^ Nat.log 2 x * primorial m :=
                  Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hlog_x') _
        · have hsplit_all : tags = tags.take (2 * cS) ++ tags_rest :=
            (List.take_append_drop _ _).symm
          rw [hsplit_all, hsplit_take, List.mem_append]
          rcases Finset.mem_union.mp hd with h1 | h2
          · obtain ⟨_, _, _, pt, hpt, _, huniq⟩ := hD₁_prop d h1
            exact Or.inl (huniq q hq hqd ▸ hpt)
          · rw [Finset.mem_image] at h2
            obtain ⟨d₂, hd₂, rfl⟩ := h2
            have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
            have hq_gt : m / 4 < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
            have hq_dvd_d₂ : q ∣ d₂ := by
              rcases hq_prime.dvd_mul.mp hqd with h | h
              · exact h
              · exfalso
                have := hq_prime.dvd_of_dvd_pow h
                have : q = 2 := (Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left
                  hq_prime.ne_one
                omega
            exact Or.inr ((hD₂_prop d₂ hd₂).2.2.2 q hq hq_dvd_d₂)

@[category API, AMS 11]
private lemma exact_digit_rep {m x : ℕ} (hm : 2 ^ 80 ≤ m) (hx1 : 1 ≤ x)
    (hx2 : x < 2 ^ (m / 8)) :
    ∃ D : Finset ℕ, D.card ≤ 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 ∧
      (∀ d ∈ D, 0 < d ∧ d ≤ x ∧ d ∣ 2 ^ (Nat.log 2 x) * primorial m) ∧
      D.sum id = x := by
  have hlog_x : Nat.log 2 x < m / 8 := by
    by_contra hge
    push Not at hge
    have h1 : 2 ^ (m / 8) ≤ 2 ^ (Nat.log 2 x) := Nat.pow_le_pow_right (by omega) hge
    have h2 : 2 ^ (Nat.log 2 x) ≤ x := Nat.pow_log_le_self 2 (by omega)
    omega
  have hsteps : halvingSteps (8 * Nat.log 2 m + 100) (Nat.log 2 x) ≤ Nat.log 2 m + 1 := by
    by_cases hT : 8 * Nat.log 2 m + 100 ≤ Nat.log 2 x
    · have h1 := halvingSteps_le_log (by omega : 10 ≤ 8 * Nat.log 2 m + 100) hT
      have hlog_sub : Nat.log 2 (Nat.log 2 x - 3) ≤ Nat.log 2 m :=
        Nat.log_mono_right (by omega)
      omega
    · unfold halvingSteps
      rw [dif_neg (by omega)]
      exact Nat.zero_le _
  obtain ⟨tags, htags_len, htags_mem, htags_nodup⟩ :=
    Qtag_take_blocks hm (by omega : Nat.log 2 m + 1 ≤ Nat.log 2 m + 2)
  obtain ⟨D, hD_card, hD_prop, hD_sum⟩ :=
    exact_digit_rep_aux hm hx1 hx2 tags htags_mem htags_nodup (by
      rw [htags_len]; exact Nat.mul_le_mul_right _ hsteps)
  refine ⟨D, hD_card.trans ?_, fun d hd => ?_, hD_sum⟩
  · have h1 : halvingSteps (8 * Nat.log 2 m + 100) (Nat.log 2 x) * (2 * coverSteps m) ≤
        (Nat.log 2 m + 1) * (4 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4) := by
      dsimp [coverSteps]
      calc halvingSteps (8 * Nat.log 2 m + 100) (Nat.log 2 x) *
            (2 * (2 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4))
          = halvingSteps (8 * Nat.log 2 m + 100) (Nat.log 2 x) *
              (4 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4) := by ring
        _ ≤ (Nat.log 2 m + 1) * (4 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4) :=
            Nat.mul_le_mul_right _ hsteps
    have ha : Nat.log 2 m + 1 ≤ Nat.log 2 m + 100 := by omega
    have hb : Nat.log 2 m + 2 ≤ Nat.log 2 m + 100 := by omega
    have hpow : (Nat.log 2 m + 2) ^ 4 ≤ (Nat.log 2 m + 100) ^ 4 := Nat.pow_le_pow_left hb 4
    have hmul : (Nat.log 2 m + 1) * (4 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4) ≤
        4 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 := by
      calc (Nat.log 2 m + 1) * (4 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4)
          ≤ (Nat.log 2 m + 100) * (4 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 4) :=
            Nat.mul_le_mul ha (Nat.mul_le_mul_left _ hpow)
        _ = 4 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 := by ring
    have hlin : 8 * Nat.log 2 m + 100 ≤ 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 := by
      have : 1 ≤ (Nat.log 2 m + 100) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      nlinarith
    calc halvingSteps (8 * Nat.log 2 m + 100) (Nat.log 2 x) * (2 * coverSteps m) +
          (8 * Nat.log 2 m + 100)
        ≤ (Nat.log 2 m + 1) * (4 * 10 ^ 6 * (Nat.log 2 m + 2) ^ 4) +
            (8 * Nat.log 2 m + 100) := Nat.add_le_add_right h1 _
      _ ≤ 4 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 + 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 :=
          Nat.add_le_add hmul hlin
      _ = 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 := by ring
  · exact ⟨(hD_prop d hd).1, (hD_prop d hd).2.1, (hD_prop d hd).2.2.1⟩

@[category API, AMS 11]
private def chunkProd (B acc : ℕ) : List ℕ → List ℕ
  | [] => if acc = 1 then [] else [acc]
  | p :: rest =>
    if acc * p < B ^ 2 then chunkProd B (acc * p) rest
    else acc :: chunkProd B p rest

@[category API, AMS 11]
private lemma chunkProd_spec (B : ℕ) (hB : 2 ≤ B) (acc : ℕ) (hacc1 : 1 ≤ acc)
    (hacc2 : acc < B ^ 2) (fs : List ℕ) (hfs : ∀ p ∈ fs, 1 < p ∧ p ≤ B) :
    (chunkProd B acc fs).prod = acc * fs.prod ∧
    (∀ d ∈ chunkProd B acc fs, 1 < d ∧ d < B ^ 2) ∧
    (acc = 1 → B ^ ((chunkProd B acc fs).length - 1) ≤ fs.prod) ∧
    (1 < acc → B ^ ((chunkProd B acc fs).length - 1) ≤ acc * fs.prod) := by
  induction fs generalizing acc with
  | nil =>
    simp only [chunkProd, List.prod_nil, mul_one]
    split_ifs with h1
    · refine ⟨by simp [h1], fun d hd => by simp at hd, fun _ => by simp, fun h => by omega⟩
    · refine ⟨by simp, fun d hd => ?_, fun h => absurd h h1, fun _ => by simp; omega⟩
      simp only [List.mem_singleton] at hd
      subst hd
      exact ⟨by omega, hacc2⟩
  | cons p rest ih =>
    have hp := hfs p List.mem_cons_self
    have hrest : ∀ q ∈ rest, 1 < q ∧ q ≤ B := fun q hq => hfs q (List.mem_cons_of_mem _ hq)
    simp only [chunkProd]
    split_ifs with hlt
    · have hap1 : 1 < acc * p := by nlinarith
      obtain ⟨hprod, hmem, _, hlen⟩ := ih (acc * p) (by omega) hlt hrest
      refine ⟨?_, hmem, fun h => ?_, fun _ => ?_⟩
      · rw [hprod, List.prod_cons]; ring
      · subst h; simpa [List.prod_cons] using hlen hap1
      · rw [List.prod_cons]; calc B ^ ((chunkProd B (acc * p) rest).length - 1)
            ≤ acc * p * rest.prod := hlen hap1
          _ = acc * (p * rest.prod) := by ring
    · push Not at hlt
      have hB_le_acc : B ≤ acc := by
        by_contra hlt2; push Not at hlt2
        have : acc * p < B * B := Nat.mul_lt_mul_of_lt_of_le' hlt2 hp.2 (by omega)
        rw [← sq] at this
        omega
      have hp2 : p < B ^ 2 := by nlinarith
      obtain ⟨hprod, hmem, _, hlen⟩ := ih p (by omega) hp2 hrest
      have hcons_prod : (acc :: chunkProd B p rest).prod = acc * (p :: rest).prod := by
        rw [List.prod_cons, hprod, List.prod_cons]
      have hcons_mem : ∀ d ∈ acc :: chunkProd B p rest, 1 < d ∧ d < B ^ 2 := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨by omega, hacc2⟩
        · exact hmem d hd'
      have hlen_bound : B ^ ((acc :: chunkProd B p rest).length - 1) ≤
          acc * (p :: rest).prod := by
        rw [List.length_cons, Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos (chunkProd B p rest).length with h0 | hpos
        · rw [h0, pow_zero]
          exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (List.prod_pos fun q hq =>
            by linarith [hrest q hq]))
        · rw [show (chunkProd B p rest).length = (chunkProd B p rest).length - 1 + 1 from by omega,
            pow_succ', List.prod_cons]
          exact Nat.mul_le_mul hB_le_acc (hlen hp.1)
      exact ⟨hcons_prod, hcons_mem, fun h => absurd h (by omega), fun _ => hlen_bound⟩

@[category API, AMS 11]
private lemma mixed_radix_rep (Ds : List ℕ) (M K K_top : ℕ) (_hM : 0 < M)
    (hDs : ∀ D ∈ Ds, 1 < D)
    (hrep : ∀ D ∈ Ds, ∀ r, 1 ≤ r → r < D →
      ∃ E : Finset ℕ, E.card ≤ K ∧ (∀ d ∈ E, 0 < d ∧ d ≤ r ∧ d ∣ M) ∧ E.sum id = r)
    (htop : ∀ q, 1 ≤ q → q < M →
      ∃ E : Finset ℕ, E.card ≤ K_top ∧ (∀ d ∈ E, 0 < d ∧ d ∣ M) ∧ E.sum id = q)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x < Ds.prod * M) :
    ∃ E : Finset ℕ, E.card ≤ Ds.length * K + K_top ∧
      (∀ d ∈ E, 0 < d ∧ d ∣ Ds.prod * M) ∧ E.sum id = x := by
  induction Ds generalizing x with
  | nil =>
    simp only [List.prod_nil, one_mul, List.length_nil, zero_mul, zero_add] at hx2 ⊢
    exact htop x hx1 hx2
  | cons D rest ih =>
    have hD : 1 < D := hDs D List.mem_cons_self
    have hrest : ∀ D' ∈ rest, 1 < D' := fun D' hD' => hDs D' (List.mem_cons_of_mem _ hD')
    have hrep_rest : ∀ D' ∈ rest, ∀ r, 1 ≤ r → r < D' →
        ∃ E : Finset ℕ, E.card ≤ K ∧ (∀ d ∈ E, 0 < d ∧ d ≤ r ∧ d ∣ M) ∧ E.sum id = r :=
      fun D' hD' => hrep D' (List.mem_cons_of_mem _ hD')
    set r := x % D
    set q := x / D
    have hx_eq : r + D * q = x := Nat.mod_add_div x D
    have hr_lt : r < D := Nat.mod_lt x (by omega)
    have hq_lt : q < rest.prod * M := by
      rw [List.prod_cons] at hx2
      exact Nat.div_lt_of_lt_mul (by linarith)
    obtain ⟨Er, hEr_card, hEr_prop, hEr_sum⟩ :
        ∃ Er : Finset ℕ, Er.card ≤ K ∧ (∀ d ∈ Er, 0 < d ∧ d < D ∧ d ∣ M) ∧ Er.sum id = r := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · exact ⟨∅, Nat.zero_le _, fun d hd => by simp at hd, by simp [hr0]⟩
      · obtain ⟨Er, h1, h2, h3⟩ := hrep D List.mem_cons_self r hr_pos hr_lt
        exact ⟨Er, h1, fun d hd => ⟨(h2 d hd).1, (h2 d hd).2.1.trans_lt hr_lt, (h2 d hd).2.2⟩, h3⟩
    obtain ⟨Eq, hEq_card, hEq_prop, hEq_sum⟩ :
        ∃ Eq : Finset ℕ, Eq.card ≤ rest.length * K + K_top ∧
          (∀ d ∈ Eq, 0 < d ∧ d ∣ rest.prod * M) ∧ Eq.sum id = q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
      · exact ⟨∅, Nat.zero_le _, fun d hd => by simp at hd, by simp [hq0]⟩
      · exact ih hrest hrep_rest hq_pos hq_lt
    let Eq' := Eq.image (· * D)
    have hdisj : Disjoint Er Eq' := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      obtain ⟨d', hd', rfl⟩ := hd2
      have h1 := (hEr_prop (d' * D) hd1).2.1
      have h2 := (hEq_prop d' hd').1
      have : D ≤ d' * D := Nat.le_mul_of_pos_left D h2
      omega
    have hEq'_card : Eq'.card ≤ Eq.card := Finset.card_image_le
    have hEq'_sum : Eq'.sum id = D * q := by
      rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ (by omega) h)]
      change (∑ i ∈ Eq, i * D) = D * q
      rw [← Finset.sum_mul]
      change Eq.sum id * D = D * q
      rw [hEq_sum, mul_comm]
    refine ⟨Er ∪ Eq', ?_, fun d hd => ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, List.length_cons]
      linarith
    · rw [List.prod_cons]
      rcases Finset.mem_union.mp hd with h1 | h2
      · exact ⟨(hEr_prop d h1).1, (hEr_prop d h1).2.2.trans (dvd_mul_left _ _)⟩
      · rw [Finset.mem_image] at h2
        obtain ⟨d', hd', rfl⟩ := h2
        exact ⟨Nat.mul_pos (hEq_prop d' hd').1 (by omega), by
          rw [mul_comm, mul_assoc]; exact Nat.mul_dvd_mul_left D (hEq_prop d' hd').2⟩
    · rw [Finset.sum_union hdisj, hEr_sum, hEq'_sum, hx_eq]

@[category API, AMS 11]
private lemma Mcore_small_rep :
    ∃ B₀ : ℕ, ∀ {m x : ℕ}, 2 ^ 79 ≤ m → m < 2 ^ 81 → 1 ≤ x → x < Mcore m →
      ∃ E : Finset ℕ, E.card ≤ B₀ ∧ (∀ d ∈ E, 0 < d ∧ d ∣ Mcore m) ∧ E.sum id = x := by
  refine ⟨Nat.iterate (fun k => k ^ 2) 83 2, fun {m x} hm_lo hm_hi hx1 hx2 => ?_⟩
  have hm_eq : Mcore m = 2 ^ (m / 4 + 1) * ((Finset.Icc 3 m).filter Nat.Prime).prod id := by
    have hsplit : (Finset.Icc 1 m).filter Nat.Prime =
        insert 2 ((Finset.Icc 3 m).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact Or.inl rfl
        · have := hp.two_le; exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hnot : 2 ∉ (Finset.Icc 3 m).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    simp only [Mcore, primorial, hsplit, Finset.prod_insert hnot, id_eq]
    rw [pow_succ]; ring
  have hgen2 : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ p ≤ m) →
      ∀ y, 1 ≤ y → y ≤ 2 ^ (m / 4 + 1) * S.prod id →
        ∃ E : Finset ℕ, (∀ d ∈ E, 0 < d ∧ d ≤ y ∧ d ∣ 2 ^ (m / 4 + 1) * S.prod id) ∧
          E.sum id = y := by
    intro S hS
    induction S using Finset.induction with
    | empty =>
      intro y hy1 hy2
      simp only [Finset.prod_empty, mul_one] at hy2 ⊢
      obtain ⟨D, _, hD_pow, hD_sum⟩ := binary_rep hy1
      refine ⟨D, fun d hd => ?_, hD_sum⟩
      obtain ⟨j, hj, rfl⟩ := hD_pow d hd
      have hle_y : 2 ^ j ≤ y := (Nat.pow_le_pow_right (by omega) hj).trans
        (Nat.pow_log_le_self 2 (by omega))
      have hj_le : j ≤ m / 4 + 1 :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (hle_y.trans hy2)
      exact ⟨pow_pos (by omega) j, hle_y, Nat.pow_dvd_pow 2 hj_le⟩
    | @insert p s hps ih =>
      intro y hy1 hy2
      have hp := hS p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime ∧ 3 ≤ q ∧ q ≤ m := fun q hq =>
        hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps] at hy2 ⊢
      set M' := 2 ^ (m / 4 + 1) * s.prod id
      have hp_lt_pow : p < 2 ^ (m / 4 + 1) := by
        have h1 : m < 2 ^ 81 := hm_hi
        have h2 : 2 ^ 81 ≤ 2 ^ (m / 4 + 1) := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
        omega
      set r := y % p
      set q := y / p
      have hy_eq : r + p * q = y := Nat.mod_add_div y p
      have hr_lt : r < p := Nat.mod_lt y hp.1.pos
      have hq_le : q ≤ M' := by
        have hy2' : y ≤ p * M' := by
          dsimp [M']
          rw [← mul_left_comm]
          simpa [id_eq] using hy2
        exact Nat.div_le_of_le_mul hy2'
      have hM'_ge : 2 ^ (m / 4 + 1) ≤ M' :=
        Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q hq => (hs q hq).1.pos)
      obtain ⟨Er, hEr_prop, hEr_sum⟩ :
          ∃ Er : Finset ℕ, (∀ d ∈ Er, 0 < d ∧ d < p ∧ d ∣ M') ∧ Er.sum id = r := by
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · exact ⟨∅, fun d hd => by simp at hd, by simp [hr0]⟩
        · obtain ⟨Er, h1, h2⟩ := ih hs r hr_pos (by omega)
          exact ⟨Er, fun d hd => ⟨(h1 d hd).1, (h1 d hd).2.1.trans_lt hr_lt, (h1 d hd).2.2⟩, h2⟩
      obtain ⟨Eq, hEq_prop, hEq_sum⟩ :
          ∃ Eq : Finset ℕ, (∀ d ∈ Eq, 0 < d ∧ d ∣ M') ∧ Eq.sum id = q := by
        rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
        · exact ⟨∅, fun d hd => by simp at hd, by simp [hq0]⟩
        · obtain ⟨Eq, h1, h2⟩ := ih hs q hq_pos hq_le
          exact ⟨Eq, fun d hd => ⟨(h1 d hd).1, (h1 d hd).2.2⟩, h2⟩
      let Eq' := Eq.image (· * p)
      have hdisj : Disjoint Er Eq' := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rw [Finset.mem_image] at hd2
        obtain ⟨d', hd', rfl⟩ := hd2
        have h1 := (hEr_prop (d' * p) hd1).2.1
        have h2 := (hEq_prop d' hd').1
        have : p ≤ d' * p := Nat.le_mul_of_pos_left p h2
        omega
      have hEq'_sum : Eq'.sum id = p * q := by
        rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ hp.1.pos.ne' h)]
        change (∑ i ∈ Eq, i * p) = p * q
        rw [← Finset.sum_mul]
        change Eq.sum id * p = p * q
        rw [hEq_sum, mul_comm]
      have hsum_eq : (Er ∪ Eq').sum id = y := by
        rw [Finset.sum_union hdisj, hEr_sum, hEq'_sum, hy_eq]
      refine ⟨Er ∪ Eq', fun d hd => ?_, hsum_eq⟩
      have hd_pos : 0 < d := by
        rcases Finset.mem_union.mp hd with h1 | h2
        · exact (hEr_prop d h1).1
        · rw [Finset.mem_image] at h2
          obtain ⟨d', hd', rfl⟩ := h2
          exact Nat.mul_pos (hEq_prop d' hd').1 hp.1.pos
      have hd_le : d ≤ y := by
        rw [← hsum_eq]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
      refine ⟨hd_pos, hd_le, ?_⟩
      rcases Finset.mem_union.mp hd with h1 | h2
      · calc d ∣ M' := (hEr_prop d h1).2.2
          _ ∣ M' * p := dvd_mul_right _ _
          _ = 2 ^ (m / 4 + 1) * (id p * s.prod id) := by dsimp [M']; ring
      · rw [Finset.mem_image] at h2
        obtain ⟨d', hd', rfl⟩ := h2
        calc d' * p ∣ M' * p := Nat.mul_dvd_mul_right (hEq_prop d' hd').2 p
          _ = 2 ^ (m / 4 + 1) * (id p * s.prod id) := by dsimp [M']; ring
  obtain ⟨E, hE_prop, hE_sum⟩ := hgen2 ((Finset.Icc 3 m).filter Nat.Prime) (fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, hp.1.1, hp.1.2⟩) x hx1 (hm_eq ▸ hx2.le)
  have h_iter_bound : ∀ t k : ℕ, k ≤ 2 ^ t → 2 ^ k ≤ Nat.iterate (fun a => a ^ 2) t 2 := by
    intro t
    induction t with
    | zero =>
      intro k hk
      rw [pow_zero] at hk
      interval_cases k <;> norm_num
    | succ t ih =>
      intro k hk
      rw [Function.iterate_succ_apply']
      set k₁ := min k (2 ^ t)
      set k₂ := k - k₁
      have hk_eq : k = k₁ + k₂ := by omega
      have hk₁ : k₁ ≤ 2 ^ t := min_le_right _ _
      have hk₂ : k₂ ≤ 2 ^ t := by rw [pow_succ'] at hk; omega
      calc 2 ^ k = 2 ^ (k₁ + k₂) := by rw [hk_eq]
        _ = 2 ^ k₁ * 2 ^ k₂ := pow_add 2 k₁ k₂
        _ ≤ Nat.iterate (fun a => a ^ 2) t 2 * Nat.iterate (fun a => a ^ 2) t 2 :=
            Nat.mul_le_mul (ih k₁ hk₁) (ih k₂ hk₂)
        _ = (Nat.iterate (fun a => a ^ 2) t 2) ^ 2 := (sq _).symm
  have hE_card : E.card ≤ Nat.iterate (fun a => a ^ 2) 83 2 := by
    have h1 : E.card ≤ E.sum id := by
      calc E.card = ∑ _d ∈ E, 1 := by simp
        _ ≤ ∑ d ∈ E, d := Finset.sum_le_sum fun d hd => (hE_prop d hd).1
        _ = E.sum id := rfl
    have h2 : E.sum id ≤ Mcore m := hE_sum.symm ▸ hx2.le
    have h3 : Mcore m ≤ 2 ^ (3 * m) := Mcore_le m
    have h3m : 3 * m ≤ 2 ^ 83 := by
      have h81 : 3 * 2 ^ 81 ≤ 2 ^ 83 := by norm_num
      omega
    have h4 : 2 ^ (3 * m) ≤ Nat.iterate (fun a => a ^ 2) 83 2 := h_iter_bound 83 (3 * m) h3m
    exact h1.trans (h2.trans (h3.trans h4))
  exact ⟨E, hE_card, fun d hd => ⟨(hE_prop d hd).1, hm_eq ▸ (hE_prop d hd).2.2⟩, hE_sum⟩

@[category API, AMS 11]
private lemma tail_recursion :
    ∃ B₀ : ℕ, ∀ (m : ℕ), 2 ^ 79 ≤ m → ∀ {x : ℕ}, 1 ≤ x → x < Mcore m →
      ∃ E : Finset ℕ, E.card ≤ (Nat.log 2 m + 1) * 350 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 +
        B₀ ∧ (∀ d ∈ E, 0 < d ∧ d ∣ Mcore m) ∧ E.sum id = x := by
  obtain ⟨B₀, hB₀⟩ := Mcore_small_rep
  refine ⟨B₀, fun m hm {x} hx1 hx2 => ?_⟩
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases hm81 : m < 2 ^ 81
    · obtain ⟨E, h1, h2, h3⟩ := hB₀ hm hm81 hx1 hx2
      exact ⟨E, h1.trans (Nat.le_add_left _ _), h2, h3⟩
    · push Not at hm81
      have hm_half_lo : 2 ^ 79 ≤ m / 2 := by omega
      have hm_half_80 : 2 ^ 80 ≤ m / 2 := by omega
      have hih_half : ∀ q, 1 ≤ q → q < Mcore (m / 2) →
          ∃ E : Finset ℕ,
            E.card ≤ (Nat.log 2 (m / 2) + 1) * 350 * 10 ^ 6 * (Nat.log 2 (m / 2) + 100) ^ 5 +
              B₀ ∧ (∀ d ∈ E, 0 < d ∧ d ∣ Mcore (m / 2)) ∧ E.sum id = q :=
        fun q hq1 hq2 => ih (m / 2) (Nat.div_lt_self (by omega) (by omega)) hm_half_lo hq1 hq2
      -- Step A: B_m * Mcore (m / 2) = 2 ^ (m / 4) * primorial (m / 2)
      set e := m / 4 - (m / 2) / 4
      have he_le : e ≤ m / 8 + 1 := by omega
      set e₁ := min e (m / 16)
      set e₂ := min (e - e₁) (m / 16)
      set e₃ := e - e₁ - e₂
      have he_sum : e₁ + e₂ + e₃ = e := by omega
      have he₃_le : e₃ ≤ m / 16 := by omega
      have hB_rep : ∀ q, 1 ≤ q → q < 2 ^ e * Mcore (m / 2) →
          ∃ E : Finset ℕ, E.card ≤ 3 * 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 +
            ((Nat.log 2 (m / 2) + 1) * 350 * 10 ^ 6 * (Nat.log 2 (m / 2) + 100) ^ 5 +
              B₀) ∧
            (∀ d ∈ E, 0 < d ∧ d ∣ 2 ^ (m / 4) * primorial (m / 2)) ∧ E.sum id = q := by
        intro q hq1 hq2
        have hM_eq : 2 ^ e * Mcore (m / 2) = 2 ^ (m / 4) * primorial (m / 2) := by
          dsimp [Mcore]
          rw [← mul_assoc, ← pow_add, show e + (m / 2) / 4 = m / 4 from by omega]
        set q₁ := q % 2 ^ e₁
        set q₂₃ := q / 2 ^ e₁
        have hq_eq1 : q₁ + 2 ^ e₁ * q₂₃ = q := Nat.mod_add_div q (2 ^ e₁)
        set q₂ := q₂₃ % 2 ^ e₂
        set q₃₄ := q₂₃ / 2 ^ e₂
        have hq_eq2 : q₂ + 2 ^ e₂ * q₃₄ = q₂₃ := Nat.mod_add_div q₂₃ (2 ^ e₂)
        set q₃ := q₃₄ % 2 ^ e₃
        set q₄ := q₃₄ / 2 ^ e₃
        have hq_eq3 : q₃ + 2 ^ e₃ * q₄ = q₃₄ := Nat.mod_add_div q₃₄ (2 ^ e₃)
        have hq4_lt : q₄ < Mcore (m / 2) := by
          have hpow_e : 2 ^ e₁ * (2 ^ e₂ * 2 ^ e₃) = 2 ^ e := by
            rw [← pow_add, ← pow_add, ← add_assoc, he_sum]
          have hdiv0 : q₂₃ < 2 ^ e₂ * (2 ^ e₃ * Mcore (m / 2)) := by
            apply Nat.div_lt_of_lt_mul
            calc q < 2 ^ e * Mcore (m / 2) := hq2
              _ = 2 ^ e₁ * (2 ^ e₂ * (2 ^ e₃ * Mcore (m / 2))) := by rw [← hpow_e]; ring
          have hdiv1 : q₃₄ < 2 ^ e₃ * Mcore (m / 2) := Nat.div_lt_of_lt_mul hdiv0
          exact Nat.div_lt_of_lt_mul hdiv1
        have hrep_chunk : ∀ (ej r : ℕ), ej ≤ m / 16 → r < 2 ^ ej →
            ∃ Er : Finset ℕ, Er.card ≤ 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 ∧
              (∀ d ∈ Er, 0 < d ∧ d < 2 ^ ej ∧ d ∣ 2 ^ ej * primorial (m / 2)) ∧
              Er.sum id = r := by
          intro ej r hej hr
          rcases Nat.eq_zero_or_pos r with rfl | hr_pos
          · exact ⟨∅, Nat.zero_le _, fun d hd => by simp at hd, by simp⟩
          · have hr_lt_half : r < 2 ^ ((m / 2) / 8) :=
              hr.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
            obtain ⟨Er, h1, h2, h3⟩ := exact_digit_rep hm_half_80 hr_pos hr_lt_half
            have hlog_mono : Nat.log 2 (m / 2) ≤ Nat.log 2 m := Nat.log_mono_right (by omega)
            have h1' : Er.card ≤ 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 :=
              h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5))
            have hlog_r : Nat.log 2 r ≤ ej := by
              have hle : 2 ^ (Nat.log 2 r) < 2 ^ ej :=
                (Nat.pow_log_le_self 2 hr_pos.ne').trans_lt hr
              exact ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hle).le
            refine ⟨Er, h1', fun d hd => ?_, h3⟩
            exact ⟨(h2 d hd).1, (h2 d hd).2.1.trans_lt hr,
              (h2 d hd).2.2.trans (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hlog_r) _)⟩
        obtain ⟨E₁, hE₁_c, hE₁_p, hE₁_s⟩ :=
          hrep_chunk e₁ q₁ (by omega) (Nat.mod_lt _ (by positivity))
        obtain ⟨E₂, hE₂_c, hE₂_p, hE₂_s⟩ :=
          hrep_chunk e₂ q₂ (by omega) (Nat.mod_lt _ (by positivity))
        obtain ⟨E₃, hE₃_c, hE₃_p, hE₃_s⟩ := hrep_chunk e₃ q₃ he₃_le (Nat.mod_lt _ (by positivity))
        obtain ⟨E₄, hE₄_c, hE₄_p, hE₄_s⟩ :
            ∃ E₄ : Finset ℕ, E₄.card ≤
              (Nat.log 2 (m / 2) + 1) * 350 * 10 ^ 6 * (Nat.log 2 (m / 2) + 100) ^ 5 +
                B₀ ∧
              (∀ d ∈ E₄, 0 < d ∧ d ∣ Mcore (m / 2)) ∧ E₄.sum id = q₄ := by
          rcases Nat.eq_zero_or_pos q₄ with hq40 | hq4_pos
          · exact ⟨∅, Nat.zero_le _, fun d hd => by simp at hd, by simp [hq40]⟩
          · exact hih_half q₄ hq4_pos hq4_lt
        let S₁ := E₁
        let S₂ := E₂.image (· * 2 ^ e₁)
        let S₃ := E₃.image (· * 2 ^ (e₁ + e₂))
        let S₄ := E₄.image (· * 2 ^ e)
        have hdisj12 : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]; intro d hd1 hd2
          rw [Finset.mem_image] at hd2; obtain ⟨d', hd', rfl⟩ := hd2
          have := (hE₁_p (d' * 2 ^ e₁) hd1).2.1
          have := Nat.le_mul_of_pos_left (2 ^ e₁) (hE₂_p d' hd').1
          omega
        have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
          rw [Finset.disjoint_left]; intro d hd12 hd3
          rw [Finset.mem_image] at hd3; obtain ⟨d', hd', rfl⟩ := hd3
          have hge : 2 ^ (e₁ + e₂) ≤ d' * 2 ^ (e₁ + e₂) :=
            Nat.le_mul_of_pos_left _ (hE₃_p d' hd').1
          rcases Finset.mem_union.mp hd12 with h1 | h2
          · have hlt := (hE₁_p _ h1).2.1
            have : 2 ^ e₁ ≤ 2 ^ (e₁ + e₂) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · rw [Finset.mem_image] at h2; obtain ⟨d'', hd'', heq⟩ := h2
            have hlt : d'' * 2 ^ e₁ < 2 ^ (e₁ + e₂) := by
              rw [pow_add, mul_comm (2 ^ e₁)]
              exact Nat.mul_lt_mul_of_pos_right (hE₂_p d'' hd'').2.1 (by positivity)
            omega
        have hdisj1234 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ := by
          rw [Finset.disjoint_left]; intro d hd123 hd4
          rw [Finset.mem_image] at hd4; obtain ⟨d', hd', rfl⟩ := hd4
          have hge : 2 ^ e ≤ d' * 2 ^ e := Nat.le_mul_of_pos_left _ (hE₄_p d' hd').1
          rcases Finset.mem_union.mp hd123 with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · have hlt := (hE₁_p _ h1).2.1
              have : 2 ^ e₁ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            · rw [Finset.mem_image] at h2; obtain ⟨d'', hd'', heq⟩ := h2
              have hlt : d'' * 2 ^ e₁ < 2 ^ e := by
                have h1 : d'' * 2 ^ e₁ < 2 ^ (e₁ + e₂) := by
                  rw [pow_add, mul_comm (2 ^ e₁)]
                  exact Nat.mul_lt_mul_of_pos_right (hE₂_p d'' hd'').2.1 (by positivity)
                exact h1.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
              omega
          · rw [Finset.mem_image] at h3; obtain ⟨d'', hd'', heq⟩ := h3
            have hlt : d'' * 2 ^ (e₁ + e₂) < 2 ^ e := by
              calc d'' * 2 ^ (e₁ + e₂) < 2 ^ e₃ * 2 ^ (e₁ + e₂) :=
                    Nat.mul_lt_mul_of_pos_right (hE₃_p d'' hd'').2.1 (by positivity)
                _ = 2 ^ e := by rw [← he_sum, pow_add]; ring
            omega
        refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄, ?_, fun d hd => ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj1234, Finset.card_union_of_disjoint hdisj123,
            Finset.card_union_of_disjoint hdisj12]
          have hc1 : S₁.card ≤ 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 := hE₁_c
          have hc2 : S₂.card ≤ 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 :=
            Finset.card_image_le.trans hE₂_c
          have hc3 : S₃.card ≤ 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 :=
            Finset.card_image_le.trans hE₃_c
          have hc4 : S₄.card ≤
              (Nat.log 2 (m / 2) + 1) * 350 * 10 ^ 6 * (Nat.log 2 (m / 2) + 100) ^ 5 + B₀ :=
            Finset.card_image_le.trans hE₄_c
          linarith only [hc1, hc2, hc3, hc4]
        · rcases Finset.mem_union.mp hd with h123 | h4
          · rcases Finset.mem_union.mp h123 with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact ⟨(hE₁_p d h1).1, (hE₁_p d h1).2.2.trans (Nat.mul_dvd_mul_right
                  (Nat.pow_dvd_pow 2 (by omega)) _)⟩
              · rw [Finset.mem_image] at h2; obtain ⟨d', hd', rfl⟩ := h2
                refine ⟨Nat.mul_pos (hE₂_p d' hd').1 (by positivity), ?_⟩
                calc d' * 2 ^ e₁ ∣ (2 ^ e₂ * primorial (m / 2)) * 2 ^ e₁ :=
                      Nat.mul_dvd_mul_right (hE₂_p d' hd').2.2 _
                  _ = 2 ^ (e₁ + e₂) * primorial (m / 2) := by rw [pow_add]; ring
                  _ ∣ 2 ^ (m / 4) * primorial (m / 2) :=
                      Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) _
            · rw [Finset.mem_image] at h3; obtain ⟨d', hd', rfl⟩ := h3
              refine ⟨Nat.mul_pos (hE₃_p d' hd').1 (by positivity), ?_⟩
              calc d' * 2 ^ (e₁ + e₂) ∣ (2 ^ e₃ * primorial (m / 2)) * 2 ^ (e₁ + e₂) :=
                    Nat.mul_dvd_mul_right (hE₃_p d' hd').2.2 _
                _ = 2 ^ e * primorial (m / 2) := by rw [← he_sum, pow_add]; ring
                _ ∣ 2 ^ (m / 4) * primorial (m / 2) :=
                    Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) _
          · rw [Finset.mem_image] at h4; obtain ⟨d', hd', rfl⟩ := h4
            refine ⟨Nat.mul_pos (hE₄_p d' hd').1 (by positivity), ?_⟩
            rw [← hM_eq, mul_comm (2 ^ e)]
            exact Nat.mul_dvd_mul_right (hE₄_p d' hd').2 (2 ^ e)
        · rw [Finset.sum_union hdisj1234, Finset.sum_union hdisj123,
            Finset.sum_union hdisj12]
          have hs2 : S₂.sum id = 2 ^ e₁ * q₂ := by
            rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ (by positivity) h)]
            change (∑ i ∈ E₂, i * 2 ^ e₁) = 2 ^ e₁ * q₂
            rw [← Finset.sum_mul]
            change E₂.sum id * 2 ^ e₁ = 2 ^ e₁ * q₂
            rw [hE₂_s, mul_comm]
          have hs3 : S₃.sum id = 2 ^ (e₁ + e₂) * q₃ := by
            rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ (by positivity) h)]
            change (∑ i ∈ E₃, i * 2 ^ (e₁ + e₂)) = 2 ^ (e₁ + e₂) * q₃
            rw [← Finset.sum_mul]
            change E₃.sum id * 2 ^ (e₁ + e₂) = 2 ^ (e₁ + e₂) * q₃
            rw [hE₃_s, mul_comm]
          have hs4 : S₄.sum id = 2 ^ e * q₄ := by
            rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ (by positivity) h)]
            change (∑ i ∈ E₄, i * 2 ^ e) = 2 ^ e * q₄
            rw [← Finset.sum_mul]
            change E₄.sum id * 2 ^ e = 2 ^ e * q₄
            rw [hE₄_s, mul_comm]
          rw [show S₁.sum id = q₁ from hE₁_s, hs2, hs3, hs4]
          calc q₁ + 2 ^ e₁ * q₂ + 2 ^ (e₁ + e₂) * q₃ + 2 ^ e * q₄
              = q₁ + 2 ^ e₁ * (q₂ + 2 ^ e₂ * (q₃ + 2 ^ e₃ * q₄)) := by
                  rw [← he_sum, pow_add]; ring
            _ = q := by rw [hq_eq3, hq_eq2, hq_eq1]
      -- Step B: U_m = primorial m / primorial (m / 2)
      set P_hi := (Finset.Ioc (m / 2) m).filter Nat.Prime
      have hprim_split : primorial m = P_hi.prod id * primorial (m / 2) := by
        have hpart : (Finset.Icc 1 m).filter Nat.Prime =
            P_hi ∪ (Finset.Icc 1 (m / 2)).filter Nat.Prime := by
          ext p; simp only [P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
            Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            rcases le_or_gt p (m / 2) with h | h
            · exact Or.inr ⟨⟨h1, h⟩, hp⟩
            · exact Or.inl ⟨⟨h, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hdisj : Disjoint P_hi ((Finset.Icc 1 (m / 2)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [P_hi, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp1 hp2; omega
        simp only [primorial, hpart, Finset.prod_union hdisj, id_eq]
      set B := 2 ^ (m / 32)
      have hB2 : 2 ≤ B := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ m / 32)
      have hm_lt_B : m < B := by
        have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
        have h2 : Nat.log 2 m + 1 ≤ m / 32 := by
          have hlog80 : 80 ≤ Nat.log 2 m :=
            (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr
              (le_trans (by norm_num : 2 ^ 80 ≤ 2 ^ 81) hm81)
          have hpow : ∀ t ≥ 80, 32 * (t + 1) ≤ 2 ^ t := by
            intro t ht
            induction t, ht using Nat.le_induction with
            | base => norm_num
            | succ t ht ih => rw [pow_succ']; have : 32 ≤ 2 ^ t := le_trans (by omega) ih; omega
          have := (hpow (Nat.log 2 m) hlog80).trans (Nat.pow_log_le_self 2 (by omega))
          omega
        exact h1.trans_le (Nat.pow_le_pow_right (by omega) h2)
      set fs := P_hi.toList
      have hfs_mem : ∀ p ∈ fs, 1 < p ∧ p ≤ B := by
        intro p hp
        have hp' := Finset.mem_toList.mp hp
        simp only [P_hi, Finset.mem_filter, Finset.mem_Ioc] at hp'
        exact ⟨hp'.2.one_lt, hp'.1.2.trans hm_lt_B.le⟩
      obtain ⟨hchunk_prod, hchunk_mem, hchunk_len, _⟩ :=
        chunkProd_spec B hB2 1 le_rfl (by nlinarith) fs hfs_mem
      set Ds := chunkProd B 1 fs
      have hDs_prod : Ds.prod = P_hi.prod id := by
        rw [hchunk_prod, one_mul, Finset.prod_toList]; rfl
      have hDs_len : Ds.length ≤ 65 := by
        have hprod_le : P_hi.prod id ≤ 4 ^ m := by
          calc P_hi.prod id ≤ primorial m := by
                rw [hprim_split]; exact Nat.le_mul_of_pos_right (P_hi.prod id) (primorial_pos _)
            _ ≤ 4 ^ m := primorial_le_four_pow m
        have hpow_le : 2 ^ ((m / 32) * (Ds.length - 1)) ≤ 2 ^ (2 * m) := by
          calc 2 ^ ((m / 32) * (Ds.length - 1)) = B ^ (Ds.length - 1) := by rw [pow_mul]
            _ ≤ fs.prod := hchunk_len rfl
            _ = P_hi.prod id := by rw [Finset.prod_toList]; rfl
            _ ≤ 4 ^ m := hprod_le
            _ = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul]
        have hexp := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
        by_contra hlt
        rw [not_le] at hlt
        have h65' : 65 ≤ Ds.length - 1 := by omega
        have hmul : m / 32 * 65 ≤ m / 32 * (Ds.length - 1) := Nat.mul_le_mul_left _ h65'
        have h65 : 2 * m < m / 32 * 65 := by omega
        omega
      have hMcore_eq : Mcore m = Ds.prod * (2 ^ e * Mcore (m / 2)) := by
        rw [hDs_prod, Mcore, Mcore, hprim_split]
        have he_eq : e + (m / 2) / 4 = m / 4 := by omega
        calc 2 ^ (m / 4) * (P_hi.prod id * primorial (m / 2))
            = P_hi.prod id * (2 ^ (e + (m / 2) / 4) * primorial (m / 2)) := by
                rw [he_eq]; ring
          _ = P_hi.prod id * (2 ^ e * (2 ^ ((m / 2) / 4) * primorial (m / 2))) := by
                rw [pow_add]; ring
      have hrep_D : ∀ D ∈ Ds, ∀ r, 1 ≤ r → r < D →
          ∃ E : Finset ℕ, E.card ≤ 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 ∧
            (∀ d ∈ E, 0 < d ∧ d ≤ r ∧ d ∣ 2 ^ e * Mcore (m / 2)) ∧ E.sum id = r := by
        intro D hD r hr1 hr2
        have hD_lt : D < B ^ 2 := (hchunk_mem D hD).2
        have hr_lt : r < 2 ^ ((m / 2) / 8) := by
          have hB2_eq : B ^ 2 = 2 ^ (2 * (m / 32)) := by dsimp [B]; rw [← pow_mul]; ring_nf
          have hexp : 2 * (m / 32) ≤ (m / 2) / 8 := by omega
          exact hr2.trans (hD_lt.trans_le (hB2_eq ▸ Nat.pow_le_pow_right (by omega) hexp))
        obtain ⟨E, h1, h2, h3⟩ := exact_digit_rep hm_half_80 hr1 hr_lt
        have hlog_mono : Nat.log 2 (m / 2) ≤ Nat.log 2 m := Nat.log_mono_right (by omega)
        have h1' : E.card ≤ 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 :=
          h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5))
        have hlog_r : Nat.log 2 r ≤ m / 4 := by
          have hle : 2 ^ (Nat.log 2 r) ≤ r := Nat.pow_log_le_self 2 (by omega)
          have hpow : r < 2 ^ (m / 4) := hr_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
          exact ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (hle.trans_lt hpow)).le
        have hM_eq : 2 ^ e * Mcore (m / 2) = 2 ^ (m / 4) * primorial (m / 2) := by
          dsimp [Mcore]; rw [← mul_assoc, ← pow_add, show e + (m / 2) / 4 = m / 4 from by omega]
        refine ⟨E, h1', fun d hd => ?_, h3⟩
        exact ⟨(h2 d hd).1, (h2 d hd).2.1,
          hM_eq ▸ (h2 d hd).2.2.trans (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hlog_r) _)⟩
      have hB_rep' : ∀ q, 1 ≤ q → q < 2 ^ e * Mcore (m / 2) →
          ∃ E : Finset ℕ, E.card ≤ 3 * 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 +
            ((Nat.log 2 (m / 2) + 1) * 350 * 10 ^ 6 * (Nat.log 2 (m / 2) + 100) ^ 5 +
              B₀) ∧
            (∀ d ∈ E, 0 < d ∧ d ∣ 2 ^ e * Mcore (m / 2)) ∧ E.sum id = q := by
        intro q hq1 hq2
        have hM_eq : 2 ^ e * Mcore (m / 2) = 2 ^ (m / 4) * primorial (m / 2) := by
          dsimp [Mcore]; rw [← mul_assoc, ← pow_add, show e + (m / 2) / 4 = m / 4 from by omega]
        obtain ⟨E, h1, h2, h3⟩ := hB_rep q hq1 hq2
        exact ⟨E, h1, fun d hd => ⟨(h2 d hd).1, hM_eq ▸ (h2 d hd).2⟩, h3⟩
      obtain ⟨E, hE_card, hE_prop, hE_sum⟩ :=
        mixed_radix_rep Ds (2 ^ e * Mcore (m / 2)) (5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5)
          (3 * 5 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 +
            ((Nat.log 2 (m / 2) + 1) * 350 * 10 ^ 6 * (Nat.log 2 (m / 2) + 100) ^ 5 +
              B₀))
          (Nat.mul_pos (by positivity) (Mcore_pos _))
          (fun D hD => (hchunk_mem D hD).1) hrep_D hB_rep' hx1 (hMcore_eq ▸ hx2)
      have hlog_step : Nat.log 2 (m / 2) + 1 ≤ Nat.log 2 m := by
        have h := Nat.log_of_one_lt_of_le (by omega : 1 < 2) (by omega : 2 ≤ m)
        omega
      have hlog_le : Nat.log 2 (m / 2) + 100 ≤ Nat.log 2 m + 100 := by omega
      have hcard_le : E.card ≤
          (Nat.log 2 m + 1) * 350 * 10 ^ 6 * (Nat.log 2 m + 100) ^ 5 + B₀ := by
        set K := (Nat.log 2 m + 100) ^ 5
        have hpow5 : (Nat.log 2 (m / 2) + 100) ^ 5 ≤ K := Nat.pow_le_pow_left hlog_le 5
        have hds_mul : Ds.length * (5 * 10 ^ 6 * K) ≤ 65 * (5 * 10 ^ 6 * K) :=
          Nat.mul_le_mul_right _ hDs_len
        have hrec_mul : (Nat.log 2 (m / 2) + 1) * 350 * 10 ^ 6 * (Nat.log 2 (m / 2) + 100) ^ 5 ≤
            Nat.log 2 m * 350 * 10 ^ 6 * K :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlog_step)) hpow5
        have h340 : 65 * (5 * 10 ^ 6 * K) + 3 * 5 * 10 ^ 6 * K ≤ 350 * 10 ^ 6 * K := by
          have : 65 * (5 * 10 ^ 6 * K) + 3 * 5 * 10 ^ 6 * K = 340 * 10 ^ 6 * K := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (by norm_num)
        calc E.card
            ≤ Ds.length * (5 * 10 ^ 6 * K) +
                (3 * 5 * 10 ^ 6 * K +
                  ((Nat.log 2 (m / 2) + 1) * 350 * 10 ^ 6 * (Nat.log 2 (m / 2) + 100) ^ 5 +
                    B₀)) := hE_card
          _ ≤ 65 * (5 * 10 ^ 6 * K) +
                (3 * 5 * 10 ^ 6 * K + (Nat.log 2 m * 350 * 10 ^ 6 * K + B₀)) :=
              Nat.add_le_add hds_mul (Nat.add_le_add_left (Nat.add_le_add_right hrec_mul _) _)
          _ = (65 * (5 * 10 ^ 6 * K) + 3 * 5 * 10 ^ 6 * K) +
                (Nat.log 2 m * 350 * 10 ^ 6 * K + B₀) := by ring
          _ ≤ 350 * 10 ^ 6 * K + (Nat.log 2 m * 350 * 10 ^ 6 * K + B₀) :=
              Nat.add_le_add_right h340 _
          _ = (Nat.log 2 m + 1) * 350 * 10 ^ 6 * K + B₀ := by ring
      exact ⟨E, hcard_le, fun d hd => ⟨(hE_prop d hd).1, hMcore_eq ▸ (hE_prop d hd).2⟩, hE_sum⟩

@[category API, AMS 11]
private lemma factorial_mixed_radix :
    ∃ B₀ : ℕ, ∀ (n : ℕ), 2 ^ 80 ≤ n → ∀ {x : ℕ}, 1 ≤ x → x ≤ n.factorial →
      ∃ E : Finset ℕ, E.card ≤ (Nat.log 2 n + 1) * 600 * 10 ^ 6 * (Nat.log 2 n + 100) ^ 5 +
        B₀ ∧ (∀ d ∈ E, 0 < d ∧ d ∣ n.factorial) ∧ E.sum id = x := by
  obtain ⟨B₀, hB₀⟩ := tail_recursion
  refine ⟨B₀, fun n hn {x} hx1 hx2 => ?_⟩
  rcases eq_or_lt_of_le hx2 with rfl | hx_lt
  · refine ⟨{n.factorial}, ?_, fun d hd => by simp_all [Nat.factorial_pos], by simp⟩
    have h1 : 1 ≤ Nat.log 2 n + 1 := by omega
    have h2 : 1 ≤ (Nat.log 2 n + 100) ^ 5 := Nat.one_le_pow 5 _ (by omega)
    have h3 : 1 ≤ (Nat.log 2 n + 1) * 600 * 10 ^ 6 * (Nat.log 2 n + 100) ^ 5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 (by norm_num)) (by norm_num)) h2
    exact Nat.le_trans h3 (Nat.le_add_right _ _)
  · have hdvd : Mcore n ∣ n.factorial := Mcore_dvd_factorial n (by omega)
    set Q := n.factorial / Mcore n
    have hQ_pos : 0 < Q := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) hdvd) (Mcore_pos n)
    have hfac_eq : n.factorial = Q * Mcore n := (Nat.div_mul_cancel hdvd).symm
    set B := 2 ^ (n / 16)
    have hB2 : 2 ≤ B := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ n / 16)
    have hn_lt_B : n < B := by
      have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have h2 : Nat.log 2 n + 1 ≤ n / 16 := by
        have hlog80 : 80 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hn
        have hpow : ∀ t ≥ 80, 16 * (t + 1) ≤ 2 ^ t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => norm_num
          | succ t ht ih => rw [pow_succ']; have : 16 ≤ 2 ^ t := le_trans (by omega) ih; omega
        have := (hpow (Nat.log 2 n) hlog80).trans (Nat.pow_log_le_self 2 (by omega))
        omega
      exact h1.trans_le (Nat.pow_le_pow_right (by omega) h2)
    set fs := Q.primeFactorsList
    have hfs_prod : fs.prod = Q := Nat.prod_primeFactorsList hQ_pos.ne'
    have hfs_mem : ∀ p ∈ fs, 1 < p ∧ p ≤ B := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactorsList hp
      have hp_dvd_fac : p ∣ n.factorial :=
        (Nat.dvd_of_mem_primeFactorsList hp).trans (Nat.div_dvd_of_dvd hdvd)
      exact ⟨hp_prime.one_lt, (hp_prime.dvd_factorial.mp hp_dvd_fac).trans hn_lt_B.le⟩
    obtain ⟨hchunk_prod, hchunk_mem, hchunk_len, _⟩ :=
      chunkProd_spec B hB2 1 le_rfl (by nlinarith) fs hfs_mem
    set Ds := chunkProd B 1 fs
    have hDs_prod : Ds.prod = Q := by rw [hchunk_prod, one_mul, hfs_prod]
    have hDs_len : Ds.length ≤ 16 * (Nat.log 2 n + 1) + 1 := by
      have hQ_le : Q ≤ n ^ n := (Nat.div_le_self _ _).trans (Nat.factorial_le_pow n)
      have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have hpow_le : 2 ^ ((n / 16) * (Ds.length - 1)) ≤ 2 ^ (n * (Nat.log 2 n + 1)) := by
        calc 2 ^ ((n / 16) * (Ds.length - 1)) = B ^ (Ds.length - 1) := by rw [pow_mul]
          _ ≤ fs.prod := hchunk_len rfl
          _ = Q := hfs_prod
          _ ≤ n ^ n := hQ_le
          _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ n := Nat.pow_le_pow_left hn_lt.le n
          _ = 2 ^ (n * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
      have hexp := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
      by_contra hlt
      rw [not_le] at hlt
      have hlen : 16 * (Nat.log 2 n + 1) + 1 ≤ Ds.length - 1 := by omega
      have hmul : (n / 16) * (16 * (Nat.log 2 n + 1) + 1) ≤ (n / 16) * (Ds.length - 1) :=
        Nat.mul_le_mul_left _ hlen
      have hlog_small : 15 * (Nat.log 2 n + 1) < n / 16 := by
        have hlog80 : 80 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hn
        have hpow : ∀ t ≥ 80, 256 * (t + 1) ≤ 2 ^ t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => norm_num
          | succ t ht ih => rw [pow_succ']; have : 256 ≤ 2 ^ t := le_trans (by omega) ih; omega
        have h256 : 256 * (Nat.log 2 n + 1) ≤ n :=
          (hpow (Nat.log 2 n) hlog80).trans (Nat.pow_log_le_self 2 (by omega))
        omega
      have h_ineq : n * (Nat.log 2 n + 1) < (n / 16) * (16 * (Nat.log 2 n + 1) + 1) := by
        have h1 : n * (Nat.log 2 n + 1) ≤ ((n / 16) * 16 + 15) * (Nat.log 2 n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : ((n / 16) * 16 + 15) * (Nat.log 2 n + 1) =
            (n / 16) * (16 * (Nat.log 2 n + 1)) + 15 * (Nat.log 2 n + 1) := by ring
        have h3 : (n / 16) * (16 * (Nat.log 2 n + 1) + 1) =
            (n / 16) * (16 * (Nat.log 2 n + 1)) + n / 16 := by ring
        omega
      omega
    have hrep_D : ∀ D ∈ Ds, ∀ r, 1 ≤ r → r < D →
        ∃ E : Finset ℕ, E.card ≤ 5 * 10 ^ 6 * (Nat.log 2 n + 100) ^ 5 ∧
          (∀ d ∈ E, 0 < d ∧ d ≤ r ∧ d ∣ Mcore n) ∧ E.sum id = r := by
      intro D hD r hr1 hr2
      have hD_lt : D < B ^ 2 := (hchunk_mem D hD).2
      have hr_lt : r < 2 ^ (n / 8) := by
        have hB2_eq : B ^ 2 = 2 ^ (2 * (n / 16)) := by dsimp [B]; rw [← pow_mul]; ring_nf
        exact hr2.trans (hD_lt.trans_le (hB2_eq ▸ Nat.pow_le_pow_right (by omega) (by omega)))
      obtain ⟨E, h1, h2, h3⟩ := exact_digit_rep hn hr1 hr_lt
      have hlog_r : Nat.log 2 r ≤ n / 4 := by
        have hle : 2 ^ (Nat.log 2 r) ≤ r := Nat.pow_log_le_self 2 (by omega)
        have hpow : r < 2 ^ (n / 4) := hr_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
        exact ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (hle.trans_lt hpow)).le
      refine ⟨E, h1, fun d hd => ?_, h3⟩
      exact ⟨(h2 d hd).1, (h2 d hd).2.1,
        (h2 d hd).2.2.trans (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hlog_r) _)⟩
    have htop : ∀ q, 1 ≤ q → q < Mcore n →
        ∃ E : Finset ℕ, E.card ≤
          (Nat.log 2 n + 1) * 350 * 10 ^ 6 * (Nat.log 2 n + 100) ^ 5 + B₀ ∧
          (∀ d ∈ E, 0 < d ∧ d ∣ Mcore n) ∧ E.sum id = q :=
      fun q hq1 hq2 => hB₀ n (le_trans (by norm_num) hn) hq1 hq2
    obtain ⟨E, hE_card, hE_prop, hE_sum⟩ :=
      mixed_radix_rep Ds (Mcore n) (5 * 10 ^ 6 * (Nat.log 2 n + 100) ^ 5)
        ((Nat.log 2 n + 1) * 350 * 10 ^ 6 * (Nat.log 2 n + 100) ^ 5 + B₀)
        (Mcore_pos n) (fun D hD => (hchunk_mem D hD).1) hrep_D htop hx1
        (by rw [hDs_prod, ← hfac_eq]; exact hx_lt)
    have hcard_le : E.card ≤
        (Nat.log 2 n + 1) * 600 * 10 ^ 6 * (Nat.log 2 n + 100) ^ 5 + B₀ := by
      set K := (Nat.log 2 n + 100) ^ 5
      have hds_mul : Ds.length * (5 * 10 ^ 6 * K) ≤ (17 * (Nat.log 2 n + 1)) * (5 * 10 ^ 6 * K) :=
        Nat.mul_le_mul_right _ (by omega)
      calc E.card
          ≤ Ds.length * (5 * 10 ^ 6 * K) + ((Nat.log 2 n + 1) * 350 * 10 ^ 6 * K + B₀) := hE_card
        _ ≤ (17 * (Nat.log 2 n + 1)) * (5 * 10 ^ 6 * K) +
              ((Nat.log 2 n + 1) * 350 * 10 ^ 6 * K + B₀) := Nat.add_le_add_right hds_mul _
        _ = (Nat.log 2 n + 1) * 435 * 10 ^ 6 * K + B₀ := by ring
        _ ≤ (Nat.log 2 n + 1) * 600 * 10 ^ 6 * K + B₀ :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (by norm_num)))) _
    refine ⟨E, hcard_le, fun d hd => ⟨(hE_prop d hd).1, ?_⟩, hE_sum⟩
    rw [hfac_eq, ← hDs_prod]
    exact (hE_prop d hd).2

end Erdos18

@[expose] public section

open Filter Asymptotics Real

namespace Erdos18

/-- For a practical number $n$, $h(n)$ is the maximum over all $1 ≤ m ≤ n$ of
the minimum number of divisors of $n$ needed to represent $m$ as a sum of
distinct divisors. -/
noncomputable def practicalH (n : ℕ) : ℕ :=
  Finset.sup (Finset.Icc 1 n) fun m =>
    sInf {k | ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card = k ∧ m ∈ subsetSums D}

/- ### Examples for `practicalH` -/

/-- $h(1) = 1$: we need the single divisor {1} to represent 1. -/
@[category test, AMS 11]
theorem practicalH_one : practicalH 1 = 1 := by
  norm_num [subsetSums, practicalH]

/-- $h(2) = 1$: divisors are {1, 2}, each of m=1,2 needs only 1 divisor. -/
@[category test, AMS 11]
theorem practicalH_two : practicalH 2 = 1 := by
  simp only [practicalH, (by decide : Finset.Icc 1 2 = ({1, 2} : Finset ℕ)),
    (by decide : Nat.divisors 2 = ({1, 2} : Finset ℕ)), Finset.sup_insert, Finset.sup_singleton]
  have h1 : sInf {k | ∃ D : Finset ℕ, D ⊆ {1, 2} ∧ D.card = k ∧ 1 ∈ subsetSums D} = 1 :=
    le_antisymm (Nat.sInf_le ⟨{1}, by simp, rfl, {1}, rfl.subset, by simp⟩)
      (le_csInf ⟨1, {1}, by simp, rfl, {1}, rfl.subset, by simp⟩ fun k ⟨D, _, hD, B, hB, hm⟩ =>
        hD ▸ Finset.one_le_card.mpr
          ((Finset.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hm).mono hB))
  have h2 : sInf {k | ∃ D : Finset ℕ, D ⊆ {1, 2} ∧ D.card = k ∧ 2 ∈ subsetSums D} = 1 :=
    le_antisymm (Nat.sInf_le ⟨{2}, by simp, rfl, {2}, rfl.subset, by simp⟩)
      (le_csInf ⟨1, {2}, by simp, rfl, {2}, rfl.subset, by simp⟩ fun k ⟨D, _, hD, B, hB, hm⟩ =>
        hD ▸ Finset.one_le_card.mpr
          ((Finset.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hm).mono hB))
  simp [h1, h2]

/-- $h(6) = 2$: divisors are {1, 2, 3, 6}. The hardest m to represent is
m=4 or m=5, each requiring 2 divisors: 4=1+3, 5=2+3. -/
@[category test, AMS 11]
theorem practicalH_six : practicalH 6 = 2 := by
  have hdiv : Nat.divisors 6 = ({1, 2, 3, 6} : Finset ℕ) := by decide
  apply le_antisymm
  · -- practicalH 6 ≤ 2 : each m in [1,6] is a sum of at most two divisors of 6.
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨hm1, hm2⟩ := hm
    interval_cases m
    · exact Nat.sInf_le ⟨{1, 2}, by rw [hdiv]; decide, by decide, {1}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 2}, by rw [hdiv]; decide, by decide, {2}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 2}, by rw [hdiv]; decide, by decide, {1, 2}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 3}, by rw [hdiv]; decide, by decide, {1, 3}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{2, 3}, by rw [hdiv]; decide, by decide, {2, 3}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 6}, by rw [hdiv]; decide, by decide, {6}, by simp, by decide⟩
  · -- 2 ≤ practicalH 6, witnessed by m = 4 (which needs two divisors: 4 = 1 + 3).
    have h4 : (4 : ℕ) ∈ Finset.Icc 1 6 := by decide
    refine le_trans ?_ (Finset.le_sup h4)
    apply le_csInf
    · exact ⟨2, {1, 3}, by rw [hdiv]; decide, by decide, {1, 3}, by simp, by decide⟩
    · rintro k ⟨D, hDsub, hDcard, B, hBsub, hBsum⟩
      by_contra! hk
      interval_cases k
      · -- D.card = 0 : D = ∅, so B = ∅ and the sum is 0 ≠ 4.
        rw [Finset.card_eq_zero] at hDcard
        subst hDcard
        rw [Finset.coe_empty, Set.subset_empty_iff, Finset.coe_eq_empty] at hBsub
        subst hBsub
        simp at hBsum
      · -- D.card = 1 : D = {d} with d ∣ 6, so the sum is 0 or d, neither equal to 4.
        rw [Finset.card_eq_one] at hDcard
        obtain ⟨d, rfl⟩ := hDcard
        have hd : d ∈ Nat.divisors 6 := hDsub (by simp)
        rw [hdiv] at hd
        rw [Finset.coe_subset, Finset.subset_singleton_iff] at hBsub
        fin_cases hd <;>
          rcases hBsub with h | h <;> subst h <;> simp at hBsum

/-- $h(12) = 3$: divisors are {1, 2, 3, 4, 6, 12}. The hardest m is
m=11, requiring 3 divisors: 11=1+4+6. -/
@[category test, AMS 11]
theorem practicalH_twelve : practicalH 12 = 3 := by
  have hdiv : Nat.divisors 12 = ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by decide
  apply le_antisymm
  · -- practicalH 12 ≤ 3 : each m in [1,12] is a sum of at most three divisors of 12.
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨hm1, hm2⟩ := hm
    interval_cases m
    · exact Nat.sInf_le ⟨{1, 2, 3}, by rw [hdiv]; decide, by decide, {1}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 2, 3}, by rw [hdiv]; decide, by decide, {2}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 2, 3}, by rw [hdiv]; decide, by decide, {3}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 4, 6}, by rw [hdiv]; decide, by decide, {4}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 4, 6}, by rw [hdiv]; decide, by decide, {1, 4}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 2, 3}, by rw [hdiv]; decide, by decide, {1, 2, 3}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 4, 6}, by rw [hdiv]; decide, by decide, {1, 6}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{2, 4, 6}, by rw [hdiv]; decide, by decide, {2, 6}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{3, 4, 6}, by rw [hdiv]; decide, by decide, {3, 6}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{4, 6, 12}, by rw [hdiv]; decide, by decide, {4, 6}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{1, 4, 6}, by rw [hdiv]; decide, by decide, {1, 4, 6}, by simp, by decide⟩
    · exact Nat.sInf_le ⟨{2, 4, 6}, by rw [hdiv]; decide, by decide, {2, 4, 6}, by simp, by decide⟩
  · -- 3 ≤ practicalH 12, witnessed by m = 11 (needs three divisors: 11 = 1 + 4 + 6).
    have h11 : (11 : ℕ) ∈ Finset.Icc 1 12 := by decide
    refine le_trans ?_ (Finset.le_sup h11)
    apply le_csInf
    · exact ⟨3, {1, 4, 6}, by rw [hdiv]; decide, by decide, {1, 4, 6}, by simp, by decide⟩
    · rintro k ⟨D, hDsub, hDcard, B, hBsub, hBsum⟩
      by_contra! hk
      interval_cases k
      · rw [Finset.card_eq_zero] at hDcard
        subst hDcard
        rw [Finset.coe_empty, Set.subset_empty_iff, Finset.coe_eq_empty] at hBsub
        subst hBsub
        simp at hBsum
      · rw [Finset.card_eq_one] at hDcard
        obtain ⟨d, rfl⟩ := hDcard
        have hd : d ∈ Nat.divisors 12 := hDsub (by simp)
        rw [hdiv] at hd
        rw [Finset.coe_subset, Finset.subset_singleton_iff] at hBsub
        fin_cases hd <;> rcases hBsub with h | h <;> subst h <;> simp at hBsum
      · rw [Finset.card_eq_two] at hDcard
        obtain ⟨a, b, hab, rfl⟩ := hDcard
        have ha : a ∈ Nat.divisors 12 := hDsub (by simp)
        have hb : b ∈ Nat.divisors 12 := hDsub (by simp)
        rw [hdiv] at ha hb
        have hBp : B ⊆ ({a, b} : Finset ℕ) := Finset.coe_subset.mp hBsub
        have key : ∀ S ∈ ({a, b} : Finset ℕ).powerset, S.sum (fun x => x) ≠ 11 := by
          fin_cases ha <;> fin_cases hb <;> decide
        exact key B (Finset.mem_powerset.mpr hBp) hBsum.symm

/-- $h(56) = 5$: the hard value is `55`, which needs five divisors of `56`. -/
@[category test, AMS 11, formal_proof using formal_conjectures at
  "https://github.com/AlperTheKing/formal-conjectures/blob/fae83fbe5662aa759b8570ca7d04bb118da64f1d/FormalConjectures/ErdosProblems/18.lean#L301"]
theorem practicalH_fiftysix : practicalH 56 = 5 := by
  sorry

/-- $h(7200) = 6$. The upper bound uses `7200 = 60 * 120`;
the hard value is `6667`. -/
@[category test, AMS 11, formal_proof using formal_conjectures at
  "https://github.com/AlperTheKing/formal-conjectures/blob/fae83fbe5662aa759b8570ca7d04bb118da64f1d/FormalConjectures/ErdosProblems/18.lean#L396"]
theorem practicalH_7200 : practicalH 7200 = 6 := by
  sorry

/-- For any practical number $n$, $h(n)$ ≤ number of divisors of $n$. -/
@[category test, AMS 11]
theorem practicalH_le_divisors (n : ℕ) (hn : Nat.IsPractical n) :
    practicalH n ≤ n.divisors.card := by
  simp only [practicalH, Finset.sup_le_iff, Finset.mem_Icc]
  exact fun m ⟨_, hm⟩ => Nat.sInf_le ⟨n.divisors, Finset.Subset.refl _, rfl, hn m hm⟩

/-- $h(n!)$ is well-defined since $n!$ is practical for $n ≥ 1$. -/
@[category textbook, AMS 11]
theorem factorial_isPractical (n : ℕ) : Nat.IsPractical n.factorial := by
    induction n with
  | zero =>
    intro m hm; simp at hm; interval_cases m
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ n ih =>
    intro m hm
    by_cases hle : m ≤ n.factorial
    · exact subsetSums_mono (by exact_mod_cast (Nat.divisors_subset_of_dvd
        (Nat.factorial_ne_zero _) (Nat.factorial_dvd_factorial n.le_succ))) (ih m hle)
    · push Not at hle; rw [Nat.factorial_succ] at hm
      set q := m / (n + 1); set r := m % (n + 1)
      have h_div : m = (n + 1) * q + r := (Nat.div_add_mod m (n + 1)).symm
      have h_r_lt : r < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
      obtain ⟨B, hB_sub, hB_sum⟩ := ih q (Nat.div_le_of_le_mul (by linarith))
      have hdvd : ∀ d ∈ B, d * (n + 1) ∈ (n + 1).factorial.divisors := fun d hd => by
        refine Nat.mem_divisors.mpr ⟨?_, Nat.factorial_ne_zero _⟩
        rw [mul_comm, Nat.factorial_succ]
        exact mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (by exact_mod_cast hB_sub hd))
      have hB'_sum : (B.image (· * (n + 1))).sum id = (n + 1) * q := by
        rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ (by omega) h)]
        simp [Finset.mul_sum, mul_comm, hB_sum]
      by_cases hr : r = 0
      · rw [show m = (B.image (· * (n + 1))).sum id from by rw [hB'_sum]; omega]
        exact ⟨_, fun x hx => by
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx; exact hdvd d hd, rfl⟩
      · have h_disj : Disjoint (B.image (· * (n + 1))) {r} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_image]; rintro ⟨d, hd, hdr⟩
          have : 0 < d := Nat.pos_of_dvd_of_pos
            (Nat.dvd_of_mem_divisors (by exact_mod_cast hB_sub hd)) (Nat.factorial_pos n)
          have := le_mul_of_one_le_left (Nat.zero_le (n + 1)) this
          omega
        rw [show m = (B.image (· * (n + 1)) ∪ {r}).sum id from by
          rw [Finset.sum_union h_disj, Finset.sum_singleton, hB'_sum, id_eq]; exact h_div]
        exact ⟨_, fun x hx => by
          rcases Finset.mem_union.mp hx with h | h
          · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h; exact hdvd d hd
          · rw [Finset.mem_singleton.mp h]; exact Nat.mem_divisors.mpr
              ⟨(Nat.dvd_factorial (by omega) (by omega)).trans
                (Nat.factorial_dvd_factorial n.le_succ), Nat.factorial_ne_zero _⟩, rfl⟩

/- ### Erdős's Conjectures -/

/--
**Conjecture 3.**
Or perhaps even $h(n!) < (\log n)^{O(1)}$?

Erdős offered \$250 for a proof or disproof.
-/
@[category research solved, AMS 11]
theorem erdos_18c :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (practicalH n.factorial : ℝ) < (log n) ^ C := by
  refine ⟨7, by norm_num, ?_⟩
  obtain ⟨B₀, hB₀⟩ := factorial_mixed_radix
  have h_le : ∀ n : ℕ, 2 ^ 80 ≤ n →
      practicalH n.factorial ≤
        (Nat.log 2 n + 1) * 600 * 10 ^ 6 * (Nat.log 2 n + 100) ^ 5 + B₀ := by
    intro n hn
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨E, hE_card, hE_prop, hE_sum⟩ := hB₀ n hn hm.1 hm.2
    refine le_trans (Nat.sInf_le ⟨E, fun d hd => ?_, rfl, E, rfl.subset, hE_sum.symm⟩) hE_card
    exact Nat.mem_divisors.mpr ⟨(hE_prop d hd).2, Nat.factorial_ne_zero n⟩
  let C₀ : ℝ := (B₀ : ℝ)
  have hC₀_nonneg : 0 ≤ C₀ := Nat.cast_nonneg B₀
  let M : ℝ := (3 ^ 6 * 600 * 10 ^ 6 : ℝ) + C₀ + 100
  have h_log_large : ∀ᶠ n : ℕ in atTop, M ≤ log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop M)
  filter_upwards [eventually_ge_atTop (2 ^ 80), h_log_large] with n hn hM
  have h1 : (practicalH n.factorial : ℝ) ≤
      ((Nat.log 2 n : ℝ) + 1) * 600 * 10 ^ 6 * ((Nat.log 2 n : ℝ) + 100) ^ 5 + C₀ := by
    dsimp [C₀]
    exact_mod_cast h_le n hn
  have hlog2 : (Nat.log 2 n : ℝ) ≤ 2 * log n := by
    have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ log n := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hpow
    rw [Real.log_pow] at hlog_le
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hL_ge : 100 ≤ log n := by
    have : 0 ≤ (3 ^ 6 * 600 * 10 ^ 6 : ℝ) := by positivity
    linarith
  have hL_pos : 0 < log n := by linarith
  have h2L1 : (Nat.log 2 n : ℝ) + 1 ≤ 3 * log n := by linarith
  have h2L100 : (Nat.log 2 n : ℝ) + 100 ≤ 3 * log n := by linarith
  have hpoly : ((Nat.log 2 n : ℝ) + 1) * 600 * 10 ^ 6 * ((Nat.log 2 n : ℝ) + 100) ^ 5 ≤
      (3 ^ 6 * 600 * 10 ^ 6 : ℝ) * (log n) ^ 6 := by
    have hpow5 : ((Nat.log 2 n : ℝ) + 100) ^ 5 ≤ (3 * log n) ^ 5 := by gcongr
    calc ((Nat.log 2 n : ℝ) + 1) * 600 * 10 ^ 6 * ((Nat.log 2 n : ℝ) + 100) ^ 5
        ≤ (3 * log n) * 600 * 10 ^ 6 * (3 * log n) ^ 5 := by gcongr
      _ = (3 ^ 6 * 600 * 10 ^ 6 : ℝ) * (log n) ^ 6 := by ring
  have hL6_ge1 : 1 ≤ (log n) ^ 6 := one_le_pow₀ (by linarith)
  have h_sum_lt : (3 ^ 6 * 600 * 10 ^ 6 : ℝ) * (log n) ^ 6 + C₀ <
      (log n) ^ 7 := by
    calc (3 ^ 6 * 600 * 10 ^ 6 : ℝ) * (log n) ^ 6 + C₀
        ≤ (3 ^ 6 * 600 * 10 ^ 6 : ℝ) * (log n) ^ 6 + C₀ * (log n) ^ 6 := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) hL6_ge1
      _ = ((3 ^ 6 * 600 * 10 ^ 6 : ℝ) + C₀) * (log n) ^ 6 := by ring
      _ < (log n) * (log n) ^ 6 := by
          gcongr
          linarith
      _ = (log n) ^ 7 := by ring
  calc (practicalH n.factorial : ℝ)
      ≤ ((Nat.log 2 n : ℝ) + 1) * 600 * 10 ^ 6 * ((Nat.log 2 n : ℝ) + 100) ^ 5 + C₀ := h1
    _ ≤ (3 ^ 6 * 600 * 10 ^ 6 : ℝ) * (log n) ^ 6 + C₀ := by linarith
    _ < (log n) ^ 7 := h_sum_lt
    _ = (log n) ^ (7 : ℝ) := (Real.rpow_natCast (log n) 7).symm

/--
**Conjecture 2.**
Is it true that $h(n!) < n^{o(1)}$? That is, for all $\varepsilon > 0$,
is $h(n!) < n^\varepsilon$ for sufficiently large $n$?
-/
@[category research solved, AMS 11]
theorem erdos_18b :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (practicalH n.factorial : ℝ) < (n : ℝ) ^ ε := by
  intro ε hε
  obtain ⟨C, hC, h18c⟩ := erdos_18c
  have ho : Real.log =o[atTop] (fun x : ℝ => x ^ (ε / C)) :=
    isLittleO_log_rpow_atTop (div_pos hε hC)
  have hbound : ∀ᶠ n : ℕ in atTop, ‖log n‖ ≤ (1 / 2 : ℝ) * ‖(n : ℝ) ^ (ε / C)‖ :=
    tendsto_natCast_atTop_atTop.eventually (ho.bound (by norm_num : (0 : ℝ) < 1 / 2))
  have hlog1 : ∀ᶠ n : ℕ in atTop, 1 < log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)
  filter_upwards [h18c, hbound, hlog1, eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4
  have hlog_pos : 0 < log n := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn4
  have hrpow_pos : 0 < (n : ℝ) ^ (ε / C) := Real.rpow_pos_of_pos hn_pos _
  have hlog_lt : log n < (n : ℝ) ^ (ε / C) := by
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hrpow_pos.le] at hn2
    linarith
  calc (practicalH n.factorial : ℝ) < (log n) ^ C := hn1
    _ < ((n : ℝ) ^ (ε / C)) ^ C := Real.rpow_lt_rpow hlog_pos.le hlog_lt hC
    _ = (n : ℝ) ^ (ε / C * C) := (Real.rpow_mul hn_pos.le (ε / C) C).symm
    _ = (n : ℝ) ^ ε := by rw [div_mul_cancel₀ ε hC.ne']

/--
**Conjecture 1.**
Are there infinitely many practical numbers $m$ such that $h(m) < (\log \log m)^{O(1)}$?

More precisely: does there exist a constant $C > 0$ such that for infinitely many
practical numbers $m$, we have $h(m) < (\log \log m)^C$?
-/
@[category research solved, AMS 11]
theorem erdos_18a :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ m in atTop, Nat.IsPractical m ∧
      (practicalH m : ℝ) < (log (log m)) ^ C := by
  obtain ⟨C, hC, h18c⟩ := erdos_18c
  refine ⟨C, hC, ?_⟩
  have hlog1 : ∀ᶠ n : ℕ in atTop, 1 < log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)
  have hevent : ∀ᶠ n : ℕ in atTop,
      7 ≤ n ∧ 1 < log n ∧ (practicalH n.factorial : ℝ) < (log n) ^ C :=
    (eventually_ge_atTop 7).and (hlog1.and h18c)
  rw [Filter.eventually_atTop] at hevent
  obtain ⟨n₀, hn₀⟩ := hevent
  rw [Filter.frequently_atTop]
  intro N
  let n := max N n₀
  have hn : n₀ ≤ n := le_max_right N n₀
  obtain ⟨hn7, hlog_gt, h18c_n⟩ := hn₀ n hn
  refine ⟨n.factorial, le_trans (le_max_left N n₀) (Nat.self_le_factorial n),
    factorial_isPractical n, ?_⟩
  have h3_le_fac : ∀ k ≥ 7, 3 ^ k ≤ k.factorial := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ k hk ih =>
      rw [pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  have hexp_lt : Real.exp n < (n.factorial : ℝ) := by
    have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp n = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
      _ < 3 ^ n := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by omega)
      _ ≤ (n.factorial : ℝ) := by exact_mod_cast h3_le_fac n hn7
  have hn_lt_log : (n : ℝ) < log n.factorial := by
    have := Real.log_lt_log (Real.exp_pos n) hexp_lt
    rwa [Real.log_exp] at this
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_lt : log n < log (log n.factorial) := Real.log_lt_log hn_pos hn_lt_log
  calc (practicalH n.factorial : ℝ) < (log n) ^ C := h18c_n
    _ < (log (log n.factorial)) ^ C := Real.rpow_lt_rpow (by linarith) hlog_lt hC

set_option linter.style.formal_proof_palomar false in
/--
**Erdős's Theorem.**
Erdős proved that $h(n!) < n$ for all $n \ge 1$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/b246a4165f55ada0614aa2b85c8bc6381522e808/erdos-18/Solution.lean#L31"]
theorem erdos_18_upper_bound :
    ∀ᶠ n : ℕ in atTop, practicalH (Nat.factorial n) < n := by
  sorry

/--
**Vose's Theorem.**
Vose proved the existence of infinitely many practical numbers $m$ such that
$h(m) \ll (\log m)^{1/2}$. This gives a positive answer to a weaker form of Conjecture 1.
-/
@[category research solved, AMS 11]
theorem erdos_18_vose :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ m in atTop, Nat.IsPractical m ∧
      (practicalH m : ℝ) < C * (log m) ^ (1 / 2 : ℝ) := by
  sorry

end Erdos18
