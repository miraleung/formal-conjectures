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
# Ben Green's Open Problem 55

*Reference:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.55)
- [Au14] T. Austin, Partial difference equations over compact Abelian groups, I: modules of solutions,
  https://arxiv.org/abs/1305.7269.
- [GrTa10] Green, Benjamin, and Terence Tao. "Linear equations in primes."
  Annals of mathematics (2010): 1753-1850.
- [GTZ12] Green, Ben, Terence Tao, and Tamar Ziegler. "An inverse theorem for the Gowers $U^{s+1}[N]$-norm."
  Annals of Mathematics (2012): 1231-1372.
-/

@[expose] public section

namespace Green55

open scoped BigOperators
open Complex

/-- Shorthand notation for `𝔽 p n` over `p, n` as variables. -/
local macro "𝔽ₚⁿ" : term => `(𝔽 $(Lean.mkIdent `p) $(Lean.mkIdent `n))

/--
The fourth power of the box norm of a function $g : G \times G \to \mathbb{C}$ on a finite type $G$.
See [GrTa10, Appendix B.1].
-/
noncomputable def boxNorm4 {G : Type*} [Fintype G] (g : G × G → ℂ) : ℝ :=
  (1 / (Nat.card G : ℝ)^4) * (∑ x₁ : G, ∑ x₂ : G, ∑ y₁ : G, ∑ y₂ : G,
    g (x₁, y₁) * star (g (x₁, y₂)) * star (g (x₂, y₁)) * g (x₂, y₂)).re

/-! ### Section 1: Finite Averages, Box Norms, Sampling, and Step Functions -/

section BasicAverages

/-- Normalized average of a complex-valued function on a finite type. -/
private noncomputable def avg {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (Fintype.card α : ℂ)⁻¹ * ∑ x : α, f x

/-- Normalized average of a real-valued function on a finite type. -/
private noncomputable def ravg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x

@[category API, AMS 5 11]
private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [RCLike.star_def] using Complex.mul_conj' z

@[category API, AMS 5 11]
private lemma ravg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ravg f := by
  unfold ravg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ => hf x)

@[category API, AMS 5 11]
private lemma ravg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    ravg f ≤ ravg g := by
  unfold ravg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

@[category API, AMS 5 11]
private lemma ravg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    ravg (fun _ : α => c) = c := by
  unfold ravg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

@[category API, AMS 5 11]
private lemma avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) :
    avg (fun _ : α => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

@[category API, AMS 5 11]
private lemma ravg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    ravg (fun x => f x + g x) = ravg f + ravg g := by
  simp [ravg, Finset.sum_add_distrib, mul_add]

@[category API, AMS 5 11]
private lemma ravg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    ravg (fun x => f x - g x) = ravg f - ravg g := by
  simp [ravg, Finset.sum_sub_distrib, mul_sub]

@[category API, AMS 5 11]
private lemma ravg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    ravg (fun x => c * f x) = c * ravg f := by
  simp only [ravg, ← Finset.mul_sum]; ring

@[category API, AMS 5 11]
private lemma ravg_mul_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    ravg (fun x => f x * c) = ravg f * c := by
  simp only [ravg, ← Finset.sum_mul]; ring

@[category API, AMS 5 11]
private lemma avg_add {α : Type*} [Fintype α] (f g : α → ℂ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, mul_add]

@[category API, AMS 5 11]
private lemma avg_sub {α : Type*} [Fintype α] (f g : α → ℂ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, mul_sub]

@[category API, AMS 5 11]
private lemma avg_const_mul {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum]; ring

@[category API, AMS 5 11]
private lemma avg_mul_const {α : Type*} [Fintype α] (f : α → ℂ) (c : ℂ) :
    avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul]; ring

@[category API, AMS 5 11]
private lemma avg_star {α : Type*} [Fintype α] (f : α → ℂ) :
    avg (fun x => star (f x)) = star (avg f) := by
  simp [avg]

@[category API, AMS 5 11]
private lemma avg_re {α : Type*} [Fintype α] (f : α → ℂ) :
    (avg f).re = ravg (fun x => (f x).re) := by
  simp [avg, ravg, Complex.re_sum]

@[category API, AMS 5 11]
private lemma norm_avg_le {α : Type*} [Fintype α] (f : α → ℂ) :
    ‖avg f‖ ≤ ravg (fun x => ‖f x‖) := by
  unfold avg ravg
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

@[category API, AMS 5 11]
private lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  unfold avg
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  ring

@[category API, AMS 5 11]
private lemma ravg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    ravg f = ravg (fun a => ravg (fun b => f (a, b))) := by
  unfold ravg
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  ring

@[category API, AMS 5 11]
private lemma avg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ) :
    avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

@[category API, AMS 5 11]
private lemma ravg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ravg (fun a => ravg (fun b => f a b)) = ravg (fun b => ravg (fun a => f a b)) := by
  unfold ravg
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

@[category API, AMS 5 11]
private lemma avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℂ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

@[category API, AMS 5 11]
private lemma ravg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    ravg (fun a => f (e a)) = ravg f := by
  unfold ravg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

@[category API, AMS 5 11]
private lemma avg_add_right {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (f : G → ℂ) :
    avg (fun x => f (x + a)) = avg f :=
  avg_equiv (Equiv.addRight a) f

@[category API, AMS 5 11]
private lemma ravg_add_right {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (f : G → ℝ) :
    ravg (fun x => f (x + a)) = ravg f :=
  ravg_equiv (Equiv.addRight a) f

@[category API, AMS 5 11]
private lemma exists_of_ravg_le {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ravg f ≤ c) : ∃ x : α, f x ≤ c := by
  by_contra hall
  push Not at hall
  have hlt : c < ravg f := by
    rw [← ravg_const (α := α) c]
    unfold ravg
    apply mul_lt_mul_of_pos_left
    · exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hall x)
    · exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  linarith

@[category API, AMS 5 11]
private lemma exists_of_ravg_ge {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : c ≤ ravg f) : ∃ x : α, c ≤ f x := by
  have h' : ravg (fun x => -f x) ≤ -c := by
    have : ravg (fun x => -f x) = -ravg f := by
      simp [ravg, Finset.sum_neg_distrib]
    linarith
  obtain ⟨x, hx⟩ := exists_of_ravg_le h'
  exact ⟨x, by linarith⟩

@[category API, AMS 5 11]
private lemma exists_of_ravg_lt {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ravg f < c) : ∃ x : α, f x < c := by
  by_contra hall
  push Not at hall
  have hle : c ≤ ravg f := by
    rw [← ravg_const (α := α) c]
    exact ravg_mono hall
  linarith

@[category API, AMS 5 11]
private lemma ravg_cauchy_schwarz {α : Type*} [Fintype α] (f g : α → ℝ) :
    (ravg (fun x => f x * g x)) ^ 2 ≤ ravg (fun x => (f x) ^ 2) * ravg (fun x => (g x) ^ 2) := by
  unfold ravg
  rw [mul_pow, show ((Fintype.card α : ℝ)⁻¹ * ∑ x, f x ^ 2) *
      ((Fintype.card α : ℝ)⁻¹ * ∑ x, g x ^ 2) =
      ((Fintype.card α : ℝ)⁻¹) ^ 2 * ((∑ x, f x ^ 2) * (∑ x, g x ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (sq_nonneg _)

@[category API, AMS 5 11]
private lemma ravg_sq_le_ravg_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (ravg f) ^ 2 ≤ ravg (fun x => (f x) ^ 2) := by
  have h := ravg_cauchy_schwarz f (fun _ => (1 : ℝ))
  simp [ravg_const] at h
  exact h

@[category API, AMS 5 11]
private lemma avg_cauchy_schwarz {α : Type*} [Fintype α] (f g : α → ℂ) :
    ‖avg (fun x => f x * g x)‖ ^ 2 ≤
      ravg (fun x => ‖f x‖ ^ 2) * ravg (fun x => ‖g x‖ ^ 2) := by
  calc ‖avg (fun x => f x * g x)‖ ^ 2
      ≤ (ravg (fun x => ‖f x * g x‖)) ^ 2 := by
        gcongr; exact norm_avg_le _
    _ = (ravg (fun x => ‖f x‖ * ‖g x‖)) ^ 2 := by
        simp_rw [norm_mul]
    _ ≤ ravg (fun x => ‖f x‖ ^ 2) * ravg (fun x => ‖g x‖ ^ 2) :=
        ravg_cauchy_schwarz _ _

@[category API, AMS 5 11]
private lemma norm_avg_sq_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    ‖avg f‖ ^ 2 ≤ ravg (fun x => ‖f x‖ ^ 2) := by
  have h := avg_cauchy_schwarz f (fun _ => (1 : ℂ))
  simp [ravg_const] at h
  exact h

@[category API, AMS 5 11]
private lemma ravg_indicator_le_div {α : Type*} [Fintype α] {f : α → ℝ} {t : ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 < t) :
    ravg (fun x => if t ≤ f x then (1 : ℝ) else 0) ≤ ravg f / t := by
  rw [le_div_iff₀ ht, ← ravg_mul_const]
  apply ravg_mono
  intro x
  split_ifs with hx
  · linarith
  · linarith [hf x]

/-- General rectangular box norm fourth power on a product `A × B` of finite types. -/
private noncomputable def boxNorm4' {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) : ℝ :=
  (avg (fun w : A × A × B × B =>
    g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)) *
    star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2))).re

@[category API, AMS 5 11]
private lemma boxNorm4_eq_boxNorm4' {G : Type*} [Fintype G] (g : G × G → ℂ) :
    boxNorm4 g = boxNorm4' g := by
  unfold boxNorm4 boxNorm4' avg
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.sum_prod_type]
  rw [Complex.mul_re]
  have hcast : ((Fintype.card G * (Fintype.card G * (Fintype.card G * Fintype.card G)) : ℕ) : ℂ)⁻¹ =
      (((Fintype.card G : ℝ) ^ 4)⁻¹ : ℝ) := by
    push_cast; ring_nf
  rw [hcast, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_div]

@[category API, AMS 5 11]
private lemma boxNorm4'_eq_ravg_sq {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) :
    boxNorm4' g = ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) := by
  unfold boxNorm4'
  have hsum : avg (fun w : A × A × B × B =>
      g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)) *
      star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2)) =
      avg (fun p : B × B =>
        (avg (fun a : A => g (a, p.1) * star (g (a, p.2)))) *
        star (avg (fun a : A => g (a, p.1) * star (g (a, p.2))))) := by
    unfold avg
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      star_mul', star_inv₀, star_natCast, star_sum, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b₁
      rw [Finset.sum_comm]
      arg 2; ext a₁
      rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b₁; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b₁; arg 2; ext b₂; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    ring
  rw [hsum, avg_re]
  congr 1; ext p
  rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]

@[category API, AMS 5 11]
private lemma boxNorm4'_nonneg {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) :
    0 ≤ boxNorm4' g := by
  rw [boxNorm4'_eq_ravg_sq]
  exact ravg_nonneg fun _ => sq_nonneg _

@[category API, AMS 5 11]
private lemma boxNorm4'_le_one {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {g : A × B → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) : boxNorm4' g ≤ 1 := by
  rw [boxNorm4'_eq_ravg_sq]
  rw [← ravg_const (α := B × B) (1 : ℝ)]
  apply ravg_mono
  intro p
  have h1 : ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ≤ 1 := by
    calc ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖
        ≤ ravg (fun a : A => ‖g (a, p.1) * star (g (a, p.2))‖) := norm_avg_le _
      _ ≤ ravg (fun _ : A => (1 : ℝ)) := by
          apply ravg_mono; intro a
          rw [norm_mul, norm_star]
          exact mul_le_one₀ (hg _) (norm_nonneg _) (hg _)
      _ = 1 := ravg_const 1
  nlinarith [norm_nonneg (avg (fun a : A => g (a, p.1) * star (g (a, p.2))))]

@[category API, AMS 5 11]
private lemma rect_cs_factor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f₁ : X × Z → ℂ) (f₂ : Y × Z → ℂ) :
    (ravg (fun p : X × Y => ‖avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))‖ ^ 2)) ^ 2 ≤
      boxNorm4' f₁ * boxNorm4' f₂ := by
  have heq : ravg (fun p : X × Y => ‖avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))‖ ^ 2) =
      (avg (fun q : Z × Z =>
        (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
        star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re := by
    have hre_lhs : ravg (fun p : X × Y => ‖avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))‖ ^ 2) =
        (avg (fun p : X × Y =>
          (avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))) *
          star (avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))))).re := by
      rw [avg_re]
      congr 1; ext p
      rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hre_lhs]
    congr 1
    unfold avg
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      star_mul', star_inv₀, star_natCast, star_sum, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext y
      rw [Finset.sum_comm]
      arg 2; ext z₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext z₁
      rw [Finset.sum_comm]
      arg 2; ext z₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext z₁; arg 2; ext z₂; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [heq]
  calc ((avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re) ^ 2
      ≤ ‖avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))‖ ^ 2 := by
        have := Complex.abs_re_le_norm (avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2))))))
        nlinarith [abs_nonneg (avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re,
          sq_abs (avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re]
    _ ≤ ravg (fun q : Z × Z => ‖avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))‖ ^ 2) *
        ravg (fun q : Z × Z => ‖star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2))))‖ ^ 2) :=
        avg_cauchy_schwarz _ _
    _ = boxNorm4' f₁ * boxNorm4' f₂ := by
        simp_rw [norm_star, ← boxNorm4'_eq_ravg_sq]

/-- Lemma 2.1 (Rectangular Cauchy–Schwarz, mixed four-function form). -/
@[category API, AMS 5 11]
private lemma rect_cauchy_schwarz {A₀ A₁ B₀ B₁ : Type*}
    [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁]
    (g₀₀ : A₀ × B₀ → ℂ) (g₀₁ : A₀ × B₁ → ℂ) (g₁₀ : A₁ × B₀ → ℂ) (g₁₁ : A₁ × B₁ → ℂ) :
    ‖avg (fun w : A₀ × A₁ × B₀ × B₁ =>
      g₀₀ (w.1, w.2.2.1) * star (g₀₁ (w.1, w.2.2.2)) *
      star (g₁₀ (w.2.1, w.2.2.1)) * g₁₁ (w.2.1, w.2.2.2))‖ ^ 4 ≤
      boxNorm4' g₀₀ * boxNorm4' g₀₁ * boxNorm4' g₁₀ * boxNorm4' g₁₁ := by
  have h1 : avg (fun w : A₀ × A₁ × B₀ × B₁ =>
      g₀₀ (w.1, w.2.2.1) * star (g₀₁ (w.1, w.2.2.2)) *
      star (g₁₀ (w.2.1, w.2.2.1)) * g₁₁ (w.2.1, w.2.2.2)) =
      avg (fun a : A₀ × A₁ =>
        (avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀)))) *
        (avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))) := by
    unfold avg
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext a₀; arg 2; ext a₁; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun a₁ _ =>
      Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₀ _ => ?_
    ring
  rw [h1]
  have hcs1 := avg_cauchy_schwarz
    (fun a : A₀ × A₁ => avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))))
    (fun a : A₀ × A₁ => avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))
  have hR0 := rect_cs_factor g₀₀ g₁₀
  have hR1 : (ravg (fun a : A₀ × A₁ =>
      ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ ^ 2)) ^ 2 ≤
      boxNorm4' g₀₁ * boxNorm4' g₁₁ := by
    have heq2 : ∀ a : A₀ × A₁,
        ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ =
        ‖avg (fun b₁ : B₁ => g₀₁ (a.1, b₁) * star (g₁₁ (a.2, b₁)))‖ := by
      intro a
      rw [← norm_star, ← avg_star]
      congr 2; ext b₁; simp [mul_comm]
    simp_rw [heq2]
    exact rect_cs_factor g₀₁ g₁₁
  have hsq : (‖avg (fun a : A₀ × A₁ =>
      avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))) *
      avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))‖ ^ 2) ^ 2 ≤
      (ravg (fun a : A₀ × A₁ => ‖avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀)))‖ ^ 2) *
       ravg (fun a : A₀ × A₁ => ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ ^ 2)) ^ 2 := by
    gcongr
  calc ‖avg (fun a : A₀ × A₁ =>
          avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))) *
          avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))‖ ^ 4
      = (‖avg (fun a : A₀ × A₁ =>
          avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))) *
          avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))‖ ^ 2) ^ 2 := by ring
    _ ≤ (ravg (fun a : A₀ × A₁ => ‖avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀)))‖ ^ 2)) ^ 2 *
        (ravg (fun a : A₀ × A₁ => ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ ^ 2)) ^ 2 := by
        rw [← mul_pow]; exact hsq
    _ ≤ (boxNorm4' g₀₀ * boxNorm4' g₁₀) * (boxNorm4' g₀₁ * boxNorm4' g₁₁) :=
        mul_le_mul hR0 hR1 (sq_nonneg _) (mul_nonneg (boxNorm4'_nonneg _) (boxNorm4'_nonneg _))
    _ = boxNorm4' g₀₀ * boxNorm4' g₀₁ * boxNorm4' g₁₀ * boxNorm4' g₁₁ := by ring

/-- Lemma 2.1 (second part): correlation with a rank-1 product is bounded by the box norm. -/
@[category API, AMS 5 11]
private lemma norm_avg_mul_prod_pow_four_le_boxNorm4' {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (g : A × B → ℂ) {u : A → ℂ} {v : B → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1) :
    ‖avg (fun z : A × B => g z * u z.1 * v z.2)‖ ^ 4 ≤ boxNorm4' g := by
  rw [avg_prod]
  have h1 : ‖avg (fun a : A => avg (fun b : B => g (a, b) * u a * v b))‖ ^ 2 ≤
      ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) := by
    have heq : ∀ a : A, avg (fun b : B => g (a, b) * u a * v b) =
        u a * avg (fun b : B => g (a, b) * v b) := by
      intro a; rw [← avg_const_mul]; congr 1; ext b; ring
    simp_rw [heq]
    have hu_sq : ravg (fun a : A => ‖u a‖ ^ 2) ≤ 1 := by
      rw [← ravg_const (α := A) (1 : ℝ)]
      exact ravg_mono fun a => by nlinarith [hu a, norm_nonneg (u a)]
    calc ‖avg (fun a : A => u a * avg (fun b : B => g (a, b) * v b))‖ ^ 2
        ≤ ravg (fun a : A => ‖u a‖ ^ 2) *
          ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) :=
          avg_cauchy_schwarz _ _
      _ ≤ 1 * ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hu_sq (ravg_nonneg fun _ => sq_nonneg _)
      _ = ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) := one_mul _
  have h2 : (ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2)) ^ 2 ≤ boxNorm4' g := by
    have heq : ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) =
        (avg (fun p : B × B => (v p.1 * star (v p.2)) *
          avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re := by
      have hre_lhs : ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) =
          (avg (fun a : A => (avg (fun b : B => g (a, b) * v b)) *
            star (avg (fun b : B => g (a, b) * v b)))).re := by
        rw [avg_re]; congr 1; ext a; rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
      rw [hre_lhs]; congr 1
      unfold avg
      simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
        star_mul', star_inv₀, star_natCast, star_sum,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
        Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [heq, boxNorm4'_eq_ravg_sq]
    have hv_sq : ravg (fun p : B × B => ‖v p.1 * star (v p.2)‖ ^ 2) ≤ 1 := by
      rw [← ravg_const (α := B × B) (1 : ℝ)]
      apply ravg_mono; intro p
      rw [norm_mul, norm_star]
      have hm := mul_le_one₀ (hv p.1) (norm_nonneg _) (hv p.2)
      have h0 : 0 ≤ ‖v p.1‖ * ‖v p.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    calc ((avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re) ^ 2
        ≤ ‖avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))‖ ^ 2 := by
          have := Complex.abs_re_le_norm (avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2)))))
          nlinarith [sq_abs (avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re,
            abs_nonneg (avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re]
      _ ≤ ravg (fun p : B × B => ‖v p.1 * star (v p.2)‖ ^ 2) *
          ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) :=
          avg_cauchy_schwarz _ _
      _ ≤ 1 * ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hv_sq (ravg_nonneg fun _ => sq_nonneg _)
      _ = ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) :=
          one_mul _
  calc ‖avg (fun a : A => avg (fun b : B => g (a, b) * u a * v b))‖ ^ 4
      = (‖avg (fun a : A => avg (fun b : B => g (a, b) * u a * v b))‖ ^ 2) ^ 2 := by ring
    _ ≤ (ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2)) ^ 2 := by gcongr
    _ ≤ boxNorm4' g := h2

/-- Rectangle product $\square g(a_0, a_1, b_0, b_1)$. -/
private noncomputable def rectProd {G : Type*} (g : G × G → ℂ) (w : G × G × G × G) : ℂ :=
  g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)) * star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2)

/-- Simultaneous shift average $I_G F(w) = \mathbb{E}_h F(w + (h,h,h,h))$. -/
private noncomputable def avgShift4 {G : Type*} [AddCommGroup G] [Fintype G]
    (F : G × G × G × G → ℂ) (w : G × G × G × G) : ℂ :=
  avg (fun h : G => F (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))

/-- Directional cube average $\beta(g) = \mathbb{E}_h \|\Delta_{(h,h)} g\|_\square^4$. -/
private noncomputable def cubeAvg {G : Type*} [AddCommGroup G] [Fintype G] (g : G × G → ℂ) : ℝ :=
  ravg (fun h : G => boxNorm4 (multiplicativeDerivative (h, h) g))

/-- Rectangle identity (3): $\beta(g) = \mathbb{E}_w |I_G (\square g)(w)|^2$. -/
@[category API, AMS 5 11]
private lemma cubeAvg_eq_ravg_avgShift4_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G × G → ℂ) :
    cubeAvg g = ravg (fun w : G × G × G × G => ‖avgShift4 (rectProd g) w‖ ^ 2) := by
  unfold cubeAvg
  simp_rw [boxNorm4_eq_boxNorm4', boxNorm4']
  have h1 : avg (fun h : G => avg (fun w : G × G × G × G =>
      rectProd (multiplicativeDerivative (h, h) g) w)) =
      avg (fun w : G × G × G × G =>
        rectProd g w * star (avgShift4 (rectProd g) w)) := by
    rw [avg_comm]
    congr 1; ext w
    unfold avgShift4
    rw [← avg_star, ← avg_const_mul]
    congr 1; ext h
    simp only [rectProd, multiplicativeDerivative, Prod.mk_add_mk, star_mul', star_star]
    ring
  have h2 : avg (fun w : G × G × G × G => rectProd g w * star (avgShift4 (rectProd g) w)) =
      avg (fun w : G × G × G × G =>
        avgShift4 (rectProd g) w * star (avgShift4 (rectProd g) w)) := by
    have hinv : ∀ k : G, avg (fun w : G × G × G × G =>
        rectProd g w * star (avgShift4 (rectProd g) w)) =
        avg (fun w : G × G × G × G =>
          rectProd g (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k) *
          star (avgShift4 (rectProd g) w)) := by
      intro k
      let e : (G × G × G × G) ≃ (G × G × G × G) :=
        { toFun := fun w => (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k)
          invFun := fun w => (w.1 - k, w.2.1 - k, w.2.2.1 - k, w.2.2.2 - k)
          left_inv := fun w => by ext <;> simp
          right_inv := fun w => by ext <;> simp }
      rw [← avg_equiv e]
      congr 1; ext w
      congr 2
      unfold avgShift4
      have hsh : avg (fun h : G => rectProd g (w.1 + k + h, w.2.1 + k + h, w.2.2.1 + k + h, w.2.2.2 + k + h)) =
          avg (fun h : G => rectProd g (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) := by
        rw [← avg_add_right k (fun h => rectProd g (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))]
        congr 1; ext h; congr 1
        exact Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl)))
      exact hsh
    have hne : Nonempty G := ⟨0⟩
    calc avg (fun w : G × G × G × G => rectProd g w * star (avgShift4 (rectProd g) w))
        = avg (fun k : G => avg (fun w : G × G × G × G =>
            rectProd g w * star (avgShift4 (rectProd g) w))) := (avg_const _).symm
      _ = avg (fun k : G => avg (fun w : G × G × G × G =>
            rectProd g (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k) *
            star (avgShift4 (rectProd g) w))) := by congr 1; ext k; exact hinv k
      _ = avg (fun w : G × G × G × G =>
            avg (fun k : G => rectProd g (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k) *
            star (avgShift4 (rectProd g) w))) := avg_comm _
      _ = avg (fun w : G × G × G × G =>
            avgShift4 (rectProd g) w * star (avgShift4 (rectProd g) w)) := by
          congr 1; ext w; rw [avg_mul_const]; rfl
  have hlhs : ravg (fun h : G =>
      (avg (fun w : G × G × G × G =>
        multiplicativeDerivative (h, h) g (w.1, w.2.2.1) *
        star (multiplicativeDerivative (h, h) g (w.1, w.2.2.2)) *
        star (multiplicativeDerivative (h, h) g (w.2.1, w.2.2.1)) *
        multiplicativeDerivative (h, h) g (w.2.1, w.2.2.2))).re) =
      (avg (fun h : G =>
        avg (fun w : G × G × G × G => rectProd (multiplicativeDerivative (h, h) g) w))).re := by
    rw [avg_re]; rfl
  rw [hlhs, h1, h2, avg_re]
  congr 1; ext w
  rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]

/-- Lemma 2.2 (Sampling a Hilbert-space average) for finite-dimensional vector fields. -/
@[category API, AMS 5 11]
private lemma hilbert_sample {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι]
    (X : Ω → ι → ℂ) (hX : ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1)
    {q : ℕ} (hq : 0 < q) :
    ∃ s : Fin q → Ω,
      ravg (fun i : ι =>
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q : ℝ)⁻¹ := by
  let Y : Ω → ι → ℂ := fun ω i => X ω i - avg (fun ω' => X ω' i)
  have hY0 : ∀ i : ι, avg (fun ω => Y ω i) = 0 := by
    intro i; simp [Y, avg_sub, avg_const]
  have hYnorm : ravg (fun ω => ravg (fun i => ‖Y ω i‖ ^ 2)) ≤ 1 := by
    have h1 : ∀ i : ι, ravg (fun ω => ‖Y ω i‖ ^ 2) =
        ravg (fun ω => ‖X ω i‖ ^ 2) - ‖avg (fun ω => X ω i)‖ ^ 2 := by
      intro i
      have hre : ∀ ω : Ω, ‖Y ω i‖ ^ 2 =
          ‖X ω i‖ ^ 2 - 2 * (X ω i * star (avg (fun ω' => X ω' i))).re +
          ‖avg (fun ω' => X ω' i)‖ ^ 2 := by
        intro ω
        have hsub : ‖X ω i - avg (fun ω' => X ω' i)‖ ^ 2 =
            (X ω i - avg (fun ω' => X ω' i)).re ^ 2 +
            (X ω i - avg (fun ω' => X ω' i)).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hx : ‖X ω i‖ ^ 2 = (X ω i).re ^ 2 + (X ω i).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have ha : ‖avg (fun ω' => X ω' i)‖ ^ 2 =
            (avg (fun ω' => X ω' i)).re ^ 2 + (avg (fun ω' => X ω' i)).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hmul : (X ω i * star (avg (fun ω' => X ω' i))).re =
            (X ω i).re * (avg (fun ω' => X ω' i)).re +
            (X ω i).im * (avg (fun ω' => X ω' i)).im := by
          simp [Complex.mul_re]
        dsimp only [Y]
        rw [hsub, hx, ha, hmul, Complex.sub_re, Complex.sub_im]
        ring
      simp_rw [hre, ravg_add, ravg_sub, ravg_const_mul, ravg_const, ← avg_re, avg_mul_const]
      rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
      ring
    rw [ravg_comm]
    calc ravg (fun i => ravg (fun ω => ‖Y ω i‖ ^ 2))
        = ravg (fun i => ravg (fun ω => ‖X ω i‖ ^ 2) - ‖avg (fun ω => X ω i)‖ ^ 2) := by
          congr 1; ext i; exact h1 i
      _ ≤ ravg (fun i => ravg (fun ω => ‖X ω i‖ ^ 2)) :=
          ravg_mono fun i => by linarith [sq_nonneg ‖avg (fun ω => X ω i)‖]
      _ = ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) := ravg_comm _
      _ ≤ 1 := hX
  have havg_sample : ravg (fun s : Fin q → Ω =>
      ravg (fun i : ι => ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2)) =
      (q : ℝ)⁻¹ * ravg (fun ω => ravg (fun i => ‖Y ω i‖ ^ 2)) := by
    rw [ravg_comm]
    have hpt : ∀ i : ι,
        ravg (fun s : Fin q → Ω => ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2) =
        (q : ℝ)⁻¹ * ravg (fun ω => ‖Y ω i‖ ^ 2) := by
      intro i
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hexp : ∀ s : Fin q → Ω,
          ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2 =
          ((q : ℝ)⁻¹ ^ 2) * (∑ j₁ : Fin q, ∑ j₂ : Fin q, Y (s j₁) i * star (Y (s j₂) i)).re := by
        intro s
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
        congr 1
        have hsq : ‖∑ j : Fin q, Y (s j) i‖ ^ 2 =
            ((∑ j : Fin q, Y (s j) i) * star (∑ j : Fin q, Y (s j) i)).re := by
          rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
        rw [hsq, star_sum, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun j₁ _ => ?_; rw [Finset.mul_sum]
      simp_rw [hexp, ravg_const_mul, ← avg_re]
      have hsum_avg : avg (fun s : Fin q → Ω => ∑ j₁ : Fin q, ∑ j₂ : Fin q, Y (s j₁) i * star (Y (s j₂) i)) =
          ∑ j₁ : Fin q, ∑ j₂ : Fin q, avg (fun s : Fin q → Ω => Y (s j₁) i * star (Y (s j₂) i)) := by
        simp [avg, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
      rw [hsum_avg]
      have hterm : ∀ j₁ j₂ : Fin q,
          avg (fun s : Fin q → Ω => Y (s j₁) i * star (Y (s j₂) i)) =
          if j₁ = j₂ then (ravg (fun ω => ‖Y ω i‖ ^ 2) : ℂ) else 0 := by
        intro j₁ j₂
        by_cases hj : j₁ = j₂
        · subst hj
          simp only [↓reduceIte]
          let e : (Fin q → Ω) ≃ Ω × ({j : Fin q // j ≠ j₁} → Ω) :=
            { toFun := fun s => (s j₁, fun j => s j.1)
              invFun := fun p j => if h : j = j₁ then p.1 else p.2 ⟨j, h⟩
              left_inv := fun s => by ext j; dsimp; split_ifs with h <;> simp [h]
              right_inv := fun p => by
                rcases p with ⟨a, f⟩
                apply Prod.ext
                · simp
                · ext ⟨j, hj⟩; simp [hj] }
          rw [← avg_equiv e.symm]
          have hsimp : ∀ p : Ω × ({j : Fin q // j ≠ j₁} → Ω),
              Y (e.symm p j₁) i * star (Y (e.symm p j₁) i) = ((‖Y p.1 i‖ ^ 2 : ℝ) : ℂ) := by
            intro p
            have hp : e.symm p j₁ = p.1 := by simp [e]
            rw [hp, mul_star_self_eq_norm_sq]
          simp_rw [hsimp]
          rw [avg_prod]
          simp_rw [avg_const]
          simp [avg, ravg]
        · simp only [hj, ↓reduceIte]
          let e : (Fin q → Ω) ≃ Ω × Ω × ({j : Fin q // j ≠ j₁ ∧ j ≠ j₂} → Ω) :=
            { toFun := fun s => (s j₁, s j₂, fun j => s j.1)
              invFun := fun p j =>
                if h1 : j = j₁ then p.1
                else if h2 : j = j₂ then p.2.1
                else p.2.2 ⟨j, h1, h2⟩
              left_inv := fun s => by ext j; dsimp; split_ifs <;> simp_all
              right_inv := fun p => by
                rcases p with ⟨a, b, f⟩
                apply Prod.ext
                · simp
                · apply Prod.ext
                  · simp [Ne.symm hj]
                  · ext ⟨j, h1, h2⟩; simp [h1, h2] }
          rw [← avg_equiv e.symm]
          have hsimp : ∀ p : Ω × Ω × ({j : Fin q // j ≠ j₁ ∧ j ≠ j₂} → Ω),
              Y (e.symm p j₁) i * star (Y (e.symm p j₂) i) = Y p.1 i * star (Y p.2.1 i) := by
            intro p; simp [e, Ne.symm hj]
          simp_rw [hsimp]
          rw [avg_prod]
          have hinner : ∀ a : Ω, avg (fun b : Ω × ({j : Fin q // j ≠ j₁ ∧ j ≠ j₂} → Ω) =>
              Y a i * star (Y b.1 i)) = 0 := by
            intro a
            rw [avg_prod]
            simp_rw [avg_const]
            rw [avg_const_mul, avg_star, hY0 i, star_zero, mul_zero]
          simp_rw [hinner]
          exact avg_const 0
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp
    simp_rw [hpt]
    rw [ravg_const_mul, ravg_comm]
  have hle : ravg (fun s : Fin q → Ω =>
      ravg (fun i : ι => ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2)) ≤ (q : ℝ)⁻¹ := by
    rw [havg_sample]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) hYnorm
  obtain ⟨s, hs⟩ := exists_of_ravg_le hle
  refine ⟨s, ?_⟩
  have heq : ∀ i : ι,
      (q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i =
      (q : ℂ)⁻¹ * ∑ j : Fin q, X (s j) i - avg (fun ω => X ω i) := by
    intro i
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    congr 1; field_simp
  simp_rw [heq] at hs
  exact hs

/-- An `L`-step function on `G × G` is constant on a product of two partitions of size at most `L`. -/
private def IsStep {G α : Type*} (L : ℕ) (h : G × G → α) : Prop :=
  ∃ (p q : G → Fin L) (tbl : Fin L → Fin L → α), ∀ a b, h (a, b) = tbl (p a) (q b)

@[category API, AMS 5 11]
private lemma isStep_mono {G α : Type*} [Nonempty G] {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {h : G × G → α}
    (hs : IsStep L₁ h) : IsStep L₂ h := by
  rcases hs with ⟨p, q, tbl, htbl⟩
  have hpos : 0 < L₁ := Fin.pos (p (Classical.arbitrary G))
  let zero : Fin L₁ := ⟨0, hpos⟩
  refine ⟨fun a => Fin.castLE hL (p a), fun b => Fin.castLE hL (q b),
    fun i j => tbl (if hi : i.1 < L₁ then ⟨i.1, hi⟩ else zero)
                   (if hj : j.1 < L₁ then ⟨j.1, hj⟩ else zero), ?_⟩
  intro a b
  simp [htbl a b]

@[category API, AMS 5 11]
private lemma isStep_translate {G α : Type*} [AddCommGroup G] {L : ℕ} {h : G × G → α}
    (hs : IsStep L h) (t : G) :
    IsStep L (fun z => h (z.1 + t, z.2 + t)) := by
  rcases hs with ⟨p, q, tbl, htbl⟩
  exact ⟨fun a => p (a + t), fun b => q (b + t), tbl, fun a b => htbl (a + t) (b + t)⟩

@[category API, AMS 5 11]
private lemma isStep_map {G α β : Type*} {L : ℕ} {h : G × G → α}
    (hs : IsStep L h) (φ : α → β) : IsStep L (fun z => φ (h z)) := by
  rcases hs with ⟨p, q, tbl, htbl⟩
  exact ⟨p, q, fun i j => φ (tbl i j), fun a b => by dsimp only; rw [htbl a b]⟩

@[category API, AMS 5 11]
private lemma isStep_pair {G α β : Type*} {L₁ L₂ : ℕ} {h₁ : G × G → α} {h₂ : G × G → β}
    (hs₁ : IsStep L₁ h₁) (hs₂ : IsStep L₂ h₂) :
    IsStep (L₁ * L₂) (fun z => (h₁ z, h₂ z)) := by
  rcases hs₁ with ⟨p₁, q₁, tbl₁, htbl₁⟩
  rcases hs₂ with ⟨p₂, q₂, tbl₂, htbl₂⟩
  let e : Fin L₁ × Fin L₂ ≃ Fin (L₁ * L₂) := finProdFinEquiv
  refine ⟨fun a => e (p₁ a, p₂ a), fun b => e (q₁ b, q₂ b),
    fun i j => (tbl₁ (e.symm i).1 (e.symm j).1, tbl₂ (e.symm i).2 (e.symm j).2), ?_⟩
  intro a b
  simp [htbl₁ a b, htbl₂ a b]

/-- Rounding a complex number in the closed unit disk to a finite grid of `(2M+1)^2` points
with error at most `4 / M`. -/
private noncomputable def roundDisk (M : ℕ) (z : ℂ) : ℂ :=
  let clamp : ℝ → ℤ := fun x => max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋)
  let w : ℂ := ⟨(clamp z.re : ℝ) / (M : ℝ), (clamp z.im : ℝ) / (M : ℝ)⟩
  if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ)

@[category API, AMS 5 11]
private lemma norm_roundDisk_le_one (M : ℕ) (z : ℂ) : ‖roundDisk M z‖ ≤ 1 := by
  let clamp : ℝ → ℤ := fun x => max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋)
  let w : ℂ := ⟨(clamp z.re : ℝ) / (M : ℝ), (clamp z.im : ℝ) / (M : ℝ)⟩
  change ‖if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ)‖ ≤ 1
  split_ifs with hw
  · exact hw
  · have hpos : (0 : ℝ) < ‖w‖ := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

@[category API, AMS 5 11]
private lemma norm_sub_roundDisk_le {M : ℕ} (hM : 0 < M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z - roundDisk M z‖ ≤ 4 / (M : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hinv_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  let clamp : ℝ → ℤ := fun x => max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋)
  let w : ℂ := ⟨(clamp z.re : ℝ) / (M : ℝ), (clamp z.im : ℝ) / (M : ℝ)⟩
  have hcoord : ∀ x : ℝ, |x| ≤ 1 → |x - (clamp x : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
    intro x hx
    have hx1 : -1 ≤ x := neg_le_of_abs_le hx
    have hx2 : x ≤ 1 := le_of_abs_le hx
    have hfl : (⌊x * (M : ℝ)⌋ : ℝ) ≤ x * (M : ℝ) := Int.floor_le _
    have hfl2 : x * (M : ℝ) - 1 < (⌊x * (M : ℝ)⌋ : ℝ) := by linarith [Int.lt_floor_add_one (x * (M : ℝ))]
    have hlb : -(M : ℤ) ≤ ⌊x * (M : ℝ)⌋ := by
      rw [Int.le_floor]; push_cast; nlinarith
    have hub : ⌊x * (M : ℝ)⌋ ≤ (M : ℤ) := by
      have : (⌊x * (M : ℝ)⌋ : ℝ) ≤ (M : ℝ) := by nlinarith
      exact_mod_cast this
    have hcl : clamp x = ⌊x * (M : ℝ)⌋ := by
      simp [clamp, min_eq_right hub, max_eq_right hlb]
    rw [hcl, abs_le]
    have h1 : (⌊x * (M : ℝ)⌋ : ℝ) / (M : ℝ) ≤ x := (div_le_iff₀ hMR).mpr hfl
    have h2 : x - 1 / (M : ℝ) ≤ (⌊x * (M : ℝ)⌋ : ℝ) / (M : ℝ) := by
      have : (x * (M : ℝ) - 1) / (M : ℝ) ≤ (⌊x * (M : ℝ)⌋ : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right hfl2.le hMR.le
      have hrew : (x * (M : ℝ) - 1) / (M : ℝ) = x - 1 / (M : ℝ) := by
        rw [sub_div, mul_div_cancel_right₀ _ hMR.ne']
      linarith
    constructor <;> linarith
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
  have him : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
  have hzw : ‖z - w‖ ≤ 2 / (M : ℝ) := by
    have h1 : ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im (z - w)
    have hr := hcoord z.re hre
    have hi := hcoord z.im him
    have hre_eq : (z - w).re = z.re - (clamp z.re : ℝ) / (M : ℝ) := rfl
    have him_eq : (z - w).im = z.im - (clamp z.im : ℝ) / (M : ℝ) := rfl
    rw [hre_eq, him_eq] at h1
    have h2m : 1 / (M : ℝ) + 1 / (M : ℝ) = 2 / (M : ℝ) := by ring
    linarith
  have h2le4 : 2 / (M : ℝ) ≤ 4 / (M : ℝ) := by
    have : 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
    have : 4 / (M : ℝ) = 4 * (1 / (M : ℝ)) := by ring
    linarith
  change ‖z - (if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ))‖ ≤ 4 / (M : ℝ)
  split_ifs with hw
  · linarith
  · have hwpos : (0 : ℝ) < ‖w‖ := by linarith
    have hww : ‖w - w / (‖w‖ : ℂ)‖ ≤ ‖w‖ - 1 := by
      have heq : w - w / (‖w‖ : ℂ) = (((‖w‖ - 1) / ‖w‖ : ℝ) : ℂ) * w := by
        have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwpos.ne'
        push_cast; field_simp
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hwpos.le),
        div_mul_cancel₀ _ hwpos.ne']
    have hw_le : ‖w‖ - 1 ≤ ‖z - w‖ := by
      have : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
      rw [norm_sub_rev] at this
      linarith
    have h4m : 2 * (2 / (M : ℝ)) = 4 / (M : ℝ) := by ring
    calc ‖z - w / (‖w‖ : ℂ)‖
        = ‖(z - w) + (w - w / (‖w‖ : ℂ))‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - w / (‖w‖ : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖z - w‖ + (‖w‖ - 1) := by linarith
      _ ≤ 2 * ‖z - w‖ := by linarith
      _ ≤ 4 / (M : ℝ) := by linarith

private noncomputable def roundDiskIdx (M : ℕ) (z : ℂ) : Fin ((2 * M + 1) * (2 * M + 1)) :=
  let clampNat : ℝ → Fin (2 * M + 1) := fun x =>
    let k : ℤ := max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) + (M : ℤ)
    ⟨k.toNat, by
      have h1 : -(M : ℤ) ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) := le_max_left _ _
      have h2 : min (M : ℤ) ⌊x * (M : ℝ)⌋ ≤ (M : ℤ) := min_le_left _ _
      have h3 : max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) ≤ (M : ℤ) :=
        max_le (by omega) h2
      have hk0 : 0 ≤ k := by dsimp only [k]; omega
      have hk1 : k ≤ 2 * (M : ℤ) := by dsimp only [k]; omega
      omega⟩
  finProdFinEquiv (clampNat z.re, clampNat z.im)

/-- Lemma 2.3 (Approximating product averages by step functions). -/
@[category API, AMS 5 11]
private lemma approx_prod_avg {G Ω : Type*} [Fintype G] [Nonempty G] [Fintype Ω] [Nonempty Ω]
    (u v : Ω → G → ℂ) (hu : ∀ ω a, ‖u ω a‖ ≤ 1) (hv : ∀ ω b, ‖v ω b‖ ≤ 1)
    {e : ℝ} (he : 0 < e) :
    let q := Nat.ceil (4 / e ^ 2)
    let M := Nat.ceil (32 / e)
    let L := ((2 * M + 1) * (2 * M + 1)) ^ q
    ∃ he_fn : G × G → ℂ, (∀ z, ‖he_fn z‖ ≤ 1) ∧ IsStep L he_fn ∧
      ravg (fun z : G × G => ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ^ 2) ≤ e ^ 2 := by
  intro q M L
  have hq_pos : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hqR : 4 / e ^ 2 ≤ (q : ℝ) := Nat.le_ceil _
  have hMR : 32 / e ≤ (M : ℝ) := Nat.le_ceil _
  have hX : ravg (fun ω : Ω => ravg (fun z : G × G => ‖u ω z.1 * v ω z.2‖ ^ 2)) ≤ 1 := by
    rw [← ravg_const (α := Ω) (1 : ℝ)]
    apply ravg_mono; intro ω
    rw [← ravg_const (α := G × G) (1 : ℝ)]
    apply ravg_mono; intro z
    rw [norm_mul]
    have h1 := mul_le_one₀ (hu ω z.1) (norm_nonneg _) (hv ω z.2)
    have h0 : 0 ≤ ‖u ω z.1‖ * ‖v ω z.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  obtain ⟨s, hs⟩ := hilbert_sample (fun ω (z : G × G) => u ω z.1 * v ω z.2) hX hq_pos
  let he_fn : G × G → ℂ := fun z =>
    (q : ℂ)⁻¹ * ∑ j : Fin q, roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)
  refine ⟨he_fn, ?_, ?_, ?_⟩
  · intro z
    have hqC : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    calc ‖he_fn z‖
        = (q : ℝ)⁻¹ * ‖∑ j : Fin q, roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)‖ := by
          simp [he_fn, norm_inv]
      _ ≤ (q : ℝ)⁻¹ * ∑ j : Fin q, ‖roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (q : ℝ)⁻¹ * ∑ _j : Fin q, (1 : ℝ) := by
          gcongr with j
          rw [norm_mul]
          exact mul_le_one₀ (norm_roundDisk_le_one M _) (norm_nonneg _) (norm_roundDisk_le_one M _)
      _ = 1 := by simp [hqC.ne']
  · let B := (2 * M + 1) * (2 * M + 1)
    let eFin : (Fin q → Fin B) ≃ Fin L :=
      (Fintype.equivFinOfCardEq (by simp [L, B]))
    let p : G → Fin L := fun a => eFin (fun j => roundDiskIdx M (u (s j) a))
    let qf : G → Fin L := fun b => eFin (fun j => roundDiskIdx M (v (s j) b))
    let decode : Fin B → ℂ := fun idx =>
      let pair := finProdFinEquiv.symm idx
      let re_i : ℤ := (pair.1.1 : ℤ) - (M : ℤ)
      let im_i : ℤ := (pair.2.1 : ℤ) - (M : ℤ)
      let w : ℂ := ⟨(re_i : ℝ) / (M : ℝ), (im_i : ℝ) / (M : ℝ)⟩
      if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ)
    have hdec : ∀ z : ℂ, decode (roundDiskIdx M z) = roundDisk M z := by
      intro z
      simp only [decode, roundDiskIdx, Equiv.symm_apply_apply, roundDisk]
      have hre_k : ((max (-(M : ℤ)) (min (M : ℤ) ⌊z.re * (M : ℝ)⌋) + (M : ℤ)).toNat : ℤ) - (M : ℤ) =
          max (-(M : ℤ)) (min (M : ℤ) ⌊z.re * (M : ℝ)⌋) := by
        have h0 : 0 ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊z.re * (M : ℝ)⌋) + (M : ℤ) := by omega
        omega
      have him_k : ((max (-(M : ℤ)) (min (M : ℤ) ⌊z.im * (M : ℝ)⌋) + (M : ℤ)).toNat : ℤ) - (M : ℤ) =
          max (-(M : ℤ)) (min (M : ℤ) ⌊z.im * (M : ℝ)⌋) := by
        have h0 : 0 ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊z.im * (M : ℝ)⌋) + (M : ℤ) := by omega
        omega
      simp only [hre_k, him_k]
    refine ⟨p, qf, fun i j => (q : ℂ)⁻¹ * ∑ k : Fin q, decode (eFin.symm i k) * decode (eFin.symm j k), ?_⟩
    intro a b
    simp only [he_fn, p, qf, Equiv.symm_apply_apply, hdec]
  · have hq_inv : (q : ℝ)⁻¹ ≤ e ^ 2 / 4 := by
      rw [inv_le_comm₀ (Nat.cast_pos.mpr hq_pos) (by positivity)]
      have hinv : (e ^ 2 / 4)⁻¹ = 4 / e ^ 2 := by field_simp
      linarith
    have hround_err : ∀ z : G × G,
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z‖ ≤ e / 4 := by
      intro z
      have hqR' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hsub : (q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z =
          (q : ℂ)⁻¹ * ∑ j : Fin q,
            (u (s j) z.1 * v (s j) z.2 - roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)) := by
        simp [he_fn, Finset.sum_sub_distrib, mul_sub]
      rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
      calc (q : ℝ)⁻¹ * ‖∑ j : Fin q, (u (s j) z.1 * v (s j) z.2 -
              roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2))‖
          ≤ (q : ℝ)⁻¹ * ∑ j : Fin q, ‖u (s j) z.1 * v (s j) z.2 -
              roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (q : ℝ)⁻¹ * ∑ _j : Fin q, (e / 4) := by
            gcongr with j
            have htel : u (s j) z.1 * v (s j) z.2 -
                roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2) =
                (u (s j) z.1 - roundDisk M (u (s j) z.1)) * v (s j) z.2 +
                roundDisk M (u (s j) z.1) * (v (s j) z.2 - roundDisk M (v (s j) z.2)) := by ring
            rw [htel]
            have h4M : 4 / (M : ℝ) ≤ e / 8 := by
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr hM_pos) (by positivity)]
              have : 32 ≤ (M : ℝ) * e := (div_le_iff₀ he).mp hMR
              linarith
            calc ‖(u (s j) z.1 - roundDisk M (u (s j) z.1)) * v (s j) z.2 +
                    roundDisk M (u (s j) z.1) * (v (s j) z.2 - roundDisk M (v (s j) z.2))‖
                ≤ ‖u (s j) z.1 - roundDisk M (u (s j) z.1)‖ * ‖v (s j) z.2‖ +
                  ‖roundDisk M (u (s j) z.1)‖ * ‖v (s j) z.2 - roundDisk M (v (s j) z.2)‖ := by
                  simpa [norm_mul] using norm_add_le
                    ((u (s j) z.1 - roundDisk M (u (s j) z.1)) * v (s j) z.2)
                    (roundDisk M (u (s j) z.1) * (v (s j) z.2 - roundDisk M (v (s j) z.2)))
              _ ≤ (4 / (M : ℝ)) * 1 + 1 * (4 / (M : ℝ)) := by
                  gcongr
                  · exact norm_sub_roundDisk_le hM_pos (hu _ _)
                  · exact hv _ _
                  · exact norm_roundDisk_le_one M _
                  · exact norm_sub_roundDisk_le hM_pos (hv _ _)
              _ ≤ e / 4 := by linarith
        _ = e / 4 := by simp [hqR'.ne']
    have hpt : ∀ z : G × G,
        ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ^ 2 ≤
        2 * ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
             avg (fun ω => u ω z.1 * v ω z.2)‖ ^ 2 +
        2 * (e / 4) ^ 2 := by
      intro z
      have htri : ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ≤
          ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
            avg (fun ω => u ω z.1 * v ω z.2)‖ +
          ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z‖ := by
        calc ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖
            = ‖(avg (fun ω => u ω z.1 * v ω z.2) -
                (q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2)) +
               ((q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z)‖ := by ring_nf
          _ ≤ ‖avg (fun ω => u ω z.1 * v ω z.2) -
                (q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2)‖ +
              ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev]
      have h1 := hround_err z
      nlinarith [sq_nonneg (‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
          avg (fun ω => u ω z.1 * v ω z.2)‖ - e / 4),
        norm_nonneg (avg (fun ω => u ω z.1 * v ω z.2) - he_fn z),
        norm_nonneg ((q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
          avg (fun ω => u ω z.1 * v ω z.2))]
    calc ravg (fun z : G × G => ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ^ 2)
        ≤ ravg (fun z : G × G =>
            2 * ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
                 avg (fun ω => u ω z.1 * v ω z.2)‖ ^ 2 +
            2 * (e / 4) ^ 2) := ravg_mono hpt
      _ = 2 * ravg (fun z : G × G =>
            ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
             avg (fun ω => u ω z.1 * v ω z.2)‖ ^ 2) + 2 * (e / 4) ^ 2 := by
          rw [ravg_add, ravg_const_mul, ravg_const]
      _ ≤ 2 * (q : ℝ)⁻¹ + 2 * (e / 4) ^ 2 := by linarith
      _ ≤ 2 * (e ^ 2 / 4) + 2 * (e / 4) ^ 2 := by linarith
      _ ≤ e ^ 2 := by nlinarith

end BasicAverages

/-! ### Section 2: Hermitian Matrix Toolbox

Frobenius norm, Euclidean operator norm, Hermitian trace norm, HS-Lipschitz functional calculus,
Powers–Størmer and unitary factor alignment (Appendix C), Weyl's inequality, and rank-1
eigenprojection perturbation (Lemma 5.2). -/

section HermitianMatrixToolbox

open Matrix
open scoped ComplexOrder

/-- Squared Frobenius (Hilbert–Schmidt) norm $\sum_{i,j} |A_{ij}|^2$. -/
private noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

/-- Frobenius norm $\|A\|_F = \sqrt{\|A\|_F^2}$. -/
private noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobSq A)

@[category API, AMS 5 11]
private lemma frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[category API, AMS 5 11]
private lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

@[category API, AMS 5 11]
private lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

@[category API, AMS 5 11]
private lemma frobSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobSq (0 : Matrix m n ℂ) = 0 := by
  simp [frobSq]

@[category API, AMS 5 11]
private lemma frobSq_eq_trace_re {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobSq A = (Aᴴ * A).trace.re := by
  unfold frobSq
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]

@[category API, AMS 5 11]
private lemma frobSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobSq Aᴴ = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

@[category API, AMS 5 11]
private lemma frobSq_eq_trace_mul_conjTranspose_re {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : frobSq A = (A * Aᴴ).trace.re := by
  rw [← frobSq_conjTranspose A, frobSq_eq_trace_re, conjTranspose_conjTranspose]

@[category API, AMS 5 11]
private lemma frobSq_mul_unitary_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    frobSq ((U : Matrix m m ℂ) * A) = frobSq A := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U : Matrix m m ℂ)ᴴ, ← star_eq_conjTranspose, Unitary.coe_star_mul_self,
    Matrix.one_mul]

@[category API, AMS 5 11]
private lemma frobSq_mul_unitary_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    frobSq (A * (U : Matrix n n ℂ)) = frobSq A := by
  rw [← frobSq_conjTranspose, conjTranspose_mul]
  have h : (U : Matrix n n ℂ)ᴴ = ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    simp [star_eq_conjTranspose]
  rw [h, frobSq_mul_unitary_left, frobSq_conjTranspose]

@[category API, AMS 5 11]
private lemma frobSq_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    frobSq ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) = frobSq A := by
  have h : (U : Matrix n n ℂ)ᴴ = ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    simp [star_eq_conjTranspose]
  rw [h, frobSq_mul_unitary_right, frobSq_mul_unitary_left]

@[category API, AMS 5 11]
private lemma frobSq_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    frobSq (Matrix.diagonal d) = ∑ i : n, ‖d i‖ ^ 2 := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[category API, AMS 5 11]
private lemma frobSq_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    frobSq A = ∑ i : n, (hA.eigenvalues i) ^ 2 := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have hstar : (star hA.eigenvectorUnitary : Matrix n n ℂ) = (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    rfl
  rw [hstar, frobSq_conj_unitary, frobSq_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq_abs]

@[category API, AMS 5 11]
private lemma frobSq_sub_expand {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobSq (A - B) = frobSq A + frobSq B - 2 * (Aᴴ * B).trace.re := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re, frobSq_eq_trace_re]
  have h1 : (A - B)ᴴ * (A - B) = Aᴴ * A + Bᴴ * B - Aᴴ * B - Bᴴ * A := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h1, trace_sub, trace_sub, trace_add, Complex.sub_re, Complex.sub_re, Complex.add_re]
  have hsym : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
    have : (Bᴴ * A)ᴴ = Aᴴ * B := by simp [conjTranspose_mul]
    rw [← this, trace_conjTranspose, Complex.star_def, Complex.conj_re]
  linarith

@[category API, AMS 5 11]
private lemma norm_trace_mul_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : ‖(Aᴴ * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have hsq : ‖(Aᴴ * B).trace‖ ^ 2 ≤ frobSq A * frobSq B := by
    have htr : (Aᴴ * B).trace = ∑ p : m × n, star (A p.1 p.2) * B p.1 p.2 := by
      rw [Matrix.trace, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [htr]
    calc ‖∑ p : m × n, star (A p.1 p.2) * B p.1 p.2‖ ^ 2
        ≤ (∑ p : m × n, ‖star (A p.1 p.2) * B p.1 p.2‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ = (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
      _ ≤ (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) * (∑ p : m × n, ‖B p.1 p.2‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = frobSq A * frobSq B := by
          simp only [frobSq, Fintype.sum_prod_type]
  have hnn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow, frobNorm_sq, frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

@[category API, AMS 5 11]
private lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hexp : frobSq (A + B) = frobSq A + frobSq B + 2 * (Aᴴ * B).trace.re := by
      have := frobSq_sub_expand A (-B)
      simp only [sub_neg_eq_add, Matrix.mul_neg, trace_neg, Complex.neg_re,
        frobSq, Matrix.neg_apply, norm_neg] at this ⊢
      linarith
    have hcs : (Aᴴ * B).trace.re ≤ frobNorm A * frobNorm B :=
      (Complex.re_le_norm _).trans (norm_trace_mul_le_frobNorm A B)
    rw [hexp, add_sq, frobNorm_sq, frobNorm_sq]
    linarith
  rw [frobNorm, ← Real.sqrt_sq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))]
  exact Real.sqrt_le_sqrt hsq

@[category API, AMS 5 11]
private lemma frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm (-A) = frobNorm A := by
  simp [frobNorm, frobSq]

@[category API, AMS 5 11]
private lemma frobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg, ← frobNorm_neg B]
  exact frobNorm_add_le A (-B)

@[category API, AMS 5 11]
private lemma frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  unfold frobNorm frobSq
  have : (∑ i : m, ∑ j : n, ‖(c • A) i j‖ ^ 2) = ‖c‖ ^ 2 * ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

@[category API, AMS 5 11]
private lemma norm_entry_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ frobNorm A := by
  have h1 : ‖A i j‖ ^ 2 ≤ frobSq A := by
    calc ‖A i j‖ ^ 2 ≤ ∑ j' : n, ‖A i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' : n => ‖A i j'‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : m, ∑ j' : n, ‖A i' j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' : m => ∑ j' : n, ‖A i' j'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [frobNorm, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt h1

@[category API, AMS 5 11]
private lemma frobNorm_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobSq (A * B) ≤ frobSq A * frobSq B := by
    unfold frobSq
    calc ∑ i : m, ∑ j : n, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i : m, ∑ j : n, (∑ t : k, ‖A i t‖ ^ 2) * (∑ t : k, ‖B t j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [Matrix.mul_apply]
          calc ‖∑ t : k, A i t * B t j‖ ^ 2
              ≤ (∑ t : k, ‖A i t * B t j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
            _ = (∑ t : k, ‖A i t‖ * ‖B t j‖) ^ 2 := by
                congr 1; refine Finset.sum_congr rfl fun t _ => norm_mul _ _
            _ ≤ (∑ t : k, ‖A i t‖ ^ 2) * (∑ t : k, ‖B t j‖ ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i : m, ∑ t : k, ‖A i t‖ ^ 2) * (∑ t : k, ∑ j : n, ‖B t j‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
  rw [frobNorm, frobNorm, frobNorm, ← Real.sqrt_mul (frobSq_nonneg A)]
  exact Real.sqrt_le_sqrt hsq

@[category API, AMS 5 11]
private lemma frobSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hle := norm_entry_le_frobNorm A i j
    rw [frobNorm, h, Real.sqrt_zero] at hle
    exact norm_le_zero_iff.mp hle
  · intro h; subst h; exact frobSq_zero

/-- Euclidean ($\ell^2 \to \ell^2$) operator norm of a complex matrix. -/
private noncomputable def opNormM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 A)‖

@[category API, AMS 5 11]
private lemma opNormM_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : 0 ≤ opNormM A :=
  norm_nonneg _

@[category API, AMS 5 11]
private lemma opNormM_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    opNormM (0 : Matrix m n ℂ) = 0 := by
  simp [opNormM]

@[category API, AMS 5 11]
private lemma opNormM_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNormM (A + B) ≤ opNormM A + opNormM B := by
  unfold opNormM
  rw [map_add, map_add]
  exact norm_add_le _ _

@[category API, AMS 5 11]
private lemma opNormM_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNormM (-A) = opNormM A := by
  unfold opNormM
  rw [map_neg, map_neg, norm_neg]

@[category API, AMS 5 11]
private lemma opNormM_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNormM (A - B) ≤ opNormM A + opNormM B := by
  rw [sub_eq_add_neg, ← opNormM_neg B]
  exact opNormM_add_le A (-B)

@[category API, AMS 5 11]
private lemma opNormM_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℂ) (A : Matrix m n ℂ) : opNormM (c • A) = ‖c‖ * opNormM A := by
  unfold opNormM
  rw [map_smul, map_smul, norm_smul]

@[category API, AMS 5 11]
private lemma norm_toLp_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ opNormM A * ‖v‖ := by
  have h := ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 A)) v
  simpa [opNormM, Matrix.toLpLin_apply] using h

@[category API, AMS 5 11]
private lemma opNormM_le_of_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℂ n, ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ C * ‖v‖) :
    opNormM A ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  simpa [Matrix.toLpLin_apply] using h v

@[category API, AMS 5 11]
private lemma opNormM_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    opNormM (A * B) ≤ opNormM A * opNormM B := by
  apply opNormM_le_of_bound (mul_nonneg (opNormM_nonneg A) (opNormM_nonneg B))
  intro v
  calc ‖WithLp.toLp 2 ((A * B) *ᵥ v.ofLp)‖
      = ‖WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (B *ᵥ v.ofLp)).ofLp)‖ := by
        rw [Matrix.mulVec_mulVec]
    _ ≤ opNormM A * ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ := norm_toLp_mulVec_le A _
    _ ≤ opNormM A * (opNormM B * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le B v) (opNormM_nonneg A)
    _ = opNormM A * opNormM B * ‖v‖ := by ring

@[category API, AMS 5 11]
private lemma opNormM_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    opNormM (1 : Matrix n n ℂ) ≤ 1 := by
  apply opNormM_le_of_bound zero_le_one
  intro v
  simp [Matrix.one_mulVec]

@[category API, AMS 5 11]
private lemma opNormM_unitary_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : opNormM (U : Matrix n n ℂ) ≤ 1 := by
  apply opNormM_le_of_bound zero_le_one
  intro v
  rw [one_mul]
  have hsq : ‖WithLp.toLp 2 ((U : Matrix n n ℂ) *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have htr : ∀ w : n → ℂ, (∑ i : n, ‖w i‖ ^ 2) = (star w ⬝ᵥ w).re := by
      intro w
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    change (∑ i : n, ‖((U : Matrix n n ℂ) *ᵥ v.ofLp) i‖ ^ 2) = ∑ i : n, ‖v.ofLp i‖ ^ 2
    rw [htr, htr, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
      Unitary.coe_star_mul_self, Matrix.vecMul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 ((U : Matrix n n ℂ) *ᵥ v.ofLp)), norm_nonneg v]

@[category API, AMS 5 11]
private lemma opNormM_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNormM A ≤ frobNorm A := by
  apply opNormM_le_of_bound (frobNorm_nonneg A)
  intro v
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ frobSq A * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i : m, ‖(A *ᵥ v.ofLp) i‖ ^ 2) ≤ (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖v.ofLp j‖ ^ 2)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec, dotProduct]
    calc ‖∑ j : n, A i j * v.ofLp j‖ ^ 2
        ≤ (∑ j : n, ‖A i j * v.ofLp j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ = (∑ j : n, ‖A i j‖ * ‖v.ofLp j‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖v.ofLp j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hnn := mul_nonneg (frobNorm_nonneg A) (norm_nonneg v)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow, frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

@[category API, AMS 5 11]
private lemma opNormM_conjTranspose_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) : opNormM Mᴴ ≤ opNormM M := by
  apply opNormM_le_of_bound (opNormM_nonneg M)
  intro v
  set w : EuclideanSpace ℂ n := WithLp.toLp 2 (Mᴴ *ᵥ v.ofLp)
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact mul_nonneg (opNormM_nonneg M) (norm_nonneg v)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hinner : (‖w‖ ^ 2 : ℝ) = (inner ℂ (WithLp.toLp 2 (M *ᵥ w.ofLp)) v).re := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have h1 : star v.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = star (Mᴴ *ᵥ v.ofLp) ⬝ᵥ w.ofLp := by
        rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
      have h2 : (star (Mᴴ *ᵥ v.ofLp) ⬝ᵥ w.ofLp).re = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (star ((Mᴴ *ᵥ v.ofLp) j) * (Mᴴ *ᵥ v.ofLp) j).re = ‖(Mᴴ *ᵥ v.ofLp) j‖ ^ 2
        rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      have hconj : (v.ofLp ⬝ᵥ star (M *ᵥ w.ofLp)).re = (star v.ofLp ⬝ᵥ (M *ᵥ w.ofLp)).re := by
        have : star (star v.ofLp ⬝ᵥ (M *ᵥ w.ofLp)) = v.ofLp ⬝ᵥ star (M *ᵥ w.ofLp) := by
          rw [star_dotProduct, star_star, dotProduct_comm]
        rw [← this, Complex.star_def, Complex.conj_re]
      change ‖w‖ ^ 2 = (v.ofLp ⬝ᵥ star (M *ᵥ w.ofLp)).re
      rw [hconj, h1, h2]
    have hcs : ‖w‖ ^ 2 ≤ opNormM M * ‖w‖ * ‖v‖ := by
      calc ‖w‖ ^ 2 = (inner ℂ (WithLp.toLp 2 (M *ᵥ w.ofLp)) v).re := hinner
        _ ≤ ‖inner ℂ (WithLp.toLp 2 (M *ᵥ w.ofLp)) v‖ := Complex.re_le_norm _
        _ ≤ ‖WithLp.toLp 2 (M *ᵥ w.ofLp)‖ * ‖v‖ := norm_inner_le_norm _ _
        _ ≤ (opNormM M * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_toLp_mulVec_le M w) (norm_nonneg v)
    nlinarith

@[category API, AMS 5 11]
private lemma opNormM_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) : opNormM Aᴴ = opNormM A := by
  have h2 := opNormM_conjTranspose_le Aᴴ
  rw [conjTranspose_conjTranspose] at h2
  exact le_antisymm (opNormM_conjTranspose_le A) h2

@[category API, AMS 5 11]
private lemma frobNorm_mul_le_opNormM {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobNorm (A * B) ≤ opNormM A * frobNorm B := by
  have hsq : frobSq (A * B) ≤ opNormM A ^ 2 * frobSq B := by
    unfold frobSq
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let v : EuclideanSpace ℂ k := WithLp.toLp 2 (fun t => B t j)
    have hv : ‖v‖ ^ 2 = ∑ t : k, ‖B t j‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    have hAv : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 = ∑ i : m, ‖(A * B) i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
    have hle := norm_toLp_mulVec_le A v
    rw [← hAv, ← hv]
    have h0 := norm_nonneg (WithLp.toLp 2 (A *ᵥ v.ofLp))
    nlinarith [mul_nonneg (opNormM_nonneg A) (norm_nonneg v)]
  have hnn := mul_nonneg (opNormM_nonneg A) (frobNorm_nonneg B)
  rw [frobNorm, ← Real.sqrt_sq hnn, mul_pow, frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

@[category API, AMS 5 11]
private lemma frobNorm_mul_le_frobNorm_opNormM {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobNorm (A * B) ≤ frobNorm A * opNormM B := by
  have h1 : frobNorm (A * B) = frobNorm (Bᴴ * Aᴴ) := by
    simp only [frobNorm, ← conjTranspose_mul, frobSq_conjTranspose]
  rw [h1, mul_comm, ← opNormM_conjTranspose B]
  have h2 : frobNorm Aᴴ = frobNorm A := by simp only [frobNorm, frobSq_conjTranspose]
  rw [← h2]
  exact frobNorm_mul_le_opNormM Bᴴ Aᴴ

@[category API, AMS 5 11]
private lemma norm_entry_le_opNormM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ opNormM A := by
  let ej : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) j (1 : ℂ))
  have hej : ‖ej‖ = 1 := by
    have : ‖ej‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ t : n, ‖Pi.single (M := fun _ => ℂ) j (1 : ℂ) t‖ ^ 2 = 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro t _ ht; simp [Pi.single_eq_of_ne ht]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    nlinarith [norm_nonneg ej]
  have h1 : ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ := by
    have hle : ‖A i j‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcol : (A *ᵥ ej.ofLp) i = A i j := by simp [ej]
      change ‖A i j‖ ^ 2 ≤ ∑ k : m, ‖(A *ᵥ ej.ofLp) k‖ ^ 2
      rw [← hcol]
      exact Finset.single_le_sum (f := fun k : m => ‖(A *ᵥ ej.ofLp) k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (A i j), norm_nonneg (WithLp.toLp 2 (A *ᵥ ej.ofLp))]
  calc ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ := h1
    _ ≤ opNormM A * ‖ej‖ := norm_toLp_mulVec_le A ej
    _ = opNormM A := by rw [hej, mul_one]

@[category API, AMS 5 11]
private lemma abs_eigenvalue_le_opNormM {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    |hA.eigenvalues i| ≤ opNormM A := by
  have hv := hA.eigenvectorBasis.orthonormal.1 i
  have hmul := hA.mulVec_eigenvectorBasis i
  have hnorm : ‖WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp)‖ = |hA.eigenvalues i| := by
    have : WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp) =
        (hA.eigenvalues i) • (hA.eigenvectorBasis i) := by
      ext k; exact congr_fun hmul k
    rw [this, norm_smul, Real.norm_eq_abs, hv, mul_one]
  calc |hA.eigenvalues i| = ‖WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp)‖ := hnorm.symm
    _ ≤ opNormM A * ‖hA.eigenvectorBasis i‖ := norm_toLp_mulVec_le A _
    _ = opNormM A := by rw [hv, mul_one]

@[category API, AMS 5 11]
private lemma opNormM_hermitian_le_of_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : n, |hA.eigenvalues i| ≤ C) : opNormM A ≤ C := by
  apply opNormM_le_of_bound hC
  intro v
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
    let b := hA.eigenvectorBasis
    have hv_sum : v = ∑ i : n, b.repr v i • b i := (b.sum_repr v).symm
    have hAv : WithLp.toLp 2 (A *ᵥ v.ofLp) =
        ∑ i : n, ((hA.eigenvalues i : ℂ) * b.repr v i) • b i := by
      have h1 : A *ᵥ v.ofLp = ∑ i : n, ((hA.eigenvalues i : ℂ) * b.repr v i) • (b i).ofLp := by
        conv_lhs => rw [hv_sum]
        have hlin : (∑ i : n, b.repr v i • b i).ofLp = ∑ i : n, b.repr v i • (b i).ofLp := by
          ext k; simp
        rw [hlin, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i]
        ext k; simp [b, Complex.real_smul]; ring
      ext k
      have hk := congr_fun h1 k
      simpa using hk
    have hnorm_Av : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 =
        ∑ i : n, (hA.eigenvalues i) ^ 2 * ‖b.repr v i‖ ^ 2 := by
      rw [← b.repr.norm_map (WithLp.toLp 2 (A *ᵥ v.ofLp)), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hAv, b.repr_apply_apply, inner_sum]
      have hterm : ∀ j : n, inner ℂ (b i) (((hA.eigenvalues j : ℂ) * b.repr v j) • b j) =
          if i = j then (hA.eigenvalues j : ℂ) * b.repr v j else 0 := by
        intro j
        rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
        split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_v : ‖v‖ ^ 2 = ∑ i : n, ‖b.repr v i‖ ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    rw [hnorm_Av, hnorm_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := h i
    have hsqi : (hA.eigenvalues i) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (hA.eigenvalues i)]
    exact mul_le_mul_of_nonneg_right hsqi (sq_nonneg _)
  have hnn := mul_nonneg hC (norm_nonneg v)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow]
  exact Real.sqrt_le_sqrt hsq

/-! #### Functional calculus helpers & HS-Lipschitz inequality (109) -/

@[category API, AMS 5 11]
private lemma isHermitian_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (q : ℝ → ℝ) :
    (hA.cfc q).IsHermitian := by
  unfold Matrix.IsHermitian.cfc
  rw [Matrix.IsHermitian, ← star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
    star_mul, star_mul, star_star, mul_assoc]
  congr 2
  rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  ext i j
  simp [Matrix.diagonal_apply]

@[category API, AMS 5 11]
private lemma cfc_mul_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  unfold Matrix.IsHermitian.cfc
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1; ext i j
  by_cases h : i = j <;> simp [h]

@[category API, AMS 5 11]
private lemma cfc_add_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f + hA.cfc g = hA.cfc (fun x => f x + g x) := by
  unfold Matrix.IsHermitian.cfc
  rw [← map_add, Matrix.diagonal_add]
  congr 1; ext i j
  by_cases h : i = j <;> simp [h]

@[category API, AMS 5 11]
private lemma cfc_id {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : hA.cfc id = A := by
  unfold Matrix.IsHermitian.cfc
  exact hA.spectral_theorem.symm

@[category API, AMS 5 11]
private lemma cfc_const_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : hA.cfc (fun _ => 1) = 1 := by
  unfold Matrix.IsHermitian.cfc
  have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => (1 : ℝ)) ∘ hA.eigenvalues) = (1 : Matrix n n ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this, map_one]

@[category API, AMS 5 11]
private lemma cfc_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {q : ℝ → ℝ}
    (hq : ∀ i : n, 0 ≤ q (hA.eigenvalues i)) : (hA.cfc q).PosSemidef := by
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ q ∘ hA.eigenvalues) : Matrix n n ℂ).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; simp [hq i]
  have hstar : (star hA.eigenvectorUnitary : Matrix n n ℂ) = (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    rfl
  rw [hstar]
  exact hdiag.mul_mul_conjTranspose_same _

@[category API, AMS 5 11]
private lemma opNormM_cfc_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (q : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ i : n, |q (hA.eigenvalues i)| ≤ C) : opNormM (hA.cfc q) ≤ C := by
  have hcfc : hA.cfc q = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ)) *
      ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := rfl
  rw [hcfc]
  have hdiag : opNormM (Matrix.diagonal (fun i : n => (q (hA.eigenvalues i) : ℂ))) ≤ C := by
    apply opNormM_le_of_bound hC
    intro v
    have hsq : ‖WithLp.toLp 2 (Matrix.diagonal (fun i : n => (q (hA.eigenvalues i) : ℂ)) *ᵥ v.ofLp)‖ ^ 2 ≤
        C ^ 2 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖(Matrix.diagonal (fun i : n => (q (hA.eigenvalues i) : ℂ)) *ᵥ v.ofLp) i‖ ^ 2 ≤
        C ^ 2 * ‖v.ofLp i‖ ^ 2
      simp only [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hqi : |q (hA.eigenvalues i)| ^ 2 ≤ C ^ 2 := by
        nlinarith [hq i, abs_nonneg (q (hA.eigenvalues i))]
      exact mul_le_mul_of_nonneg_right hqi (sq_nonneg _)
    have hnn := mul_nonneg hC (norm_nonneg v)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow]
    exact Real.sqrt_le_sqrt hsq
  calc opNormM ((hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ)) *
          ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ))
      ≤ opNormM ((hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ))) *
        opNormM ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) :=
        opNormM_mul_le _ _
    _ ≤ (opNormM (hA.eigenvectorUnitary : Matrix n n ℂ) *
          opNormM (Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ)))) * 1 :=
        mul_le_mul (opNormM_mul_le _ _) (opNormM_unitary_le_one _)
          (opNormM_nonneg _) (mul_nonneg (opNormM_nonneg _) (opNormM_nonneg _))
    _ ≤ (1 * C) * 1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (opNormM_unitary_le_one _) hdiag (opNormM_nonneg _) zero_le_one)
          zero_le_one
    _ = C := by ring

/-- HS-Lipschitz inequality (Equation (109)): for any `L`-Lipschitz scalar function `q`,
$\|q(A) - q(B)\|_F^2 \le L^2 \|A - B\|_F^2$. -/
@[category API, AMS 5 11]
private lemma frobSq_cfc_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hq : ∀ x y, |q x - q y| ≤ L * |x - y|) :
    frobSq (hA.cfc q - hB.cfc q) ≤ L ^ 2 * frobSq (A - B) := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W : Matrix n n ℂ := ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (V : Matrix n n ℂ)
  have hconj : ∀ (f g : ℝ → ℝ),
      frobSq (hA.cfc f - hB.cfc g) =
      ∑ i : n, ∑ j : n, (f (hA.eigenvalues i) - g (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2 := by
    intro f g
    have h1 : frobSq (hA.cfc f - hB.cfc g) =
        frobSq (((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (hA.cfc f - hB.cfc g) * (V : Matrix n n ℂ)) := by
      rw [frobSq_mul_unitary_right, frobSq_mul_unitary_left]
    rw [h1]
    have hmat : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (hA.cfc f - hB.cfc g) *
        (V : Matrix n n ℂ) =
        Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W -
        W * Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ)) := by
      have hU : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
        Unitary.coe_star_mul_self U
      have hV : (star V : Matrix n n ℂ) * (V : Matrix n n ℂ) = 1 :=
        Unitary.coe_star_mul_self V
      have hleft : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (hA.cfc f * (V : Matrix n n ℂ)) =
          Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W := by
        unfold Matrix.IsHermitian.cfc
        rw [Unitary.conjStarAlgAut_apply]
        change ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *
            (star U : Matrix n n ℂ)) * (V : Matrix n n ℂ)) = _
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
          Matrix.mul_assoc]
        rfl
      have hright : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (hB.cfc g * (V : Matrix n n ℂ)) =
          W * Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ)) := by
        unfold Matrix.IsHermitian.cfc
        rw [Unitary.conjStarAlgAut_apply]
        change ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (((V : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ g ∘ hB.eigenvalues) *
            (star V : Matrix n n ℂ)) * (V : Matrix n n ℂ)) = _
        rw [Matrix.mul_assoc ((V : Matrix n n ℂ) * _), hV, Matrix.mul_one, ← Matrix.mul_assoc]
        rfl
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, hleft, hright]
    rw [hmat]
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [mul_comm (W i j), ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hid : frobSq (A - B) =
      ∑ i : n, ∑ j : n, (id (hA.eigenvalues i) - id (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2 := by
    have := hconj id id
    rwa [cfc_id hA, cfc_id hB] at this
  rw [hconj q q, hid, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hij := hq (hA.eigenvalues i) (hB.eigenvalues j)
  have hsq : (q (hA.eigenvalues i) - q (hB.eigenvalues j)) ^ 2 ≤
      L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2 := by
    rw [← sq_abs (q _ - q _), ← sq_abs (hA.eigenvalues i - hB.eigenvalues j)]
    have h0 := abs_nonneg (q (hA.eigenvalues i) - q (hB.eigenvalues j))
    have h1 := mul_nonneg hL (abs_nonneg (hA.eigenvalues i - hB.eigenvalues j))
    nlinarith
  calc (q (hA.eigenvalues i) - q (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2
      ≤ L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2 * ‖W i j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = L ^ 2 * ((id (hA.eigenvalues i) - id (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2) := by
        simp [mul_assoc]

/-! #### Hermitian Trace Norm & Appendix C (Lemmas C.1 and C.2) -/

/-- Trace norm of a Hermitian matrix: $\sum_i |\lambda_i(A)|$. -/
private noncomputable def traceNormH {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i : n, |hA.eigenvalues i|

@[category API, AMS 5 11]
private lemma traceNormH_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : 0 ≤ traceNormH hA :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[category API, AMS 5 11]
private lemma traceNormH_le_sqrt_mul_frobNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    traceNormH hA ≤ Real.sqrt (Fintype.card n : ℝ) * frobNorm A := by
  have hsq : traceNormH hA ^ 2 ≤ (Fintype.card n : ℝ) * frobSq A := by
    unfold traceNormH
    rw [frobSq_isHermitian hA]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : n => (1 : ℝ)) (fun i : n => |hA.eigenvalues i|)
    simpa [sq_abs] using h1
  have hnn := mul_nonneg (Real.sqrt_nonneg (Fintype.card n : ℝ)) (frobNorm_nonneg A)
  rw [← Real.sqrt_sq (traceNormH_nonneg hA), ← Real.sqrt_sq hnn, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

/-- Dual bound: for any contraction $W$ ($\|W\|_{\mathrm{op}} \le 1$) and Hermitian $A$,
$|\mathrm{Tr}(W A)| \le \|A\|_1$. -/
@[category API, AMS 5 11]
private lemma norm_trace_mul_le_traceNormH {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {W : Matrix n n ℂ} (hW : opNormM W ≤ 1) :
    ‖(W * A).trace‖ ≤ traceNormH hA := by
  let U := hA.eigenvectorUnitary
  let M : Matrix n n ℂ := ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * W * (U : Matrix n n ℂ)
  have htr : (W * A).trace = ∑ i : n, M i i * (hA.eigenvalues i : ℂ) := by
    have h1 : (W * A).trace = (M * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).trace := by
      conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      have ha : W * ((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          (star U : Matrix n n ℂ)) =
          (W * (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) *
          (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
      have hb : (star U : Matrix n n ℂ) *
          (W * (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) =
          M * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
        simp only [M, Unitary.coe_star, Matrix.mul_assoc]
      change (W * ((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          (star U : Matrix n n ℂ))).trace = _
      rw [ha, Matrix.trace_mul_comm, hb]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_diagonal]
  have hM_op : opNormM M ≤ 1 := by
    calc opNormM M ≤ opNormM (((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * W) *
            opNormM (U : Matrix n n ℂ) := opNormM_mul_le _ _
      _ ≤ (opNormM ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * opNormM W) * 1 :=
          mul_le_mul (opNormM_mul_le _ _) (opNormM_unitary_le_one U)
            (opNormM_nonneg _) (mul_nonneg (opNormM_nonneg _) (opNormM_nonneg _))
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (opNormM_unitary_le_one (star U)) hW (opNormM_nonneg _) zero_le_one)
            zero_le_one
      _ = 1 := by ring
  rw [htr]
  calc ‖∑ i : n, M i i * (hA.eigenvalues i : ℂ)‖
      ≤ ∑ i : n, ‖M i i * (hA.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, |hA.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hdiag : ‖M i i‖ ≤ 1 := (norm_entry_le_opNormM M i i).trans hM_op
        exact mul_le_of_le_one_left (abs_nonneg _) hdiag

@[category API, AMS 5 11]
private lemma traceNormH_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceNormH (hA.add hB) ≤ traceNormH hA + traceNormH hB := by
  let sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
  let W := (hA.add hB).cfc sgn
  have hW_op : opNormM W ≤ 1 := by
    apply opNormM_cfc_le (hA.add hB) sgn zero_le_one
    intro i; dsimp only [sgn]; split_ifs <;> norm_num
  have htr : traceNormH (hA.add hB) = (W * (A + B)).trace.re := by
    have hprod : W * (A + B) = (hA.add hB).cfc (fun x => sgn x * x) := by
      conv_lhs => rw [← cfc_id (hA.add hB)]
      exact cfc_mul_cfc (hA.add hB) sgn id
    rw [hprod]
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    unfold traceNormH
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, sgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]; exact (Complex.ofReal_re _).symm
    · push Not at h; rw [neg_one_mul, abs_of_neg h]; exact (Complex.ofReal_re _).symm
  rw [htr, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  calc (W * A).trace.re + (W * B).trace.re
      ≤ ‖(W * A).trace‖ + ‖(W * B).trace‖ := add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
    _ ≤ traceNormH hA + traceNormH hB :=
        add_le_add (norm_trace_mul_le_traceNormH hA hW_op) (norm_trace_mul_le_traceNormH hB hW_op)

/-- Lemma C.1 (Powers–Størmer square-root inequality): for PSD matrices `M, N`,
$\|M^{1/2} - N^{1/2}\|_F^2 \le \|M - N\|_1$. -/
@[category API, AMS 5 11]
private lemma powers_stormer_frobSq {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    frobSq (hM.1.cfc Real.sqrt - hN.1.cfc Real.sqrt) ≤ traceNormH (hM.1.sub hN.1) := by
  let A := hM.1.cfc Real.sqrt
  let B := hN.1.cfc Real.sqrt
  let S := A - B
  have hA_herm : A.IsHermitian := isHermitian_cfc hM.1 Real.sqrt
  have hB_herm : B.IsHermitian := isHermitian_cfc hN.1 Real.sqrt
  have hS : S.IsHermitian := hA_herm.sub hB_herm
  have hA_psd : A.PosSemidef := cfc_posSemidef hM.1 (fun _ => Real.sqrt_nonneg _)
  have hB_psd : B.PosSemidef := cfc_posSemidef hN.1 (fun _ => Real.sqrt_nonneg _)
  have hA2 : A * A = M := by
    rw [cfc_mul_cfc]
    have hdiag : hM.1.cfc (fun x => Real.sqrt x * Real.sqrt x) = hM.1.cfc id := by
      unfold Matrix.IsHermitian.cfc
      congr 1; ext i j; by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
      · simp [h]
    rw [hdiag, cfc_id]
  have hB2 : B * B = N := by
    rw [cfc_mul_cfc]
    have hdiag : hN.1.cfc (fun x => Real.sqrt x * Real.sqrt x) = hN.1.cfc id := by
      unfold Matrix.IsHermitian.cfc
      congr 1; ext i j; by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hN.eigenvalues_nonneg i)]
      · simp [h]
    rw [hdiag, cfc_id]
  let sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
  let W := hS.cfc sgn
  have hW_op : opNormM W ≤ 1 := by
    apply opNormM_cfc_le hS sgn zero_le_one
    intro i; dsimp only [sgn]; split_ifs <;> norm_num
  have hWS : W * S = hS.cfc abs := by
    conv_lhs => rw [← cfc_id hS]
    rw [cfc_mul_cfc]
    unfold Matrix.IsHermitian.cfc
    congr 1; ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · push Not at h0; rw [neg_one_mul, abs_of_neg h0]
    · simp [h]
  have hSW : S * W = hS.cfc abs := by
    conv_lhs => rw [← cfc_id hS]
    rw [cfc_mul_cfc]
    unfold Matrix.IsHermitian.cfc
    congr 1; ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
      split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0]
      · push Not at h0; rw [mul_neg_one, abs_of_neg h0]
    · simp [h]
  have htr_eq : (W * (M - N)).trace = (hS.cfc abs * (A + B)).trace := by
    have hMN : M - N = A * S + S * B := by
      simp only [S, Matrix.mul_sub, Matrix.sub_mul, hA2, hB2]; abel
    rw [hMN, Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
    have h1 : (W * (A * S)).trace = (hS.cfc abs * A).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSW]
    have h2 : (W * (S * B)).trace = (hS.cfc abs * B).trace := by
      rw [← Matrix.mul_assoc, hWS]
    rw [h1, h2]
  have hdiag_le : frobSq S ≤ (hS.cfc abs * (A + B)).trace.re := by
    rw [frobSq_isHermitian hS]
    let U := hS.eigenvectorUnitary
    have htr_abs : (hS.cfc abs * (A + B)).trace.re =
        ∑ i : n, |hS.eigenvalues i| *
          (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re := by
      have h1 : (hS.cfc abs * (A + B)).trace =
          (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
            ((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ))).trace := by
        unfold Matrix.IsHermitian.cfc
        rw [Unitary.conjStarAlgAut_apply]
        change (((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
            (star U : Matrix n n ℂ)) * (A + B)).trace = _
        have ha : ((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
            (star U : Matrix n n ℂ)) * (A + B) =
            (U : Matrix n n ℂ) * (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
              ((star U : Matrix n n ℂ) * (A + B))) := by simp only [Matrix.mul_assoc]
        rw [ha, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.diag_apply, Matrix.diagonal_mul]
    rw [htr_abs]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiag_quad : ∀ (X : Matrix n n ℂ),
        (((star U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)) i i) =
        star (hS.eigenvectorBasis i).ofLp ⬝ᵥ (X *ᵥ (hS.eigenvectorBasis i).ofLp) := by
      intro X
      simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, U, star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply, Complex.star_def]
      rw [Finset.sum_comm]
    have hAii : 0 ≤ (((star U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) i i).re := by
      rw [hdiag_quad A]; exact hA_psd.re_dotProduct_nonneg _
    have hBii : 0 ≤ (((star U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)) i i).re := by
      rw [hdiag_quad B]; exact hB_psd.re_dotProduct_nonneg _
    have hSii : (((star U : Matrix n n ℂ) * S * (U : Matrix n n ℂ)) i i).re = hS.eigenvalues i := by
      have hconj := hS.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at hconj
      have := congr_fun (congr_fun hconj i) i
      simpa [U] using congr_arg Complex.re this
    have hadd : (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re =
        (((star U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) i i).re +
        (((star U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)) i i).re := by
      simp [Matrix.mul_add, Matrix.add_mul]
    have hsub : (((star U : Matrix n n ℂ) * S * (U : Matrix n n ℂ)) i i).re =
        (((star U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) i i).re -
        (((star U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)) i i).re := by
      simp [S, Matrix.mul_sub, Matrix.sub_mul]
    have habs_le : |hS.eigenvalues i| ≤
        (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re := by
      rw [hadd, ← hSii, hsub, abs_le]
      constructor <;> linarith
    calc (hS.eigenvalues i) ^ 2 = |hS.eigenvalues i| * |hS.eigenvalues i| := by
          rw [← sq_abs, sq]
      _ ≤ |hS.eigenvalues i| * (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re :=
          mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
  calc frobSq S ≤ (hS.cfc abs * (A + B)).trace.re := hdiag_le
    _ = (W * (M - N)).trace.re := by rw [htr_eq]
    _ ≤ ‖(W * (M - N)).trace‖ := Complex.re_le_norm _
    _ ≤ traceNormH (hM.1.sub hN.1) := norm_trace_mul_le_traceNormH (hM.1.sub hN.1) hW_op

/-- Polar unitary maximization: for any square complex matrix `A`, there is a unitary `D`
whose trace pairing $\mathrm{Re}\,\mathrm{Tr}(A D)$ dominates $\mathrm{Re}\,\mathrm{Tr}(A C)$
for every contraction `C` ($\|C\|_{\mathrm{op}} \le 1$). -/
@[category API, AMS 5 11]
private lemma exists_unitary_max_re_trace {r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix r r ℂ) :
    ∃ D : Matrix.unitaryGroup r ℂ, ∀ C : Matrix r r ℂ, opNormM C ≤ 1 →
      (A * C).trace.re ≤ (A * (D : Matrix r r ℂ)).trace.re := by
  let H := Aᴴ * A
  have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH := hH_psd.1
  let Q := hH.eigenvectorUnitary
  let σ : r → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
  have hAq_inner : ∀ i j : r,
      inner ℂ (WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis i).ofLp))
              (WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp)) =
      if i = j then ((hH.eigenvalues i : ℝ) : ℂ) else 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (A *ᵥ (hH.eigenvectorBasis i).ofLp) ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis j).ofLp) = _
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hmul : (Aᴴ * A) *ᵥ (hH.eigenvectorBasis j).ofLp =
        (hH.eigenvalues j : ℂ) • (hH.eigenvectorBasis j).ofLp := by
      simpa [H, Complex.real_smul] using hH.mulVec_eigenvectorBasis j
    rw [hmul, dotProduct_smul, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j]
    split_ifs with h1
    · subst h1; simp
    · simp
  let s : Set r := {i : r | 0 < σ i}
  let v : r → EuclideanSpace ℂ r := fun i =>
    ((σ i)⁻¹ : ℂ) • WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis i).ofLp)
  have horth : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, v, inner_smul_left, inner_smul_right, hAq_inner,
      RCLike.conj_inv, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < σ i := hi
      have hsq : (hH.eigenvalues i : ℝ) = σ i ^ 2 := (Real.sq_sqrt (hH_psd.eigenvalues_nonneg i)).symm
      simp only [↓reduceIte, hsq, Complex.ofReal_pow]
      have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congr_arg Subtype.val h)
      simp [hij, hne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ r) = Fintype.card r := finrank_euclideanSpace
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let UL : Matrix.unitaryGroup r ℂ :=
    ⟨(EuclideanSpace.basisFun r ℂ).toBasis.toMatrix b.toBasis,
     (EuclideanSpace.basisFun r ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  let D : Matrix.unitaryGroup r ℂ := Q * star UL
  refine ⟨D, fun C hC => ?_⟩
  have hAQ : A * (Q : Matrix r r ℂ) = (UL : Matrix r r ℂ) * Matrix.diagonal (fun i => (σ i : ℂ)) := by
    ext k j
    have hcol : (A * (Q : Matrix r r ℂ)) k j = (A *ᵥ (hH.eigenvectorBasis j).ofLp) k := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
    have hULcol : ∀ i, (UL : Matrix r r ℂ) k i = (b i).ofLp k := fun i => rfl
    rw [hcol, Matrix.mul_diagonal, hULcol]
    by_cases hpos : 0 < σ j
    · have hbj : b j = v j := hb j hpos
      rw [hbj]
      change (A *ᵥ (hH.eigenvectorBasis j).ofLp) k =
        ((σ j)⁻¹ : ℂ) * (A *ᵥ (hH.eigenvectorBasis j).ofLp) k * (σ j : ℂ)
      have hne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp
    · have hσ0 : σ j = 0 := le_antisymm (not_lt.mp hpos) (hσ_nonneg j)
      have hlam0 : hH.eigenvalues j = 0 := by
        have := Real.sq_sqrt (hH_psd.eigenvalues_nonneg j)
        nlinarith [show σ j = 0 from hσ0]
      have hnorm0 : ‖WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp)‖ ^ 2 = 0 := by
        have := hAq_inner j j
        rw [if_pos rfl, hlam0, Complex.ofReal_zero, inner_self_eq_norm_sq_to_K] at this
        change ((‖WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp)‖ : ℂ) ^ 2) = 0 at this
        rw [← Complex.ofReal_pow, Complex.ofReal_eq_zero] at this
        exact this
      have hvec0 : WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      have hk0 : (A *ᵥ (hH.eigenvectorBasis j).ofLp) k = 0 := congr_fun (congr_arg WithLp.ofLp hvec0) k
      rw [hk0, hσ0, Complex.ofReal_zero, mul_zero]
  have hAD : A * (D : Matrix r r ℂ) =
      (UL : Matrix r r ℂ) * Matrix.diagonal (fun i => (σ i : ℂ)) * (star UL : Matrix r r ℂ) := by
    change A * ((Q : Matrix r r ℂ) * (star UL : Matrix r r ℂ)) = _
    rw [← Matrix.mul_assoc, hAQ]
  have htrD : (A * (D : Matrix r r ℂ)).trace.re = ∑ i : r, σ i := by
    rw [hAD, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    simp
  let M : Matrix r r ℂ :=
    ((star UL : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) *
    ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C * (UL : Matrix r r ℂ)
  have htrC : (A * C).trace = ∑ i : r, (σ i : ℂ) * M i i := by
    have hAC : A * C = (A * (D : Matrix r r ℂ)) * (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D : Matrix r r ℂ), Unitary.coe_mul_star_self,
        Matrix.one_mul]
    have htr1 : (A * C).trace = (Matrix.diagonal (fun i => (σ i : ℂ)) * M).trace := by
      rw [hAC, hAD]
      have ha : ((UL : Matrix r r ℂ) * Matrix.diagonal (fun i => (σ i : ℂ)) *
          (star UL : Matrix r r ℂ)) * (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C) =
          (UL : Matrix r r ℂ) * (Matrix.diagonal (fun i => (σ i : ℂ)) *
            ((star UL : Matrix r r ℂ) * (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C))) := by
        simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
      congr 1
      simp only [M, Unitary.coe_star, Matrix.mul_assoc]
    rw [htr1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.diagonal_mul]
  have hM_op : opNormM M ≤ 1 := by
    have h1 : opNormM (((star UL : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) *
        ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ)) ≤ 1 :=
      (opNormM_mul_le _ _).trans <|
        (mul_le_mul (opNormM_unitary_le_one (star UL)) (opNormM_unitary_le_one (star D))
          (opNormM_nonneg _) zero_le_one).trans (by norm_num)
    have h2 : opNormM (((star UL : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) *
        ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C) ≤ 1 :=
      (opNormM_mul_le _ _).trans <|
        (mul_le_mul h1 hC (opNormM_nonneg _) zero_le_one).trans (by norm_num)
    exact (opNormM_mul_le _ _).trans <|
      (mul_le_mul h2 (opNormM_unitary_le_one UL) (opNormM_nonneg _) zero_le_one).trans (by norm_num)
  rw [htrD, htrC, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ((σ i : ℂ) * M i i).re ≤ ‖(σ i : ℂ) * M i i‖ := Complex.re_le_norm _
    _ = σ i * ‖M i i‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ_nonneg i)]
    _ ≤ σ i * 1 := mul_le_mul_of_nonneg_left ((norm_entry_le_opNormM M i i).trans hM_op) (hσ_nonneg i)
    _ = σ i := mul_one _

/-- Lemma C.2 (Transferring a symmetry to a factor): for `Z : Matrix m r ℂ`, `ρ = Z * Zᴴ`,
and unitary `U`, some unitary `D` satisfies $\|U Z - Z D\|_F^2 \le \|U \rho U^* - \rho\|_1$. -/
@[category API, AMS 5 11]
private lemma exists_unitary_factor_align {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r]
    (Z : Matrix m r ℂ) (U : Matrix.unitaryGroup m ℂ) :
    let ρ := Z * Zᴴ
    let ρ' := (U : Matrix m m ℂ) * ρ * (U : Matrix m m ℂ)ᴴ
    have hρ : ρ.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Z
    have hρ' : ρ'.IsHermitian := by
      show ((U : Matrix m m ℂ) * (Z * Zᴴ) * (U : Matrix m m ℂ)ᴴ).IsHermitian
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hρ.eq]
      simp only [ρ, Matrix.mul_assoc]
    ∃ D : Matrix.unitaryGroup r ℂ,
      frobSq ((U : Matrix m m ℂ) * Z - Z * (D : Matrix r r ℂ)) ≤ traceNormH (hρ'.sub hρ) := by
  intro ρ ρ' hρ hρ'
  have hρ_psd : ρ.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Z
  have hρ'_psd : ρ'.PosSemidef := hρ_psd.mul_mul_conjTranspose_same (U : Matrix m m ℂ)
  let Q := hρ.eigenvectorUnitary
  let invSqrt : ℝ → ℝ := fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0
  let V : Matrix m r ℂ := hρ.cfc invSqrt * Z
  have hVV : V * Vᴴ = hρ.cfc (fun x => if 0 < x then 1 else 0) := by
    have hV_star : Vᴴ = Zᴴ * hρ.cfc invSqrt := by
      rw [conjTranspose_mul, (isHermitian_cfc hρ invSqrt).eq]
    have hmid : hρ.cfc invSqrt * (ρ * hρ.cfc invSqrt) =
        hρ.cfc invSqrt * (hρ.cfc id * hρ.cfc invSqrt) := by
      rw [cfc_id hρ]
    rw [hV_star, Matrix.mul_assoc, ← Matrix.mul_assoc Z, show Z * Zᴴ = ρ from rfl, hmid,
      cfc_mul_cfc, cfc_mul_cfc]
    unfold Matrix.IsHermitian.cfc
    congr 1; ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, invSqrt]
      split_ifs with hpos
      · have hne : Real.sqrt (hρ.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hsq : Real.sqrt (hρ.eigenvalues i) ^ 2 = hρ.eigenvalues i :=
          Real.sq_sqrt hpos.le
        field_simp
        rw [hsq, div_self hpos.ne']
      · simp
    · simp [hij]
  have hsqrtV : hρ.cfc Real.sqrt * V = Z := by
    have hprojZ : hρ.cfc (fun x => if 0 < x then 1 else 0) * Z = Z := by
      have hker : frobSq ((1 - hρ.cfc (fun x => if 0 < x then 1 else 0)) * Z) = 0 := by
        rw [frobSq_eq_trace_mul_conjTranspose_re]
        have hP : (hρ.cfc (fun x => if 0 < x then 1 else 0)).IsHermitian :=
          isHermitian_cfc hρ _
        have h1P : (1 - hρ.cfc (fun x => if 0 < x then 1 else 0)).IsHermitian :=
          Matrix.isHermitian_one.sub hP
        rw [conjTranspose_mul, h1P.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Z,
          show Z * Zᴴ = ρ from rfl]
        have hzero : (1 - hρ.cfc (fun x => if 0 < x then 1 else 0)) * ρ = 0 := by
          have h1 : (1 - hρ.cfc (fun x => if 0 < x then 1 else 0)) * ρ =
              (hρ.cfc (fun _ => 1) - hρ.cfc (fun x => if 0 < x then 1 else 0)) * hρ.cfc id := by
            rw [cfc_const_one hρ, cfc_id hρ]
          rw [h1, Matrix.sub_mul, cfc_mul_cfc, cfc_mul_cfc, sub_eq_zero]
          unfold Matrix.IsHermitian.cfc; congr 1; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq]
            split_ifs with hpos
            · simp
            · have h0 := hρ_psd.eigenvalues_nonneg i
              have heq : hρ.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) h0
              simp [heq]
          · simp [hij]
        rw [← Matrix.mul_assoc, hzero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
      have hzero := (frobSq_eq_zero_iff _).mp hker
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hzero
      exact hzero.symm
    have hmul : hρ.cfc Real.sqrt * hρ.cfc invSqrt = hρ.cfc (fun x => if 0 < x then 1 else 0) := by
      rw [cfc_mul_cfc]
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, invSqrt]
        split_ifs with hpos
        · simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
        · simp
      · simp [hij]
    rw [← Matrix.mul_assoc, hmul, hprojZ]
  have hV_op : opNormM V ≤ 1 := by
    rw [← opNormM_conjTranspose V]
    apply opNormM_le_of_bound zero_le_one
    intro v
    rw [one_mul]
    have hsq : ‖WithLp.toLp 2 (Vᴴ *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : ‖WithLp.toLp 2 (Vᴴ *ᵥ v.ofLp)‖ ^ 2 = (star v.ofLp ⬝ᵥ ((V * Vᴴ) *ᵥ v.ofLp)).re := by
        rw [EuclideanSpace.norm_sq_eq]
        have hdot : (star (Vᴴ *ᵥ v.ofLp) ⬝ᵥ (Vᴴ *ᵥ v.ofLp)).re = ∑ j : r, ‖(Vᴴ *ᵥ v.ofLp) j‖ ^ 2 := by
          rw [dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
        change (∑ j : r, ‖(Vᴴ *ᵥ v.ofLp) j‖ ^ 2) = _
        rw [← hdot, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
          Matrix.mulVec_mulVec]
      rw [h1, hVV]
      have hle : (star v.ofLp ⬝ᵥ (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)).re ≤
          ‖v‖ ^ 2 := by
        have hcs : (star v.ofLp ⬝ᵥ (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)).re ≤
            ‖WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)‖ * ‖v‖ := by
          have := norm_inner_le_norm (𝕜 := ℂ) v (WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp))
          rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm] at this
          have hre := Complex.re_le_norm (star v.ofLp ⬝ᵥ (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp))
          linarith [mul_comm ‖v‖ ‖WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)‖]
        have hop : opNormM (hρ.cfc (fun x => if 0 < x then 1 else 0)) ≤ 1 := by
          apply opNormM_cfc_le hρ _ zero_le_one
          intro i; split_ifs <;> norm_num
        have hmv := norm_toLp_mulVec_le (hρ.cfc (fun x => if 0 < x then 1 else 0)) v
        nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp))]
      exact hle
    nlinarith [norm_nonneg (WithLp.toLp 2 (Vᴴ *ᵥ v.ofLp)), norm_nonneg v]
  let C : Matrix r r ℂ := Vᴴ * (U : Matrix m m ℂ)ᴴ * V
  have hC_op : opNormM C ≤ 1 := by
    have hUh : opNormM (U : Matrix m m ℂ)ᴴ ≤ 1 := by
      rw [opNormM_conjTranspose]; exact opNormM_unitary_le_one U
    have hVh : opNormM Vᴴ ≤ 1 := by rw [opNormM_conjTranspose]; exact hV_op
    calc opNormM C ≤ opNormM (Vᴴ * (U : Matrix m m ℂ)ᴴ) * opNormM V := opNormM_mul_le _ _
      _ ≤ (opNormM Vᴴ * opNormM (U : Matrix m m ℂ)ᴴ) * 1 :=
          mul_le_mul (opNormM_mul_le _ _) hV_op
            (opNormM_nonneg _) (mul_nonneg (opNormM_nonneg _) (opNormM_nonneg _))
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hVh hUh (opNormM_nonneg _) zero_le_one) zero_le_one
      _ = 1 := by ring
  obtain ⟨D, hD⟩ := exists_unitary_max_re_trace (Zᴴ * (U : Matrix m m ℂ) * Z)
  refine ⟨star D, ?_⟩
  have htr_C : (Zᴴ * (U : Matrix m m ℂ) * Z * C).trace =
      (hρ.cfc Real.sqrt * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace := by
    have hV_star_sqrt : Zᴴ = Vᴴ * hρ.cfc Real.sqrt := by
      rw [← hsqrtV, conjTranspose_mul, (isHermitian_cfc hρ Real.sqrt).eq]
    have hPsqrt : hρ.cfc (fun x => if 0 < x then 1 else 0) * hρ.cfc Real.sqrt = hρ.cfc Real.sqrt := by
      rw [cfc_mul_cfc]
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
        split_ifs with hpos
        · simp
        · have heq : hρ.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hρ_psd.eigenvalues_nonneg i)
          simp [heq]
      · simp [hij]
    have hsqrtP : hρ.cfc Real.sqrt * hρ.cfc (fun x => if 0 < x then 1 else 0) = hρ.cfc Real.sqrt := by
      rw [cfc_mul_cfc]
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
        split_ifs with hpos
        · simp
        · have heq : hρ.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hρ_psd.eigenvalues_nonneg i)
          simp [heq]
      · simp [hij]
    have hcyc : (Zᴴ * (U : Matrix m m ℂ) * Z * C).trace =
        ((V * Vᴴ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * (V * Vᴴ)) *
          (U : Matrix m m ℂ)ᴴ).trace := by
      rw [hV_star_sqrt, ← hsqrtV, show C = Vᴴ * (U : Matrix m m ℂ)ᴴ * V from rfl]
      have ha : Vᴴ * hρ.cfc Real.sqrt * (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * V) *
          (Vᴴ * (U : Matrix m m ℂ)ᴴ * V) =
          (Vᴴ * hρ.cfc Real.sqrt * (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * V) *
            Vᴴ * (U : Matrix m m ℂ)ᴴ) * V := by simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    rw [hcyc, hVV, hPsqrt, hsqrtP]
    simp only [Matrix.mul_assoc]
  have hsqrt_sq : hρ.cfc Real.sqrt * hρ.cfc Real.sqrt = ρ := by
    rw [cfc_mul_cfc]
    have : hρ.cfc (fun x => Real.sqrt x * Real.sqrt x) = hρ.cfc id := by
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq]
        rw [Real.mul_self_sqrt (hρ_psd.eigenvalues_nonneg i)]
      · simp [hij]
    rw [this, cfc_id]
  have hsqrt_ρ' : hρ'.cfc Real.sqrt = (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ := by
    have hS_herm : ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        (isHermitian_cfc hρ Real.sqrt).eq]
      simp only [Matrix.mul_assoc]
    have hS_psd : ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ).PosSemidef :=
      (cfc_posSemidef hρ (fun _ => Real.sqrt_nonneg _)).mul_mul_conjTranspose_same _
    have hsq_eq : ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
        ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) = ρ' := by
      have hU1 : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := Unitary.coe_star_mul_self U
      calc ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
            ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)
          = (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * ((U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ)) *
            hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * hρ.cfc Real.sqrt) * (U : Matrix m m ℂ)ᴴ := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ρ' := by rw [hsqrt_sq]
    have huniq : frobSq (hρ'.cfc Real.sqrt - (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) = 0 := by
      have hcomm : hρ'.cfc Real.sqrt * hρ'.cfc Real.sqrt = ρ' := by
        rw [cfc_mul_cfc]
        have : hρ'.cfc (fun x => Real.sqrt x * Real.sqrt x) = hρ'.cfc id := by
          unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq]
            rw [Real.mul_self_sqrt (hρ'_psd.eigenvalues_nonneg i)]
          · simp [hij]
        rw [this, cfc_id]
      let T := hρ'.cfc Real.sqrt - (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ
      have hT : T.IsHermitian := (isHermitian_cfc hρ' Real.sqrt).sub hS_herm
      let sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
      let W := hT.cfc sgn
      have hWT : W * T = hT.cfc abs := by
        conv_lhs => rw [← cfc_id hT]
        rw [cfc_mul_cfc]; unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
          split_ifs with h0
          · rw [one_mul, abs_of_nonneg h0]
          · push Not at h0; rw [neg_one_mul, abs_of_neg h0]
        · simp [hij]
      have hTW : T * W = hT.cfc abs := by
        conv_lhs => rw [← cfc_id hT]
        rw [cfc_mul_cfc]; unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
          split_ifs with h0
          · rw [mul_one, abs_of_nonneg h0]
          · push Not at h0; rw [mul_neg_one, abs_of_neg h0]
        · simp [hij]
      have htr0 : (hT.cfc abs * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace = 0 := by
        have hzero : hρ'.cfc Real.sqrt * T + T * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) = 0 := by
          simp only [T, Matrix.mul_sub, Matrix.sub_mul, hcomm, hsq_eq]; abel
        have h1 : (W * (hρ'.cfc Real.sqrt * T + T * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ))).trace =
            (hT.cfc abs * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace := by
          rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
          have ha : (W * (hρ'.cfc Real.sqrt * T)).trace = (hT.cfc abs * hρ'.cfc Real.sqrt).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hTW]
          have hb : (W * (T * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ))).trace =
              (hT.cfc abs * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace := by
            rw [← Matrix.mul_assoc, hWT]
          rw [ha, hb]
        rw [← h1, hzero, Matrix.mul_zero, Matrix.trace_zero]
      have hle0 : frobSq T ≤ 0 := by
        rw [frobSq_isHermitian hT]
        let Ut := hT.eigenvectorUnitary
        have htr_re : (hT.cfc abs * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace.re =
            ∑ i : m, |hT.eigenvalues i| *
              (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
                (Ut : Matrix m m ℂ)) i i).re := by
          let Msum := hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ
          have h1 : (hT.cfc abs * Msum).trace =
              (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                ((star Ut : Matrix m m ℂ) * Msum * (Ut : Matrix m m ℂ))).trace := by
            unfold Matrix.IsHermitian.cfc
            rw [Unitary.conjStarAlgAut_apply]
            change (((Ut : Matrix m m ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                (star Ut : Matrix m m ℂ)) * Msum).trace = _
            have ha : ((Ut : Matrix m m ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                (star Ut : Matrix m m ℂ)) * Msum =
                (Ut : Matrix m m ℂ) * (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                  ((star Ut : Matrix m m ℂ) * Msum)) := by simp only [Matrix.mul_assoc]
            rw [ha, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
          change (hT.cfc abs * Msum).trace.re = _
          rw [h1, Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.diag_apply, Matrix.diagonal_mul, Msum]
        have hsum0 : (∑ i : m, |hT.eigenvalues i| *
            (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
              (Ut : Matrix m m ℂ)) i i).re) = 0 := by
          rw [← htr_re, htr0, Complex.zero_re]
        rw [← hsum0]
        refine Finset.sum_le_sum fun i _ => ?_
        have hdiag_quad : ∀ (X : Matrix m m ℂ),
            (((star Ut : Matrix m m ℂ) * X * (Ut : Matrix m m ℂ)) i i) =
            star (hT.eigenvectorBasis i).ofLp ⬝ᵥ (X *ᵥ (hT.eigenvectorBasis i).ofLp) := by
          intro X
          simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Ut, star_eq_conjTranspose,
            Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc,
            Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply, Complex.star_def]
          rw [Finset.sum_comm]
        have hA_psd : (hρ'.cfc Real.sqrt).PosSemidef := cfc_posSemidef hρ' (fun _ => Real.sqrt_nonneg _)
        have hAii : 0 ≤ (((star Ut : Matrix m m ℂ) * hρ'.cfc Real.sqrt * (Ut : Matrix m m ℂ)) i i).re := by
          rw [hdiag_quad _]; exact hA_psd.re_dotProduct_nonneg _
        have hBii : 0 ≤ (((star Ut : Matrix m m ℂ) * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          rw [hdiag_quad _]; exact hS_psd.re_dotProduct_nonneg _
        have hTii : (((star Ut : Matrix m m ℂ) * T * (Ut : Matrix m m ℂ)) i i).re = hT.eigenvalues i := by
          have hconj := hT.conjStarAlgAut_star_eigenvectorUnitary
          rw [Unitary.conjStarAlgAut_star_apply] at hconj
          simpa [Ut] using congr_arg Complex.re (congr_fun (congr_fun hconj i) i)
        have hadd : (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re =
            (((star Ut : Matrix m m ℂ) * hρ'.cfc Real.sqrt * (Ut : Matrix m m ℂ)) i i).re +
            (((star Ut : Matrix m m ℂ) * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          simp [Matrix.mul_add, Matrix.add_mul]
        have hsub : (((star Ut : Matrix m m ℂ) * T * (Ut : Matrix m m ℂ)) i i).re =
            (((star Ut : Matrix m m ℂ) * hρ'.cfc Real.sqrt * (Ut : Matrix m m ℂ)) i i).re -
            (((star Ut : Matrix m m ℂ) * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          simp [T, Matrix.mul_sub, Matrix.sub_mul]
        have habs_le : |hT.eigenvalues i| ≤
            (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          rw [hadd, ← hTii, hsub, abs_le]; constructor <;> linarith
        calc (hT.eigenvalues i) ^ 2 = |hT.eigenvalues i| * |hT.eigenvalues i| := by rw [← sq_abs, sq]
          _ ≤ _ := mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
      exact le_antisymm hle0 (frobSq_nonneg T)
    exact sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp huniq)
  have htr_ρ : frobSq (hρ.cfc Real.sqrt) = ρ.trace.re := by
    rw [frobSq_eq_trace_re, (isHermitian_cfc hρ Real.sqrt).eq, hsqrt_sq]
  have htr_ρ' : frobSq (hρ'.cfc Real.sqrt) = ρ.trace.re := by
    rw [hsqrt_ρ', frobSq_conj_unitary, htr_ρ]
  have hUZ_frob : frobSq ((U : Matrix m m ℂ) * Z) = ρ.trace.re := by
    rw [frobSq_mul_unitary_left, frobSq_eq_trace_mul_conjTranspose_re]
  have hZD_frob : frobSq (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ)) = ρ.trace.re := by
    rw [frobSq_mul_unitary_right, frobSq_eq_trace_mul_conjTranspose_re]
  have hcross : (((U : Matrix m m ℂ) * Z)ᴴ * (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))).trace.re =
      (Zᴴ * (U : Matrix m m ℂ) * Z * (D : Matrix r r ℂ)).trace.re := by
    have hconj : (((U : Matrix m m ℂ) * Z)ᴴ * (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))).trace.re =
        (((Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))ᴴ) * ((U : Matrix m m ℂ) * Z)).trace.re := by
      have : (((U : Matrix m m ℂ) * Z)ᴴ * (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ)))ᴴ =
          (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))ᴴ * ((U : Matrix m m ℂ) * Z) := by
        simp [conjTranspose_mul]
      rw [← this, trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [hconj, conjTranspose_mul]
    have hDstar : (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))ᴴ = (D : Matrix r r ℂ) := by
      rw [← star_eq_conjTranspose, Unitary.coe_star, star_star]
    rw [hDstar, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hps := powers_stormer_frobSq hρ'_psd hρ_psd
  have hps_expand : frobSq (hρ'.cfc Real.sqrt - hρ.cfc Real.sqrt) =
      2 * ρ.trace.re - 2 * (hρ.cfc Real.sqrt * hρ'.cfc Real.sqrt).trace.re := by
    rw [frobSq_sub_expand, htr_ρ', htr_ρ, (isHermitian_cfc hρ' Real.sqrt).eq,
      Matrix.trace_mul_comm (hρ'.cfc Real.sqrt)]
    ring
  rw [frobSq_sub_expand, hUZ_frob, hZD_frob, hcross]
  have hDC := hD C hC_op
  rw [htr_C, ← hsqrt_ρ'] at hDC
  linarith

/-! #### Weyl's Inequality and Rank-1 Eigenprojection Perturbation (Lemma 5.2) -/

/-- Ordered orthonormal eigenvector basis matching `hA.eigenvalues₀`. -/
private noncomputable def eigenvec₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n) :=
  hA.eigenvectorBasis.reindex (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

@[category API, AMS 5 11]
private lemma mulVec_eigenvec₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    A *ᵥ (eigenvec₀ hA j).ofLp = (hA.eigenvalues₀ j) • (eigenvec₀ hA j).ofLp := by
  have h := hA.mulVec_eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) j)
  simpa [eigenvec₀, Matrix.IsHermitian.eigenvalues] using h

/-- Weyl's inequality: for Hermitian matrices `H, H'`, the `j`-th sorted eigenvalues differ
by at most $\|H - H'\|_{\mathrm{op}}$. -/
@[category API, AMS 5 11]
private lemma weyl_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (j : Fin (Fintype.card n)) :
    |hH.eigenvalues₀ j - hH'.eigenvalues₀ j| ≤ opNormM (H - H') := by
  have hone_side : ∀ {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      hA.eigenvalues₀ j - hB.eigenvalues₀ j ≤ opNormM (A - B) := by
    intro A B hA hB
    let v := eigenvec₀ hA
    let w := eigenvec₀ hB
    let E : Submodule ℂ (EuclideanSpace ℂ n) :=
      Submodule.span ℂ ((fun i : {i : Fin (Fintype.card n) // i ≤ j} => v i.1) '' Set.univ)
    let F : Submodule ℂ (EuclideanSpace ℂ n) :=
      Submodule.span ℂ ((fun i : {i : Fin (Fintype.card n) // j ≤ i} => w i.1) '' Set.univ)
    have hE_dim : Module.finrank ℂ E = j.1 + 1 := by
      have hind : LinearIndependent ℂ (fun i : {i : Fin (Fintype.card n) // i ≤ j} => v i.1) :=
        v.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [show E = Submodule.span ℂ (Set.range (fun i : {i : Fin (Fintype.card n) // i ≤ j} => v i.1)) by
        simp [E]]
      rw [finrank_span_eq_card hind]
      have hcard : Fintype.card {i : Fin (Fintype.card n) // i ≤ j} = j.1 + 1 := by
        rw [Fintype.card_subtype]
        have : Finset.univ.filter (fun i : Fin (Fintype.card n) => i ≤ j) = Finset.Iic j := by
          ext i; simp
        rw [this, Fin.card_Iic]
      exact hcard
    have hF_dim : Module.finrank ℂ F = Fintype.card n - j.1 := by
      have hind : LinearIndependent ℂ (fun i : {i : Fin (Fintype.card n) // j ≤ i} => w i.1) :=
        w.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [show F = Submodule.span ℂ (Set.range (fun i : {i : Fin (Fintype.card n) // j ≤ i} => w i.1)) by
        simp [F]]
      rw [finrank_span_eq_card hind]
      have hcard : Fintype.card {i : Fin (Fintype.card n) // j ≤ i} = Fintype.card n - j.1 := by
        rw [Fintype.card_subtype]
        have : Finset.univ.filter (fun i : Fin (Fintype.card n) => j ≤ i) = Finset.Ici j := by
          ext i; simp
        rw [this, Fin.card_Ici]
      exact hcard
    have hsup_le : Module.finrank ℂ (E ⊔ F : Submodule ℂ (EuclideanSpace ℂ n)) ≤ Fintype.card n := by
      calc Module.finrank ℂ (E ⊔ F : Submodule ℂ (EuclideanSpace ℂ n))
          ≤ Module.finrank ℂ (EuclideanSpace ℂ n) := Submodule.finrank_le _
        _ = Fintype.card n := finrank_euclideanSpace
    have hinf_pos : 0 < Module.finrank ℂ (E ⊓ F : Submodule ℂ (EuclideanSpace ℂ n)) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq E F
      omega
    obtain ⟨⟨x, hxE, hxF⟩, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
    have hx_ne : x ≠ 0 := fun h => hx0 (Subtype.ext h)
    let u : EuclideanSpace ℂ n := (‖x‖⁻¹ : ℂ) • x
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
    have huE : u ∈ E := E.smul_mem _ hxE
    have huF : u ∈ F := F.smul_mem _ hxF
    have hquad_A : hA.eigenvalues₀ j ≤ (inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp))).re := by
      have hu_rep : u = ∑ i : Fin (Fintype.card n), v.repr u i • v i := (v.sum_repr u).symm
      have hzero : ∀ i : Fin (Fintype.card n), ¬(i ≤ j) → v.repr u i = 0 := by
        intro i hi
        rw [v.repr_apply_apply]
        have horth_E : ∀ y ∈ E, inner ℂ (v i) y = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
            (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hy
          rintro _ ⟨⟨k, hk⟩, -, rfl⟩
          rw [orthonormal_iff_ite.mp v.orthonormal i k, if_neg]
          intro heq; subst heq; exact hi hk
        exact horth_E u huE
      have hAu : WithLp.toLp 2 (A *ᵥ u.ofLp) =
          ∑ i : Fin (Fintype.card n), ((hA.eigenvalues₀ i : ℂ) * v.repr u i) • v i := by
        have h1 : A *ᵥ u.ofLp =
            ∑ i : Fin (Fintype.card n), ((hA.eigenvalues₀ i : ℂ) * v.repr u i) • (v i).ofLp := by
          conv_lhs => rw [hu_rep]
          have hlin : (∑ i : Fin (Fintype.card n), v.repr u i • v i).ofLp =
              ∑ i : Fin (Fintype.card n), v.repr u i • (v i).ofLp := by ext k; simp
          rw [hlin, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_smul, mulVec_eigenvec₀ hA i]
          ext k; simp [v, Complex.real_smul]; ring
        ext k; simpa using congr_fun h1 k
      have hinner : (inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp))).re =
          ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖v.repr u i‖ ^ 2 := by
        have h1 : inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp)) =
            inner ℂ (∑ i : Fin (Fintype.card n), v.repr u i • v i)
              (∑ i : Fin (Fintype.card n), ((hA.eigenvalues₀ i : ℂ) * v.repr u i) • v i) := by
          rw [← hu_rep, ← hAu]
        rw [h1, sum_inner, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        have hterm : ∀ k, inner ℂ (v.repr u i • v i) (((hA.eigenvalues₀ k : ℂ) * v.repr u k) • v k) =
            if i = k then (hA.eigenvalues₀ k : ℂ) * (star (v.repr u i) * v.repr u k) else 0 := by
          intro k
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp v.orthonormal i k]
          split_ifs
          · simp only [Complex.star_def]; ring
          · simp
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [mul_comm (star (v.repr u i)), mul_star_self_eq_norm_sq, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hsum1 : ∑ i : Fin (Fintype.card n), ‖v.repr u i‖ ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq (v.repr u)
        rw [v.repr.norm_map u, hu_norm, one_pow] at this
        exact this.symm
      rw [hinner]
      calc hA.eigenvalues₀ j = ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ j * ‖v.repr u i‖ ^ 2 := by
            rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖v.repr u i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i ≤ j
            · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hi) (sq_nonneg _)
            · simp [hzero i hi]
    have hquad_B : (inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp))).re ≤ hB.eigenvalues₀ j := by
      have hu_rep : u = ∑ i : Fin (Fintype.card n), w.repr u i • w i := (w.sum_repr u).symm
      have hzero : ∀ i : Fin (Fintype.card n), ¬(j ≤ i) → w.repr u i = 0 := by
        intro i hi
        rw [w.repr_apply_apply]
        have horth_F : ∀ y ∈ F, inner ℂ (w i) y = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
            (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hy
          rintro _ ⟨⟨k, hk⟩, -, rfl⟩
          rw [orthonormal_iff_ite.mp w.orthonormal i k, if_neg]
          intro heq; subst heq; exact hi hk
        exact horth_F u huF
      have hBu : WithLp.toLp 2 (B *ᵥ u.ofLp) =
          ∑ i : Fin (Fintype.card n), ((hB.eigenvalues₀ i : ℂ) * w.repr u i) • w i := by
        have h1 : B *ᵥ u.ofLp =
            ∑ i : Fin (Fintype.card n), ((hB.eigenvalues₀ i : ℂ) * w.repr u i) • (w i).ofLp := by
          conv_lhs => rw [hu_rep]
          have hlin : (∑ i : Fin (Fintype.card n), w.repr u i • w i).ofLp =
              ∑ i : Fin (Fintype.card n), w.repr u i • (w i).ofLp := by ext k; simp
          rw [hlin, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_smul, mulVec_eigenvec₀ hB i]
          ext k; simp [w, Complex.real_smul]; ring
        ext k; simpa using congr_fun h1 k
      have hinner : (inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp))).re =
          ∑ i : Fin (Fintype.card n), hB.eigenvalues₀ i * ‖w.repr u i‖ ^ 2 := by
        have h1 : inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp)) =
            inner ℂ (∑ i : Fin (Fintype.card n), w.repr u i • w i)
              (∑ i : Fin (Fintype.card n), ((hB.eigenvalues₀ i : ℂ) * w.repr u i) • w i) := by
          rw [← hu_rep, ← hBu]
        rw [h1, sum_inner, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        have hterm : ∀ k, inner ℂ (w.repr u i • w i) (((hB.eigenvalues₀ k : ℂ) * w.repr u k) • w k) =
            if i = k then (hB.eigenvalues₀ k : ℂ) * (star (w.repr u i) * w.repr u k) else 0 := by
          intro k
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp w.orthonormal i k]
          split_ifs
          · simp only [Complex.star_def]; ring
          · simp
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [mul_comm (star (w.repr u i)), mul_star_self_eq_norm_sq, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hsum1 : ∑ i : Fin (Fintype.card n), ‖w.repr u i‖ ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq (w.repr u)
        rw [w.repr.norm_map u, hu_norm, one_pow] at this
        exact this.symm
      rw [hinner]
      calc ∑ i : Fin (Fintype.card n), hB.eigenvalues₀ i * ‖w.repr u i‖ ^ 2
          ≤ ∑ i : Fin (Fintype.card n), hB.eigenvalues₀ j * ‖w.repr u i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : j ≤ i
            · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hi) (sq_nonneg _)
            · simp [hzero i hi]
        _ = hB.eigenvalues₀ j := by rw [← Finset.mul_sum, hsum1, mul_one]
    have hdiff : (inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp))).re -
        (inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp))).re =
        (inner ℂ u (WithLp.toLp 2 ((A - B) *ᵥ u.ofLp))).re := by
      rw [← Complex.sub_re, ← inner_sub_right]
      congr 2; ext k; simp [Matrix.sub_mulVec]
    calc hA.eigenvalues₀ j - hB.eigenvalues₀ j
        ≤ (inner ℂ u (WithLp.toLp 2 ((A - B) *ᵥ u.ofLp))).re := by linarith
      _ ≤ ‖inner ℂ u (WithLp.toLp 2 ((A - B) *ᵥ u.ofLp))‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖WithLp.toLp 2 ((A - B) *ᵥ u.ofLp)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (opNormM (A - B) * 1) := by
          rw [hu_norm, one_mul, one_mul]
          simpa [hu_norm] using norm_toLp_mulVec_le (A - B) u
      _ = opNormM (A - B) := by ring
  rw [abs_le]
  constructor
  · have := hone_side hH' hH
    rw [← opNormM_neg (H' - H), neg_sub] at this
    linarith
  · exact hone_side hH hH'

/-- Rank-1 orthogonal projection $v v^*$ onto a unit vector $v$. -/
private def rankOneProj {n : Type*} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i k => v i * star (v k)

/-- Rank-1 eigenprojection onto the `j`-th sorted eigenvector of `H`. -/
private noncomputable def eigenproj₀ {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : Fin (Fintype.card n)) : Matrix n n ℂ :=
  rankOneProj (eigenvec₀ hH j).ofLp

@[category API, AMS 5 11]
private lemma eigenproj₀_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : Fin (Fintype.card n)) :
    (eigenproj₀ hH j).IsHermitian := by
  ext i k; simp [eigenproj₀, rankOneProj, mul_comm]

@[category API, AMS 5 11]
private lemma eigenproj₀_opNormM_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : Fin (Fintype.card n)) :
    opNormM (eigenproj₀ hH j) ≤ 1 := by
  apply opNormM_le_of_bound zero_le_one
  intro x
  let v := eigenvec₀ hH j
  have hv : ‖v‖ = 1 := (eigenvec₀ hH).orthonormal.1 j
  have hmul : WithLp.toLp 2 (eigenproj₀ hH j *ᵥ x.ofLp) = (inner ℂ v x) • v := by
    ext k
    simp only [Matrix.mulVec, dotProduct, eigenproj₀, rankOneProj,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [v, Pi.star_apply, Complex.star_def]; ring
  rw [hmul, norm_smul, hv, mul_one, one_mul]
  calc ‖inner ℂ v x‖ ≤ ‖v‖ * ‖x‖ := norm_inner_le_norm _ _
    _ = ‖x‖ := by rw [hv, one_mul]

/-- Lemma 5.2 (Davis–Kahan rank-1 eigenprojection perturbation): if eigenvalue `j` of `H`
is separated from all other eigenvalues of `H` by at least `γ > 0`, then
$\|P_j(H) - P_j(H')\|_{\mathrm{op}} \le \frac{8}{\gamma} \|H - H'\|_{\mathrm{op}}$. -/
@[category API, AMS 5 11]
private lemma eigenproj₀_perturbation {n : Type*} [Fintype n] [DecidableEq n]
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (j : Fin (Fintype.card n)) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ k : Fin (Fintype.card n), k ≠ j → γ ≤ |hH.eigenvalues₀ k - hH.eigenvalues₀ j|) :
    opNormM (eigenproj₀ hH j - eigenproj₀ hH' j) ≤ 8 * opNormM (H - H') / γ := by
  let P := eigenproj₀ hH j
  let P' := eigenproj₀ hH' j
  by_cases hbig : γ / 4 ≤ opNormM (H - H')
  · have h2 : opNormM (P - P') ≤ 2 := by
      calc opNormM (P - P') ≤ opNormM P + opNormM P' := opNormM_sub_le P P'
        _ ≤ 1 + 1 := add_le_add (eigenproj₀_opNormM_le_one hH j) (eigenproj₀_opNormM_le_one hH' j)
        _ = 2 := by norm_num
    have h8 : 2 ≤ 8 * opNormM (H - H') / γ := by
      rw [le_div_iff₀ hγ]; linarith
    exact h2.trans h8
  · push Not at hbig
    -- Helper: bound `opNormM ((1 - P_B) * P_A)` when `|μ_k - λ_j| ≥ 3γ/4` for all `k ≠ j`.
    have hcross : ∀ {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
        (∀ k : Fin (Fintype.card n), k ≠ j → 3 * γ / 4 ≤ |hB.eigenvalues₀ k - hA.eigenvalues₀ j|) →
        opNormM ((1 - eigenproj₀ hB j) * eigenproj₀ hA j) ≤ 4 / (3 * γ) * opNormM (A - B) := by
      intro A B hA hB hsep
      let PA := eigenproj₀ hA j
      let QB := 1 - eigenproj₀ hB j
      let lam := hA.eigenvalues₀ j
      apply opNormM_le_of_bound (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (opNormM_nonneg _))
      intro x
      set y : EuclideanSpace ℂ n := WithLp.toLp 2 ((QB * PA) *ᵥ x.ofLp)
      let w := eigenvec₀ hB
      -- `y` is orthogonal to `w j`:
      have hy_j : w.repr y j = 0 := by
        rw [w.repr_apply_apply]
        have hQB : WithLp.toLp 2 (QB *ᵥ (WithLp.toLp 2 (PA *ᵥ x.ofLp)).ofLp) =
            WithLp.toLp 2 (PA *ᵥ x.ofLp) - (inner ℂ (w j) (WithLp.toLp 2 (PA *ᵥ x.ofLp))) • w j := by
          ext k
          simp only [QB, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
          change (PA *ᵥ x.ofLp) k - (eigenproj₀ hB j *ᵥ (PA *ᵥ x.ofLp)) k =
            (PA *ᵥ x.ofLp) k - ((PA *ᵥ x.ofLp) ⬝ᵥ star (w j).ofLp) * (w j).ofLp k
          congr 1
          simp only [eigenproj₀, rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [w, Pi.star_apply, Complex.star_def]; ring
        have hy_eq : y = WithLp.toLp 2 (QB *ᵥ (WithLp.toLp 2 (PA *ᵥ x.ofLp)).ofLp) := by
          ext k; simp [y, Matrix.mulVec_mulVec]
        rw [hy_eq, hQB, inner_sub_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, w.orthonormal.1 j]
        simp
      -- Lower bound `‖(B - lam • 1) y‖ ≥ (3γ/4) ‖y‖`:
      have hlow : (3 * γ / 4) * ‖y‖ ≤ ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ := by
        have hsq : (3 * γ / 4) ^ 2 * ‖y‖ ^ 2 ≤ ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ ^ 2 := by
          have hy_rep : y = ∑ k : Fin (Fintype.card n), w.repr y k • w k := (w.sum_repr y).symm
          have hBy : WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp) =
              ∑ k : Fin (Fintype.card n), (((hB.eigenvalues₀ k - lam : ℝ) : ℂ) * w.repr y k) • w k := by
            have h1 : (B - (lam : ℂ) • 1) *ᵥ y.ofLp =
                ∑ k : Fin (Fintype.card n), (((hB.eigenvalues₀ k - lam : ℝ) : ℂ) * w.repr y k) • (w k).ofLp := by
              conv_lhs => rw [hy_rep]
              have hlin : (∑ k : Fin (Fintype.card n), w.repr y k • w k).ofLp =
                  ∑ k : Fin (Fintype.card n), w.repr y k • (w k).ofLp := by ext i; simp
              rw [hlin, Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                mulVec_eigenvec₀ hB k]
              ext i; simp [Complex.real_smul]; ring
            ext i; simpa using congr_fun h1 i
          have hnorm_By : ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ ^ 2 =
              ∑ k : Fin (Fintype.card n), (hB.eigenvalues₀ k - lam) ^ 2 * ‖w.repr y k‖ ^ 2 := by
            rw [← w.repr.norm_map (WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)), EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hBy, w.repr_apply_apply, inner_sum]
            have ht : ∀ t, inner ℂ (w k) ((((hB.eigenvalues₀ t - lam : ℝ) : ℂ) * w.repr y t) • w t) =
                if k = t then (((hB.eigenvalues₀ t - lam : ℝ) : ℂ) * w.repr y t) else 0 := by
              intro t; rw [inner_smul_right, orthonormal_iff_ite.mp w.orthonormal k t]
              split_ifs <;> simp
            simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          have hny : ‖y‖ ^ 2 = ∑ k : Fin (Fintype.card n), ‖w.repr y k‖ ^ 2 := by
            rw [← w.repr.norm_map y, EuclideanSpace.norm_sq_eq]
          rw [hnorm_By, hny, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hkj : k = j
          · subst hkj; simp [hy_j]
          · have hsk := hsep k hkj
            have hsqk : (3 * γ / 4) ^ 2 ≤ (hB.eigenvalues₀ k - lam) ^ 2 := by
              dsimp only [lam]
              rw [← sq_abs (hB.eigenvalues₀ k - hA.eigenvalues₀ j)]
              nlinarith [abs_nonneg (hB.eigenvalues₀ k - hA.eigenvalues₀ j)]
            exact mul_le_mul_of_nonneg_right hsqk (sq_nonneg _)
        nlinarith [norm_nonneg y, norm_nonneg (WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)),
          show 0 ≤ 3 * γ / 4 by linarith]
      -- Commutator identity: `(B - lam • 1) * QB * PA = QB * (B - A) * PA`!
      have hid : (B - (lam : ℂ) • 1) * (QB * PA) = QB * (B - A) * PA := by
        have hB_comm : (B - (lam : ℂ) • 1) * QB = QB * (B - (lam : ℂ) • 1) := by
          have hBP : B * eigenproj₀ hB j = eigenproj₀ hB j * B := by
            have h1 : B * eigenproj₀ hB j = (hB.eigenvalues₀ j : ℂ) • eigenproj₀ hB j := by
              ext i k
              have hcol := congr_fun (mulVec_eigenvec₀ hB j) i
              simp only [Matrix.mul_apply, eigenproj₀, rankOneProj, Matrix.of_apply,
                Matrix.smul_apply, smul_eq_mul]
              calc ∑ t : n, B i t * (w j t * star (w j k))
                  = (∑ t : n, B i t * w j t) * star (w j k) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
                _ = (hB.eigenvalues₀ j : ℂ) * w j i * star (w j k) := by
                    simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using congr_arg (· * star (w j k)) hcol
                _ = _ := by ring
            have h2 : eigenproj₀ hB j * B = (hB.eigenvalues₀ j : ℂ) • eigenproj₀ hB j := by
              have := congr_arg Matrix.conjTranspose h1
              rw [conjTranspose_mul, hB.eq, conjTranspose_smul, (eigenproj₀_isHermitian hB j).eq,
                Complex.star_def, Complex.conj_ofReal] at this
              exact this
            rw [h1, h2]
          simp only [QB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.smul_mul, Matrix.mul_smul, hBP, smul_sub]
          abel
        have hAPA : (A - (lam : ℂ) • 1) * PA = 0 := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
          ext i k
          have hcol := congr_fun (mulVec_eigenvec₀ hA j) i
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.zero_apply, PA, eigenproj₀, rankOneProj, Matrix.of_apply]
          have hsum : ∑ t : n, A i t * ((eigenvec₀ hA j).ofLp t * star ((eigenvec₀ hA j).ofLp k)) =
              (lam : ℂ) * ((eigenvec₀ hA j).ofLp i * star ((eigenvec₀ hA j).ofLp k)) := by
            calc ∑ t : n, A i t * ((eigenvec₀ hA j).ofLp t * star ((eigenvec₀ hA j).ofLp k))
                = (∑ t : n, A i t * (eigenvec₀ hA j).ofLp t) * star ((eigenvec₀ hA j).ofLp k) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
              _ = (lam : ℂ) * (eigenvec₀ hA j).ofLp i * star ((eigenvec₀ hA j).ofLp k) := by
                  simpa [Matrix.mulVec, dotProduct, Complex.real_smul, lam] using
                    congr_arg (· * star ((eigenvec₀ hA j).ofLp k)) hcol
              _ = _ := by ring
          rw [hsum, sub_self]
        calc (B - (lam : ℂ) • 1) * (QB * PA)
            = ((B - (lam : ℂ) • 1) * QB) * PA := by rw [Matrix.mul_assoc]
          _ = QB * ((B - (lam : ℂ) • 1) * PA) := by rw [hB_comm, Matrix.mul_assoc]
          _ = QB * ((B - A) * PA + (A - (lam : ℂ) • 1) * PA) := by
              congr 1; rw [← Matrix.add_mul]; congr 1; abel
          _ = QB * (B - A) * PA := by rw [hAPA, add_zero, Matrix.mul_assoc]
      have hQB_op : opNormM QB ≤ 1 := by
        apply opNormM_le_of_bound zero_le_one
        intro z
        rw [one_mul]
        have hQz : WithLp.toLp 2 (QB *ᵥ z.ofLp) = z - (inner ℂ (w j) z) • w j := by
          have hsub : QB *ᵥ z.ofLp = z.ofLp - eigenproj₀ hB j *ᵥ z.ofLp := by
            rw [show QB = 1 - eigenproj₀ hB j from rfl, Matrix.sub_mulVec, Matrix.one_mulVec]
          rw [hsub]
          ext k
          simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            eigenproj₀, rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply,
            EuclideanSpace.inner_eq_star_dotProduct]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [w, Pi.star_apply, Complex.star_def]; ring
        have hsq : ‖WithLp.toLp 2 (QB *ᵥ z.ofLp)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [hQz, norm_sub_sq (𝕜 := ℂ)]
          have hnorm_w : ‖(inner ℂ (w j) z) • w j‖ ^ 2 = ‖inner ℂ (w j) z‖ ^ 2 := by
            rw [norm_smul, w.orthonormal.1 j, mul_one]
          have hre_in : RCLike.re (inner ℂ z ((inner ℂ (w j) z) • w j)) = ‖inner ℂ (w j) z‖ ^ 2 := by
            rw [inner_smul_right, ← inner_conj_symm (w j) z]
            change (star (inner ℂ z (w j)) * inner ℂ z (w j)).re = ‖star (inner ℂ z (w j))‖ ^ 2
            rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re, norm_star]
          rw [hnorm_w, hre_in]
          nlinarith [sq_nonneg ‖inner ℂ (w j) z‖]
        nlinarith [norm_nonneg (WithLp.toLp 2 (QB *ᵥ z.ofLp)), norm_nonneg z]
      have hup : ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ ≤ opNormM (A - B) * ‖x‖ := by
        have hy_eq : (B - (lam : ℂ) • 1) *ᵥ y.ofLp = (QB * (B - A) * PA) *ᵥ x.ofLp := by
          change (B - (lam : ℂ) • 1) *ᵥ ((QB * PA) *ᵥ x.ofLp) = _
          rw [Matrix.mulVec_mulVec, hid]
        rw [hy_eq]
        have hop_prod : opNormM (QB * (B - A) * PA) ≤ opNormM (A - B) := by
          have h1 : opNormM (QB * (B - A)) ≤ opNormM (B - A) := by
            calc opNormM (QB * (B - A)) ≤ opNormM QB * opNormM (B - A) := opNormM_mul_le _ _
              _ ≤ 1 * opNormM (B - A) := mul_le_mul_of_nonneg_right hQB_op (opNormM_nonneg _)
              _ = opNormM (B - A) := one_mul _
          calc opNormM (QB * (B - A) * PA)
              ≤ opNormM (QB * (B - A)) * opNormM PA := opNormM_mul_le _ _
            _ ≤ opNormM (B - A) * 1 :=
                mul_le_mul h1 (eigenproj₀_opNormM_le_one hA j) (opNormM_nonneg _) (opNormM_nonneg _)
            _ = opNormM (A - B) := by rw [mul_one, ← opNormM_neg (B - A), neg_sub]
        exact (norm_toLp_mulVec_le _ x).trans (mul_le_mul_of_nonneg_right hop_prod (norm_nonneg x))
      have h3 : (3 * γ / 4) * ‖y‖ ≤ opNormM (A - B) * ‖x‖ := hlow.trans hup
      have hdiv : ‖y‖ ≤ 4 / (3 * γ) * opNormM (A - B) * ‖x‖ := by
        have hpos3 : 0 < 3 * γ / 4 := by linarith
        have := (le_div_iff₀ hpos3).mpr (by linarith : ‖y‖ * (3 * γ / 4) ≤ opNormM (A - B) * ‖x‖)
        calc ‖y‖ ≤ opNormM (A - B) * ‖x‖ / (3 * γ / 4) := this
          _ = 4 / (3 * γ) * opNormM (A - B) * ‖x‖ := by field_simp
      exact hdiv
    have hsep1 : ∀ k, k ≠ j → 3 * γ / 4 ≤ |hH'.eigenvalues₀ k - hH.eigenvalues₀ j| := by
      intro k hkj
      have hw := weyl_eigenvalues₀ hH' hH k
      rw [← opNormM_neg (H' - H), neg_sub] at hw
      have hg := hgap k hkj
      have htri : |hH.eigenvalues₀ k - hH.eigenvalues₀ j| ≤
          |hH'.eigenvalues₀ k - hH.eigenvalues₀ j| + |hH'.eigenvalues₀ k - hH.eigenvalues₀ k| := by
        have : hH.eigenvalues₀ k - hH.eigenvalues₀ j =
            (hH'.eigenvalues₀ k - hH.eigenvalues₀ j) - (hH'.eigenvalues₀ k - hH.eigenvalues₀ k) := by ring
        rw [this]; exact abs_sub _ _
      linarith
    have hsep2 : ∀ k, k ≠ j → 3 * γ / 4 ≤ |hH.eigenvalues₀ k - hH'.eigenvalues₀ j| := by
      intro k hkj
      have hw := weyl_eigenvalues₀ hH hH' j
      have hg := hgap k hkj
      have htri : |hH.eigenvalues₀ k - hH.eigenvalues₀ j| ≤
          |hH.eigenvalues₀ k - hH'.eigenvalues₀ j| + |hH.eigenvalues₀ j - hH'.eigenvalues₀ j| := by
        have : hH.eigenvalues₀ k - hH.eigenvalues₀ j =
            (hH.eigenvalues₀ k - hH'.eigenvalues₀ j) - (hH.eigenvalues₀ j - hH'.eigenvalues₀ j) := by ring
        rw [this]; exact abs_sub _ _
      linarith
    have h1 := hcross hH hH' hsep1
    have h2 := hcross hH' hH hsep2
    rw [← opNormM_neg (H' - H), neg_sub] at h2
    have hdiff_id : P - P' = P * (1 - P') - (1 - P) * P' := by
      simp [Matrix.mul_sub, Matrix.sub_mul]
    have hP1 : opNormM (P * (1 - P')) = opNormM ((1 - P') * P) := by
      rw [← opNormM_conjTranspose (P * (1 - P')), conjTranspose_mul,
        conjTranspose_sub, conjTranspose_one, (eigenproj₀_isHermitian hH j).eq,
        (eigenproj₀_isHermitian hH' j).eq]
    calc opNormM (P - P')
        = opNormM (P * (1 - P') - (1 - P) * P') := by rw [hdiff_id]
      _ ≤ opNormM (P * (1 - P')) + opNormM ((1 - P) * P') := opNormM_sub_le _ _
      _ = opNormM ((1 - P') * P) + opNormM ((1 - P) * P') := by rw [hP1]
      _ ≤ 4 / (3 * γ) * opNormM (H - H') + 4 / (3 * γ) * opNormM (H - H') := add_le_add h1 h2
      _ ≤ 8 * opNormM (H - H') / γ := by
          have hnn := opNormM_nonneg (H - H')
          have heq : 4 / (3 * γ) * opNormM (H - H') + 4 / (3 * γ) * opNormM (H - H') =
              (8 / 3) * (opNormM (H - H') / γ) := by field_simp; ring
          have heq2 : 8 * opNormM (H - H') / γ = 8 * (opNormM (H - H') / γ) := by ring
          rw [heq, heq2]
          exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hnn hγ.le)

end HermitianMatrixToolbox

/-! ### Section 3: Near-Equality Stability (Appendix A)

We establish Wrigley's Appendix A stability theorem directly in reflected coordinates:
if a 1-bounded function `f : 𝔽ₚⁿ × 𝔽ₚⁿ → ℂ` (for an odd prime `p ≠ 2`) has directional
cube average `cubeAvg f` close to `1`, then `f` is close in `L²` to a structured test phase
`u x * v y * w (x - y) * ZMod.stdAddChar (B x y)`.
We also prove the coset-product restriction (Corollary A.4) for any subspace `H ≤ 𝔽ₚⁿ`. -/
section NearEqualityStability

open scoped BigOperators Matrix ComplexOrder

/-! #### Character and Phase Helpers -/

@[category API, AMS 5 11]
private lemma norm_stdAddChar {p : ℕ} [NeZero p] (a : ZMod p) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have h : (2 * ↑Real.pi * Complex.I * ↑a.val / ↑p : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

@[category API, AMS 5 11]
private lemma star_stdAddChar {p : ℕ} [NeZero p] (a : ZMod p) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv]
  have h1 : ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
    rw [mul_star_self_eq_norm_sq, norm_stdAddChar]; simp
  have hne : ZMod.stdAddChar a ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (by rw [h1, mul_inv_cancel₀ hne])

@[category API, AMS 5 11]
private lemma stdAddChar_injective {p : ℕ} [NeZero p] :
    Function.Injective (ZMod.stdAddChar (N := p)) := by
  intro a b hab
  have hsub : ZMod.stdAddChar (a - b) = 1 := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hab]
    have hne : ZMod.stdAddChar b ≠ 0 := by
      intro h0; have := norm_stdAddChar b; rw [h0, norm_zero] at this; norm_num at this
    exact mul_inv_cancel₀ hne
  have h0 := (ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p (a - b) |>.mp hsub
  exact sub_eq_zero.mp h0

@[category API, AMS 5 11]
private lemma exists_stdAddChar_of_pow_eq_one {p : ℕ} [NeZero p] {z : ℂ} (hz : z ^ p = 1) :
    ∃! a : ZMod p, ZMod.stdAddChar a = z := by
  have hp : p ≠ 0 := NeZero.ne p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hnorm : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ p = 1 := by rw [← norm_pow, hz, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ p < 1 ^ p := pow_lt_pow_left₀ hlt (norm_nonneg z) hp
      rw [one_pow] at this; linarith
    · have : 1 ^ p < ‖z‖ ^ p := pow_lt_pow_left₀ hgt zero_le_one hp
      rw [one_pow] at this; linarith
  have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    simpa [hnorm] using this
  have hexp_p : Complex.exp (((p : ℂ) * (z.arg : ℂ)) * Complex.I) = 1 := by
    rw [mul_assoc, Complex.exp_nat_mul, hexp, hz]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_p
  have harg : (z.arg : ℂ) * Complex.I = 2 * ↑Real.pi * Complex.I * ↑k / ↑p := by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    apply mul_left_cancel₀ hpC
    calc (p : ℂ) * ((z.arg : ℂ) * Complex.I)
        = ((p : ℂ) * (z.arg : ℂ)) * Complex.I := by ring
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
      _ = (p : ℂ) * (2 * ↑Real.pi * Complex.I * ↑k / ↑p) := by field_simp
  refine ⟨(k : ZMod p), ?_, fun a ha => stdAddChar_injective (ha.trans ?_.symm)⟩
  · dsimp only; rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ← harg, hexp]
  · rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ← harg, hexp]

/-- Elementary chord-to-arc bound on the unit circle: `|z.arg| ≤ 2 * ‖1 - z‖` whenever `‖z‖ = 1`. -/
@[category API, AMS 5 11]
private lemma abs_arg_le_two_mul_norm_one_sub {z : ℂ} (hz : ‖z‖ = 1) :
    |z.arg| ≤ 2 * ‖1 - z‖ := by
  set θ := z.arg
  have hexp : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    simpa [hz, θ] using this.symm
  have hθ_le : |θ| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hchord : ‖1 - z‖ = 2 * |Real.sin (θ / 2)| := by
    have hsq : ‖1 - z‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [hexp, Complex.exp_mul_I]
      have hre : (1 - (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I)).re = 1 - Real.cos θ := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : (1 - (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I)).im = -Real.sin θ := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rwa [h2] at this
      have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hcos, hsin, mul_pow, sq_abs]
      nlinarith
    have h0 : 0 ≤ ‖1 - z‖ := norm_nonneg _
    have h1 : 0 ≤ 2 * |Real.sin (θ / 2)| := mul_nonneg (by norm_num) (abs_nonneg _)
    nlinarith
  have hsin_lb : (2 / Real.pi) * (|θ| / 2) ≤ |Real.sin (θ / 2)| := by
    have h1 : 0 ≤ |θ| / 2 := by positivity
    have h2 : |θ| / 2 ≤ Real.pi / 2 := by linarith
    have hml := Real.mul_le_sin h1 h2
    have habs_sin : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
      have hθ_bd := abs_le.mp hθ_le
      have hpi_pos := Real.pi_pos
      rcases le_total 0 θ with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      · rw [abs_of_nonpos hneg, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]
        have hle0 : Real.sin (θ / 2) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(θ / 2)) (by linarith) (by linarith)
          rw [Real.sin_neg] at this; linarith
        rw [abs_of_nonpos hle0]
    rw [habs_sin]
    exact hml
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h3 : (2 / Real.pi) * |θ| ≤ ‖1 - z‖ := by
    rw [hchord]
    have : (2 / Real.pi) * |θ| = 2 * ((2 / Real.pi) * (|θ| / 2)) := by ring
    linarith
  have h4 : |θ| ≤ (Real.pi / 2) * ‖1 - z‖ := by
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.pi / 2 by positivity)
    have hcancel : Real.pi / 2 * (2 / Real.pi * |θ|) = |θ| := by field_simp
    linarith
  have h5 : (Real.pi / 2) * ‖1 - z‖ ≤ 2 * ‖1 - z‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

@[category API, AMS 5 11]
private lemma norm_one_sub_exp_mul_I_le (x : ℝ) :
    ‖1 - Complex.exp ((x : ℂ) * Complex.I)‖ ≤ |x| := by
  have hchord : ‖1 - Complex.exp ((x : ℂ) * Complex.I)‖ = 2 * |Real.sin (x / 2)| := by
    have hsq : ‖1 - Complex.exp ((x : ℂ) * Complex.I)‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
      rw [Complex.exp_mul_I]
      have hre : (1 - (Complex.cos ↑x + Complex.sin ↑x * Complex.I)).re = 1 - Real.cos x := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : (1 - (Complex.cos ↑x + Complex.sin ↑x * Complex.I)).im = -Real.sin x := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        have := Real.cos_two_mul' (x / 2)
        have h2 : 2 * (x / 2) = x := by ring
        rw [h2] at this
        linarith [Real.sin_sq_add_cos_sq (x / 2)]
      have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
        have := Real.sin_two_mul (x / 2)
        have h2 : 2 * (x / 2) = x := by ring
        rwa [h2] at this
      rw [hcos, hsin, mul_pow, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
    nlinarith [norm_nonneg (1 - Complex.exp ((x : ℂ) * Complex.I)), abs_nonneg (Real.sin (x / 2))]
  rw [hchord]
  have habs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  linarith

/-! #### Lemma A.2: Correcting an Approximate Scalar 2-Cocycle -/

/-- Multiplicative 2-cocycle defect $(\partial F)(a,b,c) = F(b,c) F(a, b+c) \overline{F(a+b,c) F(a,b)}$. -/
private def cocycleDefect {G : Type*} [AddCommGroup G] (F : G → G → ℂ) (a b c : G) : ℂ :=
  F b c * F a (b + c) * star (F (a + b) c) * star (F a b)

/-- Normalized Hilbert–Schmidt squared norm $N^{-1} \|A\|_F^2$ on `Matrix G G ℂ`. -/
private noncomputable def nFrobSq {G : Type*} [Fintype G] (A : Matrix G G ℂ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * frobSq A

/-- Normalized Hilbert–Schmidt norm $\sqrt{N^{-1} \|A\|_F^2}$ on `Matrix G G ℂ`. -/
private noncomputable def nFrobNorm {G : Type*} [Fintype G] (A : Matrix G G ℂ) : ℝ :=
  Real.sqrt (nFrobSq A)

@[category API, AMS 5 11]
private lemma nFrobSq_nonneg {G : Type*} [Fintype G] (A : Matrix G G ℂ) : 0 ≤ nFrobSq A :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobSq_nonneg A)

@[category API, AMS 5 11]
private lemma nFrobNorm_nonneg {G : Type*} [Fintype G] (A : Matrix G G ℂ) : 0 ≤ nFrobNorm A :=
  Real.sqrt_nonneg _

@[category API, AMS 5 11]
private lemma nFrobNorm_sq {G : Type*} [Fintype G] (A : Matrix G G ℂ) :
    nFrobNorm A ^ 2 = nFrobSq A :=
  Real.sq_sqrt (nFrobSq_nonneg A)

@[category API, AMS 5 11]
private lemma nFrobNorm_add_le {G : Type*} [Fintype G] (A B : Matrix G G ℂ) :
    nFrobNorm (A + B) ≤ nFrobNorm A + nFrobNorm B := by
  unfold nFrobNorm nFrobSq
  have h := frobNorm_add_le A B
  rw [Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), ← mul_add]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

@[category API, AMS 5 11]
private lemma nFrobNorm_sub_le {G : Type*} [Fintype G] (A B C : Matrix G G ℂ) :
    nFrobNorm (A - C) ≤ nFrobNorm (A - B) + nFrobNorm (B - C) := by
  have : A - C = (A - B) + (B - C) := by abel
  rw [this]; exact nFrobNorm_add_le _ _

@[category API, AMS 5 11]
private lemma nFrobSq_smul {G : Type*} [Fintype G] (c : ℂ) (A : Matrix G G ℂ) :
    nFrobSq (c • A) = ‖c‖ ^ 2 * nFrobSq A := by
  unfold nFrobSq frobSq
  have h : ∑ i : G, ∑ j : G, ‖(c • A) i j‖ ^ 2 = ‖c‖ ^ 2 * ∑ i : G, ∑ j : G, ‖A i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_pow]
  rw [h]; ring

@[category API, AMS 5 11]
private lemma nFrobNorm_smul {G : Type*} [Fintype G] (c : ℂ) (A : Matrix G G ℂ) :
    nFrobNorm (c • A) = ‖c‖ * nFrobNorm A := by
  unfold nFrobNorm
  rw [nFrobSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

@[category API, AMS 5 11]
private lemma nFrobSq_mul_unitary_left {G : Type*} [Fintype G] [DecidableEq G]
    (U : Matrix.unitaryGroup G ℂ) (A : Matrix G G ℂ) :
    nFrobSq ((U : Matrix G G ℂ) * A) = nFrobSq A := by
  unfold nFrobSq; rw [frobSq_mul_unitary_left]

@[category API, AMS 5 11]
private lemma nFrobSq_mul_unitary_right {G : Type*} [Fintype G] [DecidableEq G]
    (A : Matrix G G ℂ) (U : Matrix.unitaryGroup G ℂ) :
    nFrobSq (A * (U : Matrix G G ℂ)) = nFrobSq A := by
  unfold nFrobSq; rw [frobSq_mul_unitary_right]

@[category API, AMS 5 11]
private lemma nFrobNorm_mul_unitary_left {G : Type*} [Fintype G] [DecidableEq G]
    (U : Matrix.unitaryGroup G ℂ) (A : Matrix G G ℂ) :
    nFrobNorm ((U : Matrix G G ℂ) * A) = nFrobNorm A := by
  unfold nFrobNorm; rw [nFrobSq_mul_unitary_left]

@[category API, AMS 5 11]
private lemma nFrobNorm_mul_unitary_right {G : Type*} [Fintype G] [DecidableEq G]
    (A : Matrix G G ℂ) (U : Matrix.unitaryGroup G ℂ) :
    nFrobNorm (A * (U : Matrix G G ℂ)) = nFrobNorm A := by
  unfold nFrobNorm; rw [nFrobSq_mul_unitary_right]

@[category API, AMS 5 11]
private lemma nFrobSq_unitary {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (U : Matrix.unitaryGroup G ℂ) : nFrobSq (U : Matrix G G ℂ) = 1 := by
  unfold nFrobSq
  rw [frobSq_eq_trace_re, show (U : Matrix G G ℂ)ᴴ * (U : Matrix G G ℂ) = 1 from Unitary.coe_star_mul_self U]
  simp [Matrix.trace, Fintype.card_ne_zero]

@[category API, AMS 5 11]
private lemma nFrobNorm_unitary {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (U : Matrix.unitaryGroup G ℂ) : nFrobNorm (U : Matrix G G ℂ) = 1 := by
  unfold nFrobNorm; rw [nFrobSq_unitary, Real.sqrt_one]

/-- Optimal unit-modulus phase minimizing `‖A - ζ • B‖_nHS` for unitaries `A, B`. -/
private noncomputable def optPhase {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : ℂ :=
  let t := ((A : Matrix G G ℂ)ᴴ * (B : Matrix G G ℂ)).trace
  if t = 0 then 1 else star (t / (‖t‖ : ℂ))

@[category API, AMS 5 11]
private lemma norm_optPhase {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : ‖optPhase A B‖ = 1 := by
  unfold optPhase
  dsimp only
  split_ifs with ht
  · simp
  · rw [norm_star, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr ht)]

/-- Projective normalized Hilbert–Schmidt distance `d(A, B) = min_{ζ ∈ T} ‖A - ζ B‖_nHS`. -/
private noncomputable def projDist {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : ℝ :=
  nFrobNorm ((A : Matrix G G ℂ) - optPhase A B • (B : Matrix G G ℂ))

@[category API, AMS 5 11]
private lemma projDist_nonneg {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : 0 ≤ projDist A B :=
  nFrobNorm_nonneg _

@[category API, AMS 5 11]
private lemma projDist_le_nFrobNorm {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    projDist A B ≤ nFrobNorm ((A : Matrix G G ℂ) - ζ • (B : Matrix G G ℂ)) := by
  unfold projDist nFrobNorm
  apply Real.sqrt_le_sqrt
  unfold nFrobSq
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [frobSq_sub_expand, frobSq_sub_expand]
  have hsmul1 : frobSq (optPhase A B • (B : Matrix G G ℂ)) = frobSq (B : Matrix G G ℂ) := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [norm_optPhase]
  have hsmul2 : frobSq (ζ • (B : Matrix G G ℂ)) = frobSq (B : Matrix G G ℂ) := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [hζ]
  rw [hsmul1, hsmul2]
  have htr : ∀ c : ℂ, ((A : Matrix G G ℂ)ᴴ * (c • (B : Matrix G G ℂ))).trace.re =
      (c * ((A : Matrix G G ℂ)ᴴ * (B : Matrix G G ℂ)).trace).re := by
    intro c; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [htr, htr]
  set t := ((A : Matrix G G ℂ)ᴴ * (B : Matrix G G ℂ)).trace
  have hmax : (ζ * t).re ≤ (optPhase A B * t).re := by
    have hopt : (optPhase A B * t).re = ‖t‖ := by
      unfold optPhase; dsimp only
      split_ifs with ht
      · have ht' : t = 0 := ht
        simp [ht']
      · have hmul : star (t / (‖t‖ : ℂ)) * t = (‖t‖ : ℂ) := by
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
            mul_comm (starRingEnd ℂ t), ← Complex.star_def, mul_star_self_eq_norm_sq,
            Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht))]
        rw [hmul, Complex.ofReal_re]
    rw [hopt]
    calc (ζ * t).re ≤ ‖ζ * t‖ := Complex.re_le_norm _
      _ = ‖ζ‖ * ‖t‖ := norm_mul _ _
      _ = ‖t‖ := by rw [hζ, one_mul]
  linarith

@[category API, AMS 5 11]
private lemma projDist_symm {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : projDist A B = projDist B A := by
  have hle : ∀ X Y : Matrix.unitaryGroup G ℂ, projDist X Y ≤ projDist Y X := by
    intro X Y
    have hstar : ‖star (optPhase Y X)‖ = 1 := by rw [norm_star, norm_optPhase]
    calc projDist X Y
        ≤ nFrobNorm ((X : Matrix G G ℂ) - star (optPhase Y X) • (Y : Matrix G G ℂ)) :=
          projDist_le_nFrobNorm X Y hstar
      _ = nFrobNorm ((-(optPhase Y X)) • ((X : Matrix G G ℂ) - star (optPhase Y X) • (Y : Matrix G G ℂ))) := by
          rw [nFrobNorm_smul, norm_neg, norm_optPhase, one_mul]
      _ = nFrobNorm ((Y : Matrix G G ℂ) - optPhase Y X • (X : Matrix G G ℂ)) := by
          congr 1
          rw [smul_sub, smul_smul, neg_mul, mul_star_self_eq_norm_sq, norm_optPhase]
          simp [sub_eq_add_neg, add_comm]
  exact le_antisymm (hle A B) (hle B A)

@[category API, AMS 5 11]
private lemma projDist_triangle {G : Type*} [Fintype G] [DecidableEq G]
    (A B C : Matrix.unitaryGroup G ℂ) : projDist A C ≤ projDist A B + projDist B C := by
  have hnorm : ‖optPhase A B * optPhase B C‖ = 1 := by
    rw [norm_mul, norm_optPhase, norm_optPhase, mul_one]
  calc projDist A C
      ≤ nFrobNorm ((A : Matrix G G ℂ) - (optPhase A B * optPhase B C) • (C : Matrix G G ℂ)) :=
        projDist_le_nFrobNorm A C hnorm
    _ ≤ nFrobNorm ((A : Matrix G G ℂ) - optPhase A B • (B : Matrix G G ℂ)) +
        nFrobNorm (optPhase A B • (B : Matrix G G ℂ) - (optPhase A B * optPhase B C) • (C : Matrix G G ℂ)) :=
        nFrobNorm_sub_le _ _ _
    _ = projDist A B + projDist B C := by
        congr 1
        have heq : optPhase A B • (B : Matrix G G ℂ) - (optPhase A B * optPhase B C) • (C : Matrix G G ℂ) =
            optPhase A B • ((B : Matrix G G ℂ) - optPhase B C • (C : Matrix G G ℂ)) := by
          rw [smul_sub, smul_smul]
        rw [heq, nFrobNorm_smul, norm_optPhase, one_mul]; rfl

@[category API, AMS 5 11]
private lemma projDist_mul_left {G : Type*} [Fintype G] [DecidableEq G]
    (U A B : Matrix.unitaryGroup G ℂ) : projDist (U * A) (U * B) = projDist A B := by
  have h1 : ∀ X Y : Matrix.unitaryGroup G ℂ, projDist (U * X) (U * Y) ≤ projDist X Y := by
    intro X Y
    calc projDist (U * X) (U * Y)
        ≤ nFrobNorm (((U * X : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
            optPhase X Y • ((U * Y : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ)) :=
          projDist_le_nFrobNorm _ _ (norm_optPhase X Y)
      _ = nFrobNorm ((U : Matrix G G ℂ) * ((X : Matrix G G ℂ) - optPhase X Y • (Y : Matrix G G ℂ))) := by
          congr 1; simp only [Submonoid.coe_mul, Matrix.mul_sub, Matrix.mul_smul]
      _ = projDist X Y := nFrobNorm_mul_unitary_left U _
  refine le_antisymm (h1 A B) ?_
  calc projDist A B = projDist (star U * (U * A)) (star U * (U * B)) := by
        simp [← mul_assoc]
    _ ≤ projDist (U * A) (U * B) := by
        calc projDist (star U * (U * A)) (star U * (U * B))
            ≤ nFrobNorm (((star U * (U * A) : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
                optPhase (U * A) (U * B) • ((star U * (U * B) : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ)) :=
              projDist_le_nFrobNorm _ _ (norm_optPhase _ _)
          _ = nFrobNorm (((star U : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) *
                (((U * A : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
                  optPhase (U * A) (U * B) • ((U * B : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ))) := by
              congr 1; simp only [Submonoid.coe_mul, Matrix.mul_sub, Matrix.mul_smul]
          _ = projDist (U * A) (U * B) := nFrobNorm_mul_unitary_left (star U) _

@[category API, AMS 5 11]
private lemma projDist_mul_right {G : Type*} [Fintype G] [DecidableEq G]
    (A B U : Matrix.unitaryGroup G ℂ) : projDist (A * U) (B * U) = projDist A B := by
  have hle : ∀ X Y W : Matrix.unitaryGroup G ℂ, projDist (X * W) (Y * W) ≤ projDist X Y := by
    intro X Y W
    calc projDist (X * W) (Y * W)
        ≤ nFrobNorm (((X * W : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
            optPhase X Y • ((Y * W : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ)) :=
          projDist_le_nFrobNorm _ _ (norm_optPhase X Y)
      _ = nFrobNorm (((X : Matrix G G ℂ) - optPhase X Y • (Y : Matrix G G ℂ)) * (W : Matrix G G ℂ)) := by
          congr 1; simp only [Submonoid.coe_mul, Matrix.sub_mul, Matrix.smul_mul]
      _ = projDist X Y := nFrobNorm_mul_unitary_right _ W
  exact le_antisymm (hle A B U) (by simpa [mul_assoc] using hle (A * U) (B * U) (star U))

/-- Weighted translation matrix `(U_a v)(x) = F(x, a) v(x + a)`. -/
private def weightedShiftMat {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : G → G → ℂ) (a : G) : Matrix G G ℂ :=
  Matrix.of fun x y => if y = x + a then F x a else 0

@[category API, AMS 5 11]
private lemma weightedShiftMat_mem_unitary {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {F : G → G → ℂ} (hF : ∀ x y, ‖F x y‖ = 1) (a : G) :
    weightedShiftMat F a ∈ Matrix.unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    weightedShiftMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (x + a)]
  · simp only [↓reduceIte, add_right_cancel_iff]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, mul_star_self_eq_norm_sq, hF]; simp
    · simp [hxy]
  · intro t _ ht; simp [ht]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Weighted translation unitary in `Matrix.unitaryGroup G ℂ`. -/
private def weightedShiftU {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {F : G → G → ℂ} (hF : ∀ x y, ‖F x y‖ = 1) (a : G) : Matrix.unitaryGroup G ℂ :=
  ⟨weightedShiftMat F a, weightedShiftMat_mem_unitary hF a⟩

@[category API, AMS 5 11]
private lemma nFrobSq_weightedShift_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {F : G → G → ℂ} (hF : ∀ x y, ‖F x y‖ = 1) (a b : G) :
    nFrobSq (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b)) =
    ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2) := by
  unfold nFrobSq frobSq ravg
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmul : ∀ y : G, (weightedShiftMat F a * weightedShiftMat F b) x y =
      if y = x + a + b then F x a * F (x + a) b else 0 := by
    intro y
    simp only [Matrix.mul_apply, weightedShiftMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (x + a)]
    · simp only [↓reduceIte]; split_ifs <;> simp
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (x + (a + b))]
  · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
    simp only [weightedShiftMat, Matrix.of_apply, add_assoc, ↓reduceIte]
    have hunit : ‖F x a * F (x + a) b‖ = 1 := by rw [norm_mul, hF, hF, mul_one]
    have hfactor : F x a * F (x + a) b - F a b * F x (a + b) =
        (F x a * F (x + a) b) * (1 - cocycleDefect F x a b) := by
      unfold cocycleDefect
      have h1 : F x a * star (F x a) = 1 := by rw [mul_star_self_eq_norm_sq, hF]; simp
      have h2 : F (x + a) b * star (F (x + a) b) = 1 := by rw [mul_star_self_eq_norm_sq, hF]; simp
      calc F x a * F (x + a) b - F a b * F x (a + b)
          = F x a * F (x + a) b - F a b * F x (a + b) * (F x a * star (F x a)) *
              (F (x + a) b * star (F (x + a) b)) := by rw [h1, h2, mul_one, mul_one]
        _ = (F x a * F (x + a) b) *
              (1 - F a b * F x (a + b) * star (F (x + a) b) * star (F x a)) := by ring
    rw [hfactor, norm_mul, hunit, one_mul]
  · intro y _ hy
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
    simp only [weightedShiftMat, Matrix.of_apply, add_assoc, if_neg hy, mul_zero, sub_zero, norm_zero]
    norm_num
  · intro h; exact absurd (Finset.mem_univ _) h

@[category API, AMS 5 11]
private lemma ravg_congr {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x = g x) :
    ravg f = ravg g := by
  congr 1; funext x; exact h x

@[category API, AMS 5 11]
private lemma avg_congr {α : Type*} [Fintype α] {f g : α → ℂ} (h : ∀ x, f x = g x) :
    avg f = avg g := by
  congr 1; funext x; exact h x

@[category API, AMS 5 11]
private lemma ravg_zero {α : Type*} [Fintype α] : ravg (fun _ : α => (0 : ℝ)) = 0 := by
  simp [ravg]

@[category API, AMS 5 11]
private lemma ravg_neg {α : Type*} [Fintype α] (f : α → ℝ) :
    ravg (fun x => -f x) = -ravg f := by
  simp [ravg, Finset.sum_neg_distrib]

@[category API, AMS 5 11]
private lemma ravg_add_left {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (f : G → ℝ) :
    ravg (fun x => f (a + x)) = ravg f := by
  simpa [add_comm] using ravg_add_right a f

@[category API, AMS 5 11]
private lemma exists_le_ravg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ x : α, f x ≤ ravg f :=
  exists_of_ravg_le le_rfl

/-- L² triangle inequality for finite averages:
`(ravg (fun x => (f x + g x)^2))^(1/2) ≤ (ravg (f^2))^(1/2) + (ravg (g^2))^(1/2)`. -/
@[category API, AMS 5 11]
private lemma ravg_add_sq_le {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → ℝ} {A B : ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ravg (fun x => f x ^ 2) ≤ A ^ 2) (hgB : ravg (fun x => g x ^ 2) ≤ B ^ 2) :
    ravg (fun x => (f x + g x) ^ 2) ≤ (A + B) ^ 2 := by
  have hcross : ravg (fun x => f x * g x) ≤ A * B := by
    have hcs := ravg_cauchy_schwarz f g
    have hprod : ravg (fun x => f x ^ 2) * ravg (fun x => g x ^ 2) ≤ (A * B) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hfA hgB (ravg_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    have hnn : 0 ≤ ravg (fun x => f x * g x) := ravg_nonneg fun x => mul_nonneg (hf x) (hg x)
    nlinarith [mul_nonneg hA hB]
  have hexp : ravg (fun x => (f x + g x) ^ 2) =
      ravg (fun x => f x ^ 2) + 2 * ravg (fun x => f x * g x) + ravg (fun x => g x ^ 2) := by
    have h1 : (fun x => (f x + g x) ^ 2) = fun x => f x ^ 2 + (2 * (f x * g x) + g x ^ 2) := by
      ext x; ring
    rw [h1, ravg_add, ravg_add, ravg_const_mul]; ring
  rw [hexp]; nlinarith

/-- Lemma A.2 (Cocycle correction): if `F : G → G → ℂ` is a phase with mean-square
cocycle defect `≤ q²` where `0 ≤ q ≤ 1/64`, there exists an exact phase cocycle `F0`
with `E_{a,b} |F(a,b) - F0(a,b)|² ≤ (64 q)²`. -/
@[category API, AMS 5 11]
private lemma cocycle_correction {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (F : G → G → ℂ) (hF : ∀ a b, ‖F a b‖ = 1) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 64)
    (hdef : ravg (fun a : G => ravg (fun b : G => ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2))) ≤ q ^ 2) :
    ∃ F0 : G → G → ℂ, (∀ a b, ‖F0 a b‖ = 1) ∧
      (∀ a b c, F0 a b * F0 (a + b) c = F0 b c * F0 a (b + c)) ∧
      ravg (fun a : G => ravg (fun b : G => ‖F a b - F0 a b‖ ^ 2)) ≤ (64 * q) ^ 2 := by
  let U : G → Matrix.unitaryGroup G ℂ := weightedShiftU hF
  have hUq : ravg (fun a : G => ravg (fun b : G => projDist (U a * U b) (U (a + b)) ^ 2)) ≤ q ^ 2 := by
    calc ravg (fun a : G => ravg (fun b : G => projDist (U a * U b) (U (a + b)) ^ 2))
        ≤ ravg (fun a : G => ravg (fun b : G =>
            nFrobSq (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b)))) := by
          refine ravg_mono fun a => ravg_mono fun b => ?_
          rw [← nFrobNorm_sq]
          have hle : projDist (U a * U b) (U (a + b)) ≤
              nFrobNorm (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b)) :=
            projDist_le_nFrobNorm (U a * U b) (U (a + b)) (hF a b)
          nlinarith [projDist_nonneg (U a * U b) (U (a + b)), nFrobNorm_nonneg
            (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b))]
      _ = ravg (fun a : G => ravg (fun b : G => ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2))) := by
          simp_rw [nFrobSq_weightedShift_mul hF]
      _ ≤ q ^ 2 := hdef
  -- Translated quotients `L a t = U (a + t) * (U t)⁻¹`.
  let L : G → G → Matrix.unitaryGroup G ℂ := fun a t => U (a + t) * star (U t)
  have hL_pair : ∀ a : G,
      ravg (fun s : G => ravg (fun t : G => projDist (L a s) (L a t) ^ 2)) ≤ (2 * q) ^ 2 := by
    intro a
    have htri : ∀ s t : G, projDist (L a s) (L a t) ≤
        projDist (U (a + s) * U (t - s)) (U (a + t)) + projDist (U s * U (t - s)) (U t) := by
      intro s t
      have h1 : projDist (L a s) (L a t) = projDist (U (a + s) * U (t - s) * star (U t))
          (U (a + t) * star (U t)) ∨ True := Or.inr trivial
      -- Insert `U (t - s)` on the right of both factors inside `L a s = U (a + s) * star (U s)`.
      let M : Matrix.unitaryGroup G ℂ := U (a + s) * U (t - s) * star (U t)
      calc projDist (L a s) (L a t)
          ≤ projDist (L a s) M + projDist M (L a t) := projDist_triangle _ _ _
        _ = projDist (U s * U (t - s)) (U t) + projDist (U (a + s) * U (t - s)) (U (a + t)) := by
            congr 1
            · -- `projDist (U (a+s) * star (U s)) (U (a+s) * U (t-s) * star (U t))`
              have hA : M = U (a + s) * (U (t - s) * star (U t)) := by simp [M, mul_assoc]
              rw [hA, show L a s = U (a + s) * star (U s) from rfl, projDist_mul_left]
              rw [← projDist_mul_right (star (U s)) (U (t - s) * star (U t)) (U t)]
              rw [mul_assoc, Unitary.star_mul_self, mul_one]
              rw [← projDist_mul_left (U s) (star (U s) * U t) (U (t - s))]
              rw [← mul_assoc, Unitary.mul_star_self, one_mul, projDist_symm]
            · -- `projDist (U (a+s) * U (t-s) * star (U t)) (U (a+t) * star (U t))`
              exact projDist_mul_right _ _ (star (U t))
        _ = _ := add_comm _ _
    have hsq_le : ravg (fun p : G × G => projDist (L a p.1) (L a p.2) ^ 2) ≤
        ravg (fun p : G × G =>
          (projDist (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)) +
            projDist (U p.1 * U (p.2 - p.1)) (U p.2)) ^ 2) := by
      refine ravg_mono fun p => ?_
      have h0 := htri p.1 p.2
      nlinarith [projDist_nonneg (L a p.1) (L a p.2),
        projDist_nonneg (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)),
        projDist_nonneg (U p.1 * U (p.2 - p.1)) (U p.2)]
    rw [← ravg_prod (f := fun p : G × G => projDist (L a p.1) (L a p.2) ^ 2)]
    refine hsq_le.trans ?_
    have hterm1 : ravg (fun p : G × G => projDist (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)) ^ 2) ≤ q ^ 2 := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (a + p.1, p.2 - p.1)
          invFun := fun p => (p.1 - a, p.2 + (p.1 - a))
          left_inv := fun ⟨s, t⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩
          right_inv := fun ⟨u, v⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩ }
      have heq : ravg (fun p : G × G => projDist (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)) ^ 2) =
          ravg (fun p : G × G => projDist (U p.1 * U p.2) (U (p.1 + p.2)) ^ 2) := by
        conv_rhs => rw [← ravg_equiv e]
        refine ravg_congr fun ⟨s, t⟩ => ?_
        have hadd : (a + s) + (t - s) = a + t := by abel
        simp only [e, Equiv.coe_fn_mk, hadd]
      rw [heq, ravg_prod]; exact hUq
    have hterm2 : ravg (fun p : G × G => projDist (U p.1 * U (p.2 - p.1)) (U p.2) ^ 2) ≤ q ^ 2 := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.1, p.2 - p.1)
          invFun := fun p => (p.1, p.2 + p.1)
          left_inv := fun ⟨s, t⟩ => by simp only [Prod.mk.injEq]; exact ⟨trivial, by abel⟩
          right_inv := fun ⟨u, v⟩ => by simp only [Prod.mk.injEq]; exact ⟨trivial, by abel⟩ }
      have heq : ravg (fun p : G × G => projDist (U p.1 * U (p.2 - p.1)) (U p.2) ^ 2) =
          ravg (fun p : G × G => projDist (U p.1 * U p.2) (U (p.1 + p.2)) ^ 2) := by
        conv_rhs => rw [← ravg_equiv e]
        refine ravg_congr fun ⟨s, t⟩ => ?_
        have hadd : s + (t - s) = t := by abel
        simp only [e, Equiv.coe_fn_mk, hadd]
      rw [heq, ravg_prod]; exact hUq
    have hadd_sq := ravg_add_sq_le
      (fun p : G × G => projDist_nonneg (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)))
      (fun p : G × G => projDist_nonneg (U p.1 * U (p.2 - p.1)) (U p.2))
      hq0 hq0 hterm1 hterm2
    linarith [show (q + q) ^ 2 = (2 * q) ^ 2 by ring]
  -- Choose `s_a` for each `a` with `E_t d(L_a(s_a), L_a(t))^2 ≤ (2q)^2`.
  have hs_ex : ∀ a : G, ∃ s : G, ravg (fun t : G => projDist (L a s) (L a t) ^ 2) ≤ (2 * q) ^ 2 := by
    intro a
    obtain ⟨s, hs⟩ := exists_le_ravg (fun s : G => ravg (fun t : G => projDist (L a s) (L a t) ^ 2))
    exact ⟨s, hs.trans (hL_pair a)⟩
  choose s_a hs_a using hs_ex
  -- Align `L a (s_a)` with `U a` via a scalar unitary `optPhase`.
  let V : G → Matrix.unitaryGroup G ℂ := fun a =>
    ⟨optPhase (U a) (L a (s_a a)) • (L a (s_a a) : Matrix G G ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, mul_comm (star _), mul_star_self_eq_norm_sq, norm_optPhase]
      have hL1 : (L a (s_a a) : Matrix G G ℂ) * (L a (s_a a) : Matrix G G ℂ)ᴴ = 1 :=
        Unitary.coe_mul_star_self (L a (s_a a))
      rw [hL1]; simp⟩
  have hVU_dist : ∀ a : G, nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) =
      projDist (U a) (L a (s_a a)) := by
    intro a
    have hneg : (V a : Matrix G G ℂ) - (U a : Matrix G G ℂ) =
        (-1 : ℂ) • ((U a : Matrix G G ℂ) - optPhase (U a) (L a (s_a a)) • (L a (s_a a) : Matrix G G ℂ)) := by
      simp [V]
    rw [hneg, nFrobNorm_smul, norm_neg, norm_one, one_mul]; rfl
  have hVL_dist : ∀ a t : G, projDist (V a) (L a t) = projDist (L a (s_a a)) (L a t) := by
    intro a t
    have h1 : ∀ X : Matrix.unitaryGroup G ℂ, projDist (V a) X ≤ projDist (L a (s_a a)) X := by
      intro X
      have hnorm : ‖optPhase (U a) (L a (s_a a)) * optPhase (L a (s_a a)) X‖ = 1 := by
        rw [norm_mul, norm_optPhase, norm_optPhase, mul_one]
      calc projDist (V a) X
          ≤ nFrobNorm ((V a : Matrix G G ℂ) -
              (optPhase (U a) (L a (s_a a)) * optPhase (L a (s_a a)) X) • (X : Matrix G G ℂ)) :=
            projDist_le_nFrobNorm (V a) X hnorm
        _ = nFrobNorm (optPhase (U a) (L a (s_a a)) •
              ((L a (s_a a) : Matrix G G ℂ) - optPhase (L a (s_a a)) X • (X : Matrix G G ℂ))) := by
            congr 1; simp [V, smul_sub, smul_smul]
        _ = projDist (L a (s_a a)) X := by rw [nFrobNorm_smul, norm_optPhase, one_mul]; rfl
    have h2 : ∀ X : Matrix.unitaryGroup G ℂ, projDist (L a (s_a a)) X ≤ projDist (V a) X := by
      intro X
      have hnorm : ‖star (optPhase (U a) (L a (s_a a))) * optPhase (V a) X‖ = 1 := by
        rw [norm_mul, norm_star, norm_optPhase, norm_optPhase, mul_one]
      calc projDist (L a (s_a a)) X
          ≤ nFrobNorm ((L a (s_a a) : Matrix G G ℂ) -
              (star (optPhase (U a) (L a (s_a a))) * optPhase (V a) X) • (X : Matrix G G ℂ)) :=
            projDist_le_nFrobNorm _ _ hnorm
        _ = nFrobNorm (star (optPhase (U a) (L a (s_a a))) •
              ((V a : Matrix G G ℂ) - optPhase (V a) X • (X : Matrix G G ℂ))) := by
            congr 1
            have hc : star (optPhase (U a) (L a (s_a a))) * optPhase (U a) (L a (s_a a)) = 1 := by
              rw [mul_comm, mul_star_self_eq_norm_sq, norm_optPhase]; simp
            have hV : (V a : Matrix G G ℂ) = optPhase (U a) (L a (s_a a)) • (L a (s_a a) : Matrix G G ℂ) := rfl
            rw [hV, smul_sub, smul_smul, smul_smul, hc, one_smul]
        _ = projDist (V a) X := by rw [nFrobNorm_smul, norm_star, norm_optPhase, one_mul]; rfl
    exact le_antisymm (h1 (L a t)) (h2 (L a t))
  have hVU_sq : ravg (fun a : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2) ≤
      (3 * q) ^ 2 := by
    have hpt : ∀ a t : G, nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ≤
        projDist (L a (s_a a)) (L a t) + projDist (U a * U t) (U (a + t)) := by
      intro a t
      rw [hVU_dist a, projDist_symm]
      calc projDist (L a (s_a a)) (U a)
          ≤ projDist (L a (s_a a)) (L a t) + projDist (L a t) (U a) := projDist_triangle _ _ _
        _ = projDist (L a (s_a a)) (L a t) + projDist (U a * U t) (U (a + t)) := by
            congr 1
            rw [← projDist_mul_right (L a t) (U a) (U t), show L a t * U t = U (a + t) by
              simp [L, mul_assoc], projDist_symm]
    have havg : ravg (fun a : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2) =
        ravg (fun p : G × G => nFrobNorm ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)) ^ 2) := by
      rw [ravg_prod]
      exact ravg_congr fun a => (ravg_const _).symm
    rw [havg]
    have hle : ravg (fun p : G × G => nFrobNorm ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)) ^ 2) ≤
        ravg (fun p : G × G =>
          (projDist (L p.1 (s_a p.1)) (L p.1 p.2) + projDist (U p.1 * U p.2) (U (p.1 + p.2))) ^ 2) := by
      refine ravg_mono fun p => ?_
      have h0 := hpt p.1 p.2
      nlinarith [nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)),
        projDist_nonneg (L p.1 (s_a p.1)) (L p.1 p.2),
        projDist_nonneg (U p.1 * U p.2) (U (p.1 + p.2))]
    refine hle.trans ?_
    have h1 : ravg (fun p : G × G => projDist (L p.1 (s_a p.1)) (L p.1 p.2) ^ 2) ≤ (2 * q) ^ 2 := by
      rw [ravg_prod]
      calc ravg (fun a : G => ravg (fun t : G => projDist (L a (s_a a)) (L a t) ^ 2))
          ≤ ravg (fun _ : G => (2 * q) ^ 2) := ravg_mono hs_a
        _ = (2 * q) ^ 2 := ravg_const _
    have h2 : ravg (fun p : G × G => projDist (U p.1 * U p.2) (U (p.1 + p.2)) ^ 2) ≤ q ^ 2 := by
      rw [ravg_prod]; exact hUq
    have hsum := ravg_add_sq_le
      (fun p : G × G => projDist_nonneg (L p.1 (s_a p.1)) (L p.1 p.2))
      (fun p : G × G => projDist_nonneg (U p.1 * U p.2) (U (p.1 + p.2)))
      (by linarith) hq0 h1 h2
    linarith [show (2 * q + q) ^ 2 = (3 * q) ^ 2 by ring]
  -- Exact identity `L a (b + t) * L b t = L (a + b) t` gives uniform bound `d(V a * V b, V (a+b)) ≤ 6q`.
  have hVV_unif : ∀ a b : G, projDist (V a * V b) (V (a + b)) ≤ 6 * q := by
    intro a b
    have hpt : ∀ t : G, projDist (V a * V b) (V (a + b)) ≤
        projDist (L a (s_a a)) (L a (b + t)) + projDist (L b (s_a b)) (L b t) +
        projDist (L (a + b) (s_a (a + b))) (L (a + b) t) := by
      intro t
      have hLid : L a (b + t) * L b t = L (a + b) t := by
        simp only [L, mul_assoc]
        have hmid : star (U (b + t)) * (U (b + t) * star (U t)) = star (U t) := by
          rw [← mul_assoc, Unitary.star_mul_self, one_mul]
        rw [hmid, add_assoc]
      calc projDist (V a * V b) (V (a + b))
          ≤ projDist (V a * V b) (L a (b + t) * V b) + projDist (L a (b + t) * V b) (V (a + b)) :=
            projDist_triangle _ _ _
        _ ≤ projDist (V a * V b) (L a (b + t) * V b) +
            (projDist (L a (b + t) * V b) (L a (b + t) * L b t) +
              projDist (L a (b + t) * L b t) (V (a + b))) := by
            linarith [projDist_triangle (L a (b + t) * V b) (L a (b + t) * L b t) (V (a + b))]
        _ = projDist (L a (s_a a)) (L a (b + t)) +
            (projDist (L b (s_a b)) (L b t) + projDist (L (a + b) (s_a (a + b))) (L (a + b) t)) := by
            rw [projDist_mul_right, hVL_dist, projDist_mul_left, hVL_dist, hLid,
              projDist_symm (L (a + b) t) (V (a + b)), hVL_dist]
        _ = _ := by ring
    have havg : projDist (V a * V b) (V (a + b)) ≤
        ravg (fun t : G => projDist (L a (s_a a)) (L a (b + t))) +
        ravg (fun t : G => projDist (L b (s_a b)) (L b t)) +
        ravg (fun t : G => projDist (L (a + b) (s_a (a + b))) (L (a + b) t)) := by
      rw [← ravg_const (α := G) (projDist (V a * V b) (V (a + b))), ← ravg_add, ← ravg_add]
      exact ravg_mono hpt
    have hmean : ∀ c : G, ravg (fun t : G => projDist (L c (s_a c)) (L c t)) ≤ 2 * q := by
      intro c
      have hcs := ravg_sq_le_ravg_sq (fun t : G => projDist (L c (s_a c)) (L c t))
      have hnn : 0 ≤ ravg (fun t : G => projDist (L c (s_a c)) (L c t)) :=
        ravg_nonneg fun t => projDist_nonneg _ _
      nlinarith [hs_a c]
    have hshift : ravg (fun t : G => projDist (L a (s_a a)) (L a (b + t))) =
        ravg (fun t : G => projDist (L a (s_a a)) (L a t)) :=
      ravg_add_left b (fun t => projDist (L a (s_a a)) (L a t))
    linarith [havg, hshift, hmean a, hmean b, hmean (a + b)]
  -- Set `lam a b = optPhase (V a * V b) (V (a + b))`.
  let lam : G → G → ℂ := fun a b => optPhase (V a * V b) (V (a + b))
  have hlam_norm : ∀ a b, ‖lam a b‖ = 1 := fun a b => norm_optPhase _ _
  have hVV_lam : ∀ a b : G,
      nFrobNorm (((V a * V b : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
        lam a b • (V (a + b) : Matrix G G ℂ)) ≤ 6 * q :=
    fun a b => hVV_unif a b
  -- Bound `‖lam - F‖_2 ≤ 16 q`.
  have hlam_F : ravg (fun a : G => ravg (fun b : G => ‖lam a b - F a b‖ ^ 2)) ≤ (16 * q) ^ 2 := by
    have hpt : ∀ a b : G, ‖lam a b - F a b‖ ≤
        (nFrobNorm ((V a : Matrix G G ℂ) * (V b : Matrix G G ℂ) - lam a b • (V (a + b) : Matrix G G ℂ)) +
         nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ))) +
        (nFrobNorm ((V b : Matrix G G ℂ) - (U b : Matrix G G ℂ)) +
         (nFrobNorm ((U a : Matrix G G ℂ) * (U b : Matrix G G ℂ) - F a b • (U (a + b) : Matrix G G ℂ)) +
          nFrobNorm ((V (a + b) : Matrix G G ℂ) - (U (a + b) : Matrix G G ℂ)))) := by
      intro a b
      have hnorm_eq : ‖lam a b - F a b‖ =
          nFrobNorm (lam a b • (V (a + b) : Matrix G G ℂ) - F a b • (V (a + b) : Matrix G G ℂ)) := by
        rw [← sub_smul, nFrobNorm_smul, nFrobNorm_unitary, mul_one]
      rw [hnorm_eq]
      let M0 := lam a b • (V (a + b) : Matrix G G ℂ)
      let M1 := (V a : Matrix G G ℂ) * (V b : Matrix G G ℂ)
      let M2 := (U a : Matrix G G ℂ) * (V b : Matrix G G ℂ)
      let M3 := (U a : Matrix G G ℂ) * (U b : Matrix G G ℂ)
      let M4 := F a b • (U (a + b) : Matrix G G ℂ)
      let M5 := F a b • (V (a + b) : Matrix G G ℂ)
      have h01 : nFrobNorm (M0 - M1) = nFrobNorm (M1 - M0) := by
        have : M0 - M1 = (-1 : ℂ) • (M1 - M0) := by simp [M0, M1]
        rw [this, nFrobNorm_smul]; simp
      have h12 : nFrobNorm (M1 - M2) = nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) := by
        have : M1 - M2 = ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) * (V b : Matrix G G ℂ) := by
          simp [M1, M2, Matrix.sub_mul]
        rw [this, nFrobNorm_mul_unitary_right]
      have h23 : nFrobNorm (M2 - M3) = nFrobNorm ((V b : Matrix G G ℂ) - (U b : Matrix G G ℂ)) := by
        have : M2 - M3 = (U a : Matrix G G ℂ) * ((V b : Matrix G G ℂ) - (U b : Matrix G G ℂ)) := by
          simp [M2, M3, Matrix.mul_sub]
        rw [this, nFrobNorm_mul_unitary_left]
      have h45 : nFrobNorm (M4 - M5) = nFrobNorm ((V (a + b) : Matrix G G ℂ) - (U (a + b) : Matrix G G ℂ)) := by
        have : M4 - M5 = (-F a b) • ((V (a + b) : Matrix G G ℂ) - (U (a + b) : Matrix G G ℂ)) := by
          simp only [M4, M5]; rw [neg_smul, smul_sub, neg_sub]
        rw [this, nFrobNorm_smul, norm_neg, hF, one_mul]
      have t1 := nFrobNorm_sub_le M0 M1 M5
      have t2 := nFrobNorm_sub_le M1 M2 M5
      have t3 := nFrobNorm_sub_le M2 M3 M5
      have t4 := nFrobNorm_sub_le M3 M4 M5
      linarith
    rw [← ravg_prod (f := fun p : G × G => ‖lam p.1 p.2 - F p.1 p.2‖ ^ 2)]
    let d1 : G × G → ℝ := fun p =>
      nFrobNorm ((V p.1 : Matrix G G ℂ) * (V p.2 : Matrix G G ℂ) - lam p.1 p.2 • (V (p.1 + p.2) : Matrix G G ℂ))
    let d2 : G × G → ℝ := fun p => nFrobNorm ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ))
    let d3 : G × G → ℝ := fun p => nFrobNorm ((V p.2 : Matrix G G ℂ) - (U p.2 : Matrix G G ℂ))
    let d4 : G × G → ℝ := fun p =>
      nFrobNorm ((U p.1 : Matrix G G ℂ) * (U p.2 : Matrix G G ℂ) - F p.1 p.2 • (U (p.1 + p.2) : Matrix G G ℂ))
    let d5 : G × G → ℝ := fun p => nFrobNorm ((V (p.1 + p.2) : Matrix G G ℂ) - (U (p.1 + p.2) : Matrix G G ℂ))
    have hle_pt : ravg (fun p : G × G => ‖lam p.1 p.2 - F p.1 p.2‖ ^ 2) ≤
        ravg (fun p : G × G => ((d1 p + d2 p) + (d3 p + (d4 p + d5 p))) ^ 2) := by
      refine ravg_mono fun p => ?_
      have h0 := hpt p.1 p.2
      have hnn : 0 ≤ (d1 p + d2 p) + (d3 p + (d4 p + d5 p)) := by
        dsimp only [d1, d2, d3, d4, d5]
        linarith [nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) * (V p.2 : Matrix G G ℂ) - lam p.1 p.2 • (V (p.1 + p.2) : Matrix G G ℂ)),
          nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)),
          nFrobNorm_nonneg ((V p.2 : Matrix G G ℂ) - (U p.2 : Matrix G G ℂ)),
          nFrobNorm_nonneg ((U p.1 : Matrix G G ℂ) * (U p.2 : Matrix G G ℂ) - F p.1 p.2 • (U (p.1 + p.2) : Matrix G G ℂ)),
          nFrobNorm_nonneg ((V (p.1 + p.2) : Matrix G G ℂ) - (U (p.1 + p.2) : Matrix G G ℂ))]
      nlinarith [norm_nonneg (lam p.1 p.2 - F p.1 p.2)]
    have hd1 : ravg (fun p : G × G => d1 p ^ 2) ≤ (6 * q) ^ 2 := by
      calc ravg (fun p : G × G => d1 p ^ 2)
          ≤ ravg (fun _ : G × G => (6 * q) ^ 2) := ravg_mono fun p => by
            have h := hVV_lam p.1 p.2
            rw [Submonoid.coe_mul] at h
            nlinarith [nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) * (V p.2 : Matrix G G ℂ) - lam p.1 p.2 • (V (p.1 + p.2) : Matrix G G ℂ))]
        _ = (6 * q) ^ 2 := ravg_const _
    have hd2 : ravg (fun p : G × G => d2 p ^ 2) ≤ (3 * q) ^ 2 := by
      rw [ravg_prod]
      have : (fun a : G => ravg (fun _ : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2)) =
          (fun a : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2) := by
        ext a; exact ravg_const _
      rw [this]; exact hVU_sq
    have hd3 : ravg (fun p : G × G => d3 p ^ 2) ≤ (3 * q) ^ 2 := by
      rw [ravg_prod]; dsimp only [d3]; rw [ravg_const]; exact hVU_sq
    have hd4 : ravg (fun p : G × G => d4 p ^ 2) ≤ q ^ 2 := by
      rw [ravg_prod]
      have : ∀ a b : G, d4 (a, b) ^ 2 = ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2) := by
        intro a b
        dsimp only [d4]; rw [nFrobNorm_sq]; exact nFrobSq_weightedShift_mul hF a b
      simp_rw [this]; exact hdef
    have hd5 : ravg (fun p : G × G => d5 p ^ 2) ≤ (3 * q) ^ 2 := by
      rw [ravg_prod]
      have hsh : ∀ a : G, ravg (fun b : G => d5 (a, b) ^ 2) =
          ravg (fun c : G => nFrobNorm ((V c : Matrix G G ℂ) - (U c : Matrix G G ℂ)) ^ 2) :=
        fun a => ravg_add_left a (fun c => nFrobNorm ((V c : Matrix G G ℂ) - (U c : Matrix G G ℂ)) ^ 2)
      simp_rw [hsh, ravg_const]; exact hVU_sq
    have h45 := ravg_add_sq_le (fun p => nFrobNorm_nonneg _) (fun p => nFrobNorm_nonneg _) hq0 (by linarith) hd4 hd5
    have h345 := ravg_add_sq_le (fun p => nFrobNorm_nonneg _)
      (fun p => add_nonneg (nFrobNorm_nonneg _) (nFrobNorm_nonneg _)) (by linarith) (by linarith) hd3 h45
    have h12 := ravg_add_sq_le (fun p => nFrobNorm_nonneg _) (fun p => nFrobNorm_nonneg _) (by linarith) (by linarith) hd1 hd2
    have hall := ravg_add_sq_le
      (fun p => add_nonneg (nFrobNorm_nonneg _) (nFrobNorm_nonneg _))
      (fun p => add_nonneg (nFrobNorm_nonneg _) (add_nonneg (nFrobNorm_nonneg _) (nFrobNorm_nonneg _)))
      (by linarith) (by linarith) h12 h345
    refine hle_pt.trans ?_
    linarith [show (6 * q + 3 * q + (3 * q + (q + 3 * q))) ^ 2 = (16 * q) ^ 2 by ring]
  -- Pointwise cocycle defect bound: `‖1 - cocycleDefect lam a b c‖ ≤ 24 q`.
  have hdef_lam : ∀ a b c : G, ‖1 - cocycleDefect lam a b c‖ ≤ 24 * q := by
    intro a b c
    have hdiff_norm : ‖1 - cocycleDefect lam a b c‖ =
        ‖lam a b * lam (a + b) c - lam b c * lam a (b + c)‖ := by
      have h1 : ‖lam a b * lam (a + b) c‖ = 1 := by rw [norm_mul, hlam_norm, hlam_norm, mul_one]
      have hfac : lam a b * lam (a + b) c - lam b c * lam a (b + c) =
          (lam a b * lam (a + b) c) * (1 - cocycleDefect lam a b c) := by
        unfold cocycleDefect
        have ha : lam a b * star (lam a b) = 1 := by rw [mul_star_self_eq_norm_sq, hlam_norm]; simp
        have hb : lam (a + b) c * star (lam (a + b) c) = 1 := by rw [mul_star_self_eq_norm_sq, hlam_norm]; simp
        calc lam a b * lam (a + b) c - lam b c * lam a (b + c)
            = lam a b * lam (a + b) c - lam b c * lam a (b + c) *
                (lam a b * star (lam a b)) * (lam (a + b) c * star (lam (a + b) c)) := by
              rw [ha, hb, mul_one, mul_one]
          _ = (lam a b * lam (a + b) c) *
                (1 - lam b c * lam a (b + c) * star (lam (a + b) c) * star (lam a b)) := by ring
      rw [hfac, norm_mul, h1, one_mul]
    rw [hdiff_norm]
    have heq_nF : ‖lam a b * lam (a + b) c - lam b c * lam a (b + c)‖ =
        nFrobNorm ((lam a b * lam (a + b) c) • (V (a + b + c) : Matrix G G ℂ) -
          (lam b c * lam a (b + c)) • (V (a + b + c) : Matrix G G ℂ)) := by
      rw [← sub_smul, nFrobNorm_smul, nFrobNorm_unitary, mul_one]
    rw [heq_nF]
    let W0 := (lam a b * lam (a + b) c) • (V (a + b + c) : Matrix G G ℂ)
    let W1 := lam a b • ((V (a + b) : Matrix G G ℂ) * (V c : Matrix G G ℂ))
    let W2 := (V a : Matrix G G ℂ) * (V b : Matrix G G ℂ) * (V c : Matrix G G ℂ)
    let W3 := lam b c • ((V a : Matrix G G ℂ) * (V (b + c) : Matrix G G ℂ))
    let W4 := (lam b c * lam a (b + c)) • (V (a + b + c) : Matrix G G ℂ)
    have h01 : nFrobNorm (W0 - W1) ≤ 6 * q := by
      have : W0 - W1 = (-lam a b) • (((V (a + b) * V c : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam (a + b) c • (V ((a + b) + c) : Matrix G G ℂ)) := by
        dsimp only [W0, W1]
        conv_rhs => rw [Submonoid.coe_mul, neg_smul, smul_sub, neg_sub, smul_smul]
      rw [this, nFrobNorm_smul, norm_neg, hlam_norm, one_mul]
      exact hVV_lam (a + b) c
    have h12 : nFrobNorm (W1 - W2) ≤ 6 * q := by
      have : W1 - W2 = (-1 : ℂ) • ((((V a * V b : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam a b • (V (a + b) : Matrix G G ℂ)) * (V c : Matrix G G ℂ)) := by
        dsimp only [W1, W2]; rw [Submonoid.coe_mul]
        generalize (V a : Matrix G G ℂ) = Va
        generalize (V b : Matrix G G ℂ) = Vb
        generalize (V c : Matrix G G ℂ) = Vc
        generalize (V (a + b) : Matrix G G ℂ) = Vab
        simp [Matrix.sub_mul]
      rw [this, nFrobNorm_smul, norm_neg, norm_one, one_mul, nFrobNorm_mul_unitary_right]
      exact hVV_lam a b
    have h23 : nFrobNorm (W2 - W3) ≤ 6 * q := by
      have : W2 - W3 = (V a : Matrix G G ℂ) * (((V b * V c : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam b c • (V (b + c) : Matrix G G ℂ)) := by
        dsimp only [W2, W3]; rw [Submonoid.coe_mul]
        generalize (V a : Matrix G G ℂ) = Va
        generalize (V b : Matrix G G ℂ) = Vb
        generalize (V c : Matrix G G ℂ) = Vc
        generalize (V (b + c) : Matrix G G ℂ) = Vbc
        simp [Matrix.mul_sub, Matrix.mul_assoc]
      rw [this, nFrobNorm_mul_unitary_left]
      exact hVV_lam b c
    have h34 : nFrobNorm (W3 - W4) ≤ 6 * q := by
      have : W3 - W4 = lam b c • (((V a * V (b + c) : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam a (b + c) • (V (a + (b + c)) : Matrix G G ℂ)) := by
        simp [W3, W4, smul_sub, smul_smul, add_assoc]
      rw [this, nFrobNorm_smul, hlam_norm, one_mul]
      exact hVV_lam a (b + c)
    linarith [nFrobNorm_sub_le W0 W1 W4, nFrobNorm_sub_le W1 W2 W4, nFrobNorm_sub_le W2 W3 W4]
  -- Kill the small scalar cocycle defect via `Complex.arg` and averaging.
  let r : G → G → G → ℝ := fun a b c => (cocycleDefect lam a b c).arg
  have hdef_norm : ∀ a b c, ‖cocycleDefect lam a b c‖ = 1 := by
    intro a b c
    simp [cocycleDefect, hlam_norm]
  have hr_bd : ∀ a b c, |r a b c| ≤ 48 * q := by
    intro a b c
    calc |r a b c| ≤ 2 * ‖1 - cocycleDefect lam a b c‖ :=
          abs_arg_le_two_mul_norm_one_sub (hdef_norm a b c)
      _ ≤ 2 * (24 * q) := mul_le_mul_of_nonneg_left (hdef_lam a b c) (by norm_num)
      _ = 48 * q := by ring
  have hR_zero : ∀ a b c t : G,
      r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t) + r a b c = 0 := by
    intro a b c t
    set R := r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t) + r a b c
    have hexp_r : ∀ x y z : G, Complex.exp ((r x y z : ℂ) * Complex.I) = cocycleDefect lam x y z := by
      intro x y z
      have := Complex.norm_mul_exp_arg_mul_I (cocycleDefect lam x y z)
      simpa [r, hdef_norm x y z] using this
    have hR_exp : Complex.exp ((R : ℂ) * Complex.I) = 1 := by
      have h1 : (R : ℂ) * Complex.I =
          (r b c t : ℂ) * Complex.I + -((r (a + b) c t : ℂ) * Complex.I) +
          (r a (b + c) t : ℂ) * Complex.I + -((r a b (c + t) : ℂ) * Complex.I) +
          (r a b c : ℂ) * Complex.I := by
        dsimp only [R]; push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        Complex.exp_neg, Complex.exp_neg, hexp_r, hexp_r, hexp_r, hexp_r, hexp_r]
      have hinv : ∀ z : ℂ, ‖z‖ = 1 → z⁻¹ = star z := by
        intro z hz
        have hmul : z * star z = 1 := by rw [mul_star_self_eq_norm_sq, hz]; simp
        have hne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
        exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])
      rw [hinv _ (hdef_norm _ _ _), hinv _ (hdef_norm _ _ _)]
      have hss : ∀ x y : G, lam x y * star (lam x y) = 1 := by
        intro x y; rw [mul_star_self_eq_norm_sq, hlam_norm]; simp
      simp only [cocycleDefect, star_mul', star_star, add_assoc]
      calc lam c t * lam b (c + t) * star (lam (b + c) t) * star (lam b c) *
            (star (lam c t) * star (lam (a + b) (c + t)) * lam (a + (b + c)) t * lam (a + b) c) *
            (lam (b + c) t * lam a (b + (c + t)) * star (lam (a + (b + c)) t) * star (lam a (b + c))) *
            (star (lam b (c + t)) * star (lam a (b + (c + t))) * lam (a + b) (c + t) * lam a b) *
            (lam b c * lam a (b + c) * star (lam (a + b) c) * star (lam a b))
          = (lam c t * star (lam c t)) * (lam b (c + t) * star (lam b (c + t))) *
            (lam (b + c) t * star (lam (b + c) t)) * (lam b c * star (lam b c)) *
            (lam (a + (b + c)) t * star (lam (a + (b + c)) t)) *
            (lam (a + b) (c + t) * star (lam (a + b) (c + t))) *
            (lam a (b + (c + t)) * star (lam a (b + (c + t)))) *
            (lam a (b + c) * star (lam a (b + c))) *
            (lam a b * star (lam a b)) *
            (lam (a + b) c * star (lam (a + b) c)) := by ring
        _ = 1 := by simp only [hss, mul_one]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hR_exp
    have hRk : R = (k : ℝ) * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simpa using him
    have hR_small : |R| < 2 * Real.pi := by
      have h1 : |R| ≤ |r b c t| + |r (a + b) c t| + |r a (b + c) t| + |r a b (c + t)| + |r a b c| := by
        dsimp only [R]
        have t1 := abs_add_le (r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t)) (r a b c)
        have t2 := abs_sub (r b c t - r (a + b) c t + r a (b + c) t) (r a b (c + t))
        have t3 := abs_add_le (r b c t - r (a + b) c t) (r a (b + c) t)
        have t4 := abs_sub (r b c t) (r (a + b) c t)
        linarith
      have h2 : |R| ≤ 240 * q := by linarith [hr_bd b c t, hr_bd (a + b) c t, hr_bd a (b + c) t, hr_bd a b (c + t), hr_bd a b c]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
        exact_mod_cast this
      rw [hRk, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hR_small
      nlinarith [Real.pi_pos]
    rw [hRk, hk0]; simp
  -- Define `w a b = - E_t r a b t` and `F0 a b = lam a b * exp (- w a b * I)`.
  let w : G → G → ℝ := fun a b => - ravg (fun t : G => r a b t)
  have hw_bd : ∀ a b : G, |w a b| ≤ 48 * q := by
    intro a b
    dsimp only [w]
    rw [abs_neg]
    calc |ravg (fun t : G => r a b t)|
        ≤ ravg (fun t : G => |r a b t|) := by
          rw [abs_le]
          exact ⟨by rw [← ravg_neg]; exact ravg_mono fun t => neg_abs_le _,
                 ravg_mono fun t => le_abs_self _⟩
      _ ≤ ravg (fun _ : G => 48 * q) := ravg_mono fun t => hr_bd a b t
      _ = 48 * q := ravg_const _
  have hw_cobdry : ∀ a b c : G, r a b c = w b c - w (a + b) c + w a (b + c) - w a b := by
    intro a b c
    have havg := ravg_congr (α := G) (fun t => hR_zero a b c t)
    have hshift : ravg (fun t : G => r a b (c + t)) = ravg (fun t : G => r a b t) :=
      ravg_add_left c (fun t => r a b t)
    simp only [ravg_add, ravg_sub, ravg_const] at havg
    dsimp only [w]
    linarith [havg, hshift]
  let F0 : G → G → ℂ := fun a b => lam a b * Complex.exp (-(w a b : ℂ) * Complex.I)
  refine ⟨F0, ?_, ?_, ?_⟩
  · intro a b
    simp only [F0, norm_mul, hlam_norm, one_mul]
    have : -(w a b : ℂ) * Complex.I = (((-w a b : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  · intro a b c
    have hdef1 : cocycleDefect F0 a b c = 1 := by
      have hstar_exp : ∀ x : ℝ, star (Complex.exp (-(x : ℂ) * Complex.I)) = Complex.exp ((x : ℂ) * Complex.I) := by
        intro x
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp
      have hexp_r : Complex.exp ((r a b c : ℂ) * Complex.I) = cocycleDefect lam a b c := by
        have := Complex.norm_mul_exp_arg_mul_I (cocycleDefect lam a b c)
        simpa [r, hdef_norm a b c] using this
      simp only [cocycleDefect, F0, star_mul', hstar_exp]
      have hrearr : lam b c * Complex.exp (-(w b c : ℂ) * Complex.I) *
          (lam a (b + c) * Complex.exp (-(w a (b + c) : ℂ) * Complex.I)) *
          (star (lam (a + b) c) * Complex.exp ((w (a + b) c : ℂ) * Complex.I)) *
          (star (lam a b) * Complex.exp ((w a b : ℂ) * Complex.I)) =
          cocycleDefect lam a b c *
          Complex.exp ((-(w b c - w (a + b) c + w a (b + c) - w a b : ℝ) : ℂ) * Complex.I) := by
        unfold cocycleDefect
        have hex : Complex.exp ((-(w b c - w (a + b) c + w a (b + c) - w a b : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-(w b c : ℂ) * Complex.I) * Complex.exp (-(w a (b + c) : ℂ) * Complex.I) *
            Complex.exp ((w (a + b) c : ℂ) * Complex.I) * Complex.exp ((w a b : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hex]; ring
      rw [hrearr, ← hw_cobdry a b c, ← hexp_r, ← Complex.exp_add]
      have : (r a b c : ℂ) * Complex.I + -(r a b c : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    have hunit : ∀ x y, F0 x y * star (F0 x y) = 1 := by
      intro x y
      have hn : ‖F0 x y‖ = 1 := by
        simp only [F0, norm_mul, hlam_norm, one_mul]
        have : -(w x y : ℂ) * Complex.I = (((-w x y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [mul_star_self_eq_norm_sq, hn]; simp
    calc F0 a b * F0 (a + b) c
        = F0 a b * F0 (a + b) c * 1 := (mul_one _).symm
      _ = F0 a b * F0 (a + b) c * cocycleDefect F0 a b c := by rw [hdef1]
      _ = F0 b c * F0 a (b + c) * (F0 (a + b) c * star (F0 (a + b) c)) *
          (F0 a b * star (F0 a b)) := by unfold cocycleDefect; ring
      _ = F0 b c * F0 a (b + c) := by rw [hunit, hunit, mul_one, mul_one]
  · -- Bound `E_{a,b} ‖F a b - F0 a b‖^2 ≤ (16q + 48q)^2 = (64q)^2`.
    have hpt : ∀ a b : G, ‖F a b - F0 a b‖ ≤ ‖F a b - lam a b‖ + ‖lam a b - F0 a b‖ := by
      intro a b
      have : F a b - F0 a b = (F a b - lam a b) + (lam a b - F0 a b) := by ring
      rw [this]; exact norm_add_le _ _
    have hlam_F0 : ∀ a b : G, ‖lam a b - F0 a b‖ ≤ 48 * q := by
      intro a b
      have hfac : lam a b - F0 a b = lam a b * (1 - Complex.exp (((-w a b : ℝ) : ℂ) * Complex.I)) := by
        simp only [F0]; push_cast; ring
      rw [hfac, norm_mul, hlam_norm, one_mul]
      calc ‖1 - Complex.exp (((-w a b : ℝ) : ℂ) * Complex.I)‖
          ≤ |-w a b| := norm_one_sub_exp_mul_I_le (-w a b)
        _ = |w a b| := abs_neg _
        _ ≤ 48 * q := hw_bd a b
    rw [← ravg_prod (f := fun p : G × G => ‖F p.1 p.2 - F0 p.1 p.2‖ ^ 2)]
    have hle : ravg (fun p : G × G => ‖F p.1 p.2 - F0 p.1 p.2‖ ^ 2) ≤
        ravg (fun p : G × G => (‖F p.1 p.2 - lam p.1 p.2‖ + ‖lam p.1 p.2 - F0 p.1 p.2‖) ^ 2) := by
      refine ravg_mono fun p => ?_
      have := hpt p.1 p.2
      nlinarith [norm_nonneg (F p.1 p.2 - F0 p.1 p.2),
        norm_nonneg (F p.1 p.2 - lam p.1 p.2), norm_nonneg (lam p.1 p.2 - F0 p.1 p.2)]
    refine hle.trans ?_
    have h1 : ravg (fun p : G × G => ‖F p.1 p.2 - lam p.1 p.2‖ ^ 2) ≤ (16 * q) ^ 2 := by
      rw [ravg_prod]
      have : ∀ a b : G, ‖F a b - lam a b‖ ^ 2 = ‖lam a b - F a b‖ ^ 2 := fun a b => by
        rw [norm_sub_rev]
      simp_rw [this]; exact hlam_F
    have h2 : ravg (fun p : G × G => ‖lam p.1 p.2 - F0 p.1 p.2‖ ^ 2) ≤ (48 * q) ^ 2 := by
      calc ravg (fun p : G × G => ‖lam p.1 p.2 - F0 p.1 p.2‖ ^ 2)
          ≤ ravg (fun _ : G × G => (48 * q) ^ 2) := ravg_mono fun p => by
            nlinarith [hlam_F0 p.1 p.2, norm_nonneg (lam p.1 p.2 - F0 p.1 p.2)]
        _ = (48 * q) ^ 2 := ravg_const _
    have hsum := ravg_add_sq_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (by linarith) (by linarith) h1 h2
    linarith [show (16 * q + 48 * q) ^ 2 = (64 * q) ^ 2 by ring]

/-! #### Lemma A.3: Structure of Exact Scalar 2-Cocycles on `𝔽ₚⁿ` (`p ≠ 2`) -/

/-- Lemma A.3 (Exact scalar 2-cocycles on `𝔽ₚⁿ` for odd prime `p`): every phase 2-cocycle `F0`
on `Fin n → ZMod p` has the form `c * ZMod.stdAddChar (B a b) * v (a + b) * star (v a) * star (v b)`. -/
@[category API, AMS 5 11]
private lemma exact_cocycle_structure {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (F0 : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ)
    (hF0_norm : ∀ a b, ‖F0 a b‖ = 1)
    (hF0_coc : ∀ a b c, F0 a b * F0 (a + b) c = F0 b c * F0 a (b + c)) :
    ∃ (c : ℂ) (v : (Fin n → ZMod p) → ℂ)
      (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      ‖c‖ = 1 ∧ (∀ x, ‖v x‖ = 1) ∧
      ∀ a b, F0 a b = c * ZMod.stdAddChar (B a b) * v (a + b) * star (v a) * star (v b) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hne : ∀ x y, F0 x y ≠ 0 := fun x y h => by
    have := hF0_norm x y; rw [h, norm_zero] at this; norm_num at this
  let c0 : ℂ := F0 0 0
  have hc0_norm : ‖c0‖ = 1 := hF0_norm 0 0
  have hF0_zero_right : ∀ a, F0 a 0 = c0 := by
    intro a
    have h := hF0_coc a 0 0
    rw [add_zero, zero_add] at h
    exact mul_right_cancel₀ (hne a 0) h
  have hF0_zero_left : ∀ b, F0 0 b = c0 := by
    intro b
    have h := hF0_coc 0 0 b
    rw [zero_add, zero_add] at h
    exact mul_right_cancel₀ (hne 0 b) h.symm
  -- Normalize `σ a b = F0 a b * star c0`.
  let σ : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun a b => F0 a b * star c0
  have hσ_norm : ∀ a b, ‖σ a b‖ = 1 := fun a b => by
    simp [σ, hF0_norm, hc0_norm]
  have hσ_ne : ∀ a b, σ a b ≠ 0 := fun a b h => by
    have := hσ_norm a b; rw [h, norm_zero] at this; norm_num at this
  have hσ_zero_r : ∀ a, σ a 0 = 1 := fun a => by
    dsimp only [σ]; rw [hF0_zero_right a, mul_star_self_eq_norm_sq, hc0_norm]; simp
  have hσ_zero_l : ∀ b, σ 0 b = 1 := fun b => by
    dsimp only [σ]; rw [hF0_zero_left b, mul_star_self_eq_norm_sq, hc0_norm]; simp
  have hσ_coc : ∀ a b c, σ a b * σ (a + b) c = σ b c * σ a (b + c) := by
    intro a b c
    have h := hF0_coc a b c
    calc σ a b * σ (a + b) c = (F0 a b * F0 (a + b) c) * (star c0 * star c0) := by
          simp only [σ]; ring
      _ = (F0 b c * F0 a (b + c)) * (star c0 * star c0) := by rw [h]
      _ = σ b c * σ a (b + c) := by simp only [σ]; ring
  -- Commutator `κ a b = σ a b * star (σ b a)` is bi-additive and alternating!
  let κ : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun a b => σ a b * star (σ b a)
  have hσ_unit : ∀ x y, σ x y * star (σ x y) = 1 := fun x y => by
    rw [mul_star_self_eq_norm_sq, hσ_norm]; simp
  have hκ_add_left : ∀ a b c, κ (a + b) c = κ a c * κ b c := by
    intro a b c
    have h1 := hσ_coc a b c
    have h2 := hσ_coc a c b
    have h3 := hσ_coc c a b
    have hprod : (σ a b * σ (a + b) c) * (σ c a * σ (c + a) b) * (σ c b * σ a (c + b)) =
        (σ b c * σ a (b + c)) * (σ a b * σ c (a + b)) * (σ a c * σ (a + c) b) := by
      rw [h1, h3, ← h2]
    rw [add_comm c a, add_comm c b] at hprod
    have hcancel : σ (a + b) c * σ c a * σ c b = σ b c * σ c (a + b) * σ a c := by
      have hne3 : σ a b * σ (a + c) b * σ a (b + c) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hσ_ne _ _) (hσ_ne _ _)) (hσ_ne _ _)
      apply mul_left_cancel₀ hne3
      calc (σ a b * σ (a + c) b * σ a (b + c)) * (σ (a + b) c * σ c a * σ c b)
          = (σ a b * σ (a + b) c) * (σ c a * σ (a + c) b) * (σ c b * σ a (b + c)) := by ring
        _ = (σ b c * σ a (b + c)) * (σ a b * σ c (a + b)) * (σ a c * σ (a + c) b) := hprod
        _ = (σ a b * σ (a + c) b * σ a (b + c)) * (σ b c * σ c (a + b) * σ a c) := by ring
    calc κ (a + b) c = σ (a + b) c * star (σ c (a + b)) *
            (σ c a * star (σ c a)) * (σ c b * star (σ c b)) := by
          rw [hσ_unit, hσ_unit, mul_one, mul_one]
      _ = (σ (a + b) c * σ c a * σ c b) * star (σ c (a + b)) * star (σ c a) * star (σ c b) := by ring
      _ = (σ b c * σ c (a + b) * σ a c) * star (σ c (a + b)) * star (σ c a) * star (σ c b) := by
          rw [hcancel]
      _ = (σ c (a + b) * star (σ c (a + b))) * (σ a c * star (σ c a)) * (σ b c * star (σ c b)) := by ring
      _ = κ a c * κ b c := by rw [hσ_unit, one_mul]
  have hκ_skew : ∀ a b, κ b a = star (κ a b) := fun a b => by
    simp only [κ, star_mul', star_star, mul_comm]
  have hκ_add_right : ∀ a b c, κ a (b + c) = κ a b * κ a c := by
    intro a b c
    rw [← star_star (κ a (b + c)), ← hκ_skew, hκ_add_left, star_mul', ← hκ_skew, ← hκ_skew,
      mul_comm]
  have hκ_zero_l : ∀ b, κ 0 b = 1 := fun b => by simp [κ, hσ_zero_l, hσ_zero_r]
  have hκ_nsmul_l : ∀ (k : ℕ) a b, κ (k • a) b = κ a b ^ k := by
    intro k a b; induction k with
    | zero => simp [hκ_zero_l]
    | succ k ih => rw [succ_nsmul, hκ_add_left, ih, pow_succ]
  have hκ_pow_p : ∀ a b, κ a b ^ p = 1 := by
    intro a b
    rw [← hκ_nsmul_l p a b]
    have hp0 : p • a = 0 := by
      ext i; simp
    rw [hp0, hκ_zero_l]
  -- Extract unique `A a b : ZMod p` with `ZMod.stdAddChar (A a b) = κ a b`.
  have hA_ex : ∀ a b, ∃! t : ZMod p, ZMod.stdAddChar t = κ a b :=
    fun a b => exists_stdAddChar_of_pow_eq_one (hκ_pow_p a b)
  choose A hA _ using hA_ex
  have hA_add_l : ∀ a b c, A (a + b) c = A a c + A b c := fun a b c =>
    stdAddChar_injective (by rw [AddChar.map_add_eq_mul, hA, hA, hA, hκ_add_left])
  have hA_add_r : ∀ a b c, A a (b + c) = A a b + A a c := fun a b c =>
    stdAddChar_injective (by rw [AddChar.map_add_eq_mul, hA, hA, hA, hκ_add_right])
  have hA_skew : ∀ a b, A b a = -A a b := fun a b =>
    stdAddChar_injective (by rw [← star_stdAddChar, hA, hA, hκ_skew])
  have hA_smul_l : ∀ (s : ZMod p) a b, A (s • a) b = s * A a b := by
    intro s a b
    have hnat : ∀ k : ℕ, A (k • a) b = (k : ZMod p) * A a b := by
      intro k; induction k with
      | zero =>
        have hA0 : A 0 b = 0 :=
          stdAddChar_injective (by rw [hA, AddChar.map_zero_eq_one, hκ_zero_l])
        simp [hA0]
      | succ k ih => rw [succ_nsmul, hA_add_l, ih]; push_cast; ring
    have hs : s • a = s.val • a := by
      ext i; simp
    rw [hs, hnat s.val, ZMod.natCast_zmod_val]
  have hA_smul_r : ∀ (s : ZMod p) a b, A a (s • b) = s * A a b := by
    intro s a b
    rw [← neg_neg (A a (s • b)), ← hA_skew, hA_smul_l, hA_skew]; ring
  -- Divide `A` by `2` (valid since `p` is an odd prime!).
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hprime : p.Prime := Fact.out
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hprime.two_le
    exact hp2 (le_antisymm hle hge)
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun a =>
        { toFun := fun b => inv2 * A a b
          map_add' := fun b c => by rw [hA_add_r, mul_add]
          map_smul' := fun s b => by simp [hA_smul_r]; ring }
      map_add' := fun a b => by ext c; simp [hA_add_l, mul_add]
      map_smul' := fun s a => by ext c; simp [hA_smul_l]; ring }
  -- Form symmetric normalized cocycle `σ1 a b = σ a b * star (ZMod.stdAddChar (B a b))`.
  let σ1 : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ :=
    fun a b => σ a b * star (ZMod.stdAddChar (B a b))
  have hσ1_norm : ∀ a b, ‖σ1 a b‖ = 1 := fun a b => by
    simp [σ1, hσ_norm]
  have hσ1_zero_r : ∀ a, σ1 a 0 = 1 := fun a => by
    simp [σ1, hσ_zero_r]
  have hσ1_coc : ∀ a b c, σ1 a b * σ1 (a + b) c = σ1 b c * σ1 a (b + c) := by
    intro a b c
    have hB : B a b + B (a + b) c = B b c + B a (b + c) := by
      simp only [map_add, LinearMap.add_apply]; ring
    have hchi : star (ZMod.stdAddChar (B a b)) * star (ZMod.stdAddChar (B (a + b) c)) =
        star (ZMod.stdAddChar (B b c)) * star (ZMod.stdAddChar (B a (b + c))) := by
      rw [← star_mul', ← star_mul', ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hB]
    calc σ1 a b * σ1 (a + b) c
        = (σ a b * σ (a + b) c) * (star (ZMod.stdAddChar (B a b)) * star (ZMod.stdAddChar (B (a + b) c))) := by
          simp only [σ1]; ring
      _ = (σ b c * σ a (b + c)) * (star (ZMod.stdAddChar (B b c)) * star (ZMod.stdAddChar (B a (b + c)))) := by
          rw [hσ_coc, hchi]
      _ = σ1 b c * σ1 a (b + c) := by simp only [σ1]; ring
  have hσ1_symm : ∀ a b, σ1 a b = σ1 b a := by
    intro a b
    have hBdiff : B a b - B b a = A a b := by
      change inv2 * A a b - inv2 * A b a = A a b
      rw [hA_skew a b]
      have : inv2 * A a b - inv2 * -A a b = (2 : ZMod p) * inv2 * A a b := by ring
      rw [this, mul_inv_cancel₀ h2_ne, one_mul]
    have hchi_eq : ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B b a)) = κ a b := by
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, hBdiff, hA]
    have hch1 : ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b)) = 1 := by
      rw [mul_star_self_eq_norm_sq, norm_stdAddChar]; simp
    calc σ1 a b = σ a b * star (ZMod.stdAddChar (B a b)) * (σ b a * star (σ b a)) := by
          rw [hσ_unit, mul_one]
      _ = κ a b * σ b a * star (ZMod.stdAddChar (B a b)) := by dsimp only [κ]; ring
      _ = (ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B b a))) * σ b a *
          star (ZMod.stdAddChar (B a b)) := by rw [hchi_eq]
      _ = (ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b))) *
          (σ b a * star (ZMod.stdAddChar (B b a))) := by ring
      _ = σ1 b a := by rw [hch1, one_mul]
  -- Split symmetric normalized cocycle `σ1` along standard basis vectors `e_i = Pi.single i 1`.
  let e : Fin n → (Fin n → ZMod p) := fun i => Pi.single i (1 : ZMod p)
  have h1d : ∀ i : Fin n, ∃ f : ZMod p → ℂ, (∀ s, ‖f s‖ = 1) ∧
      ∀ s t : ZMod p, f (s + t) = f s * f t * σ1 (s • e i) (t • e i) := by
    intro i
    let P : ℕ → ℂ := Nat.rec 1 (fun k acc => acc * σ1 ((k : ZMod p) • e i) (e i))
    have hP_norm : ∀ k, ‖P k‖ = 1 := by
      intro k; induction k with
      | zero => simp [P]
      | succ k ih => simp [P, ih, hσ1_norm]
    let z : ℂ := P p
    have hz_norm : ‖z‖ = 1 := hP_norm p
    let u : ℂ := Complex.exp (-(z.arg / (p : ℝ) : ℝ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := by
      have : -(z.arg / (p : ℝ) : ℝ) * Complex.I = (((-(z.arg / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      dsimp only [u]; rw [this, Complex.norm_exp_ofReal_mul_I]
    have hu_pow : u ^ p * z = 1 := by
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      have hz_exp : z = Complex.exp ((z.arg : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I z; simpa [hz_norm] using this.symm
      dsimp only [u]
      rw [← Complex.exp_nat_mul]
      conv_lhs => arg 2; rw [hz_exp]
      rw [← Complex.exp_add]
      have h0 : (p : ℂ) * (-(z.arg / (p : ℝ) : ℝ) * Complex.I) + (z.arg : ℂ) * Complex.I = 0 := by
        push_cast; field_simp; ring
      rw [h0, Complex.exp_zero]
    let g : ℕ → ℂ := fun k => u ^ k * P k
    have hg_norm : ∀ k, ‖g k‖ = 1 := fun k => by
      simp [g, norm_pow, hu_norm, hP_norm]
    have hg_add : ∀ a b : ℕ, g (a + b) = g a * g b * σ1 ((a : ZMod p) • e i) ((b : ZMod p) • e i) := by
      intro a b; induction b with
      | zero => simp [g, P, hσ1_zero_r]
      | succ b ih =>
        have hstep : g (a + (b + 1)) = g (a + b) * u * σ1 (((a + b : ℕ) : ZMod p) • e i) (e i) := by
          simp only [g, ← add_assoc, P, pow_succ]; ring
        have hstep_b : g (b + 1) = g b * u * σ1 ((b : ZMod p) • e i) (e i) := by
          simp only [g, P, pow_succ]; ring
        rw [hstep, ih, hstep_b]
        have hcoc := hσ1_coc ((a : ZMod p) • e i) ((b : ZMod p) • e i) (e i)
        have hadd1 : ((a : ZMod p) • e i) + ((b : ZMod p) • e i) = (((a + b : ℕ) : ZMod p) • e i) := by
          rw [← add_smul]; push_cast; rfl
        have hadd2 : ((b : ZMod p) • e i) + (e i) = (((b + 1 : ℕ) : ZMod p) • e i) := by
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        rw [hadd1, hadd2] at hcoc
        calc g a * g b * σ1 ((a : ZMod p) • e i) ((b : ZMod p) • e i) * u *
              σ1 (((a + b : ℕ) : ZMod p) • e i) (e i)
            = g a * g b * u * (σ1 ((a : ZMod p) • e i) ((b : ZMod p) • e i) *
              σ1 (((a + b : ℕ) : ZMod p) • e i) (e i)) := by ring
          _ = g a * g b * u * (σ1 ((b : ZMod p) • e i) (e i) *
              σ1 ((a : ZMod p) • e i) (((b + 1 : ℕ) : ZMod p) • e i)) := by rw [hcoc]
          _ = g a * (g b * u * σ1 ((b : ZMod p) • e i) (e i)) *
              σ1 ((a : ZMod p) • e i) (((b + 1 : ℕ) : ZMod p) • e i) := by ring
    have hg_mod : ∀ k : ℕ, g (k % p) = g k := by
      have hper : ∀ m : ℕ, g (m + p) = g m := by
        intro m
        rw [hg_add, show g p = 1 from hu_pow, ZMod.natCast_self, zero_smul, hσ1_zero_r, mul_one, mul_one]
      intro k
      have hdiv : k = k % p + p * (k / p) := (Nat.mod_add_div k p).symm
      conv_rhs => rw [hdiv]
      induction (k / p) with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
    refine ⟨fun s => g s.val, fun s => hg_norm s.val, fun s t => ?_⟩
    dsimp only
    rw [ZMod.val_add, hg_mod, hg_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  choose fi hfi_norm hfi_add using h1d
  -- Fold along coordinates `0, 1, ..., n-1` to split `σ1` on all of `𝔽ₚⁿ`.
  let trunc : ∀ k : ℕ, (Fin n → ZMod p) → (Fin n → ZMod p) :=
    fun k x j => if j.val < k then x j else 0
  have htrunc_add : ∀ k x y, trunc k (x + y) = trunc k x + trunc k y := by
    intro k x y; ext j; simp only [trunc, Pi.add_apply]; split_ifs <;> simp
  have htrunc_zero : ∀ x, trunc 0 x = 0 := fun x => by ext j; simp [trunc]
  have htrunc_n : ∀ x, trunc n x = x := fun x => by ext j; simp [trunc, j.isLt]
  have htrunc_succ : ∀ (k : ℕ) (hk : k < n) (x : Fin n → ZMod p),
      trunc (k + 1) x = trunc k x + x ⟨k, hk⟩ • e ⟨k, hk⟩ := by
    intro k hk x; ext j
    simp only [trunc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
    by_cases hlt : j.val < k
    · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt1 : j.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hne]
    · by_cases heq : j.val = k
      · have hj : j = ⟨k, hk⟩ := Fin.ext heq
        subst hj; simp
      · have hne : j ≠ ⟨k, hk⟩ := fun h => heq (congr_arg Fin.val h)
        have hlt1 : ¬(j.val < k + 1) := by omega
        simp [hlt, hlt1, hne]
  have h4coc : ∀ X X' Y Y' : Fin n → ZMod p,
      σ1 X Y * σ1 X' Y' * σ1 (X + Y) (X' + Y') =
      σ1 X X' * σ1 Y Y' * σ1 (X + X') (Y + Y') := by
    intro X X' Y Y'
    have h1 := hσ1_coc X Y (X' + Y')
    have h2 := hσ1_coc X X' (Y + Y')
    have h3 := hσ1_coc Y X' Y'
    have h4 := hσ1_coc X' Y Y'
    have h34 : σ1 X' Y' * σ1 Y (X' + Y') = σ1 Y Y' * σ1 X' (Y + Y') := by
      rw [← h3, ← h4, hσ1_symm Y X', add_comm Y X']
    have hsum_eq : Y + (X' + Y') = X' + (Y + Y') := by abel
    calc σ1 X Y * σ1 X' Y' * σ1 (X + Y) (X' + Y')
        = σ1 X' Y' * (σ1 X Y * σ1 (X + Y) (X' + Y')) := by ring
      _ = σ1 X' Y' * (σ1 Y (X' + Y') * σ1 X (Y + (X' + Y'))) := by rw [h1]
      _ = (σ1 X' Y' * σ1 Y (X' + Y')) * σ1 X (X' + (Y + Y')) := by rw [hsum_eq]; ring
      _ = (σ1 Y Y' * σ1 X' (Y + Y')) * σ1 X (X' + (Y + Y')) := by rw [h34]
      _ = σ1 Y Y' * (σ1 X' (Y + Y') * σ1 X (X' + (Y + Y'))) := by ring
      _ = σ1 Y Y' * (σ1 X X' * σ1 (X + X') (Y + Y')) := by rw [← h2]
      _ = σ1 X X' * σ1 Y Y' * σ1 (X + X') (Y + Y') := by ring
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ vk : (Fin n → ZMod p) → ℂ, (∀ x, ‖vk x‖ = 1) ∧
        ∀ x y, vk (x + y) = vk x * vk y * σ1 (trunc k x) (trunc k y) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 1, fun _ => norm_one, fun x y => by simp [htrunc_zero, hσ1_zero_r]⟩
    | succ k ih =>
      intro hk
      obtain ⟨vk, hvk_norm, hvk_add⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k, hk⟩
      let vk1 : (Fin n → ZMod p) → ℂ := fun x => vk x * fi i (x i) * σ1 (trunc k x) (x i • e i)
      refine ⟨vk1, fun x => by simp [vk1, hvk_norm, hfi_norm, hσ1_norm], fun x y => ?_⟩
      dsimp only [vk1]
      rw [hvk_add x y, Pi.add_apply, hfi_add i (x i) (y i), htrunc_add k x y, add_smul,
        htrunc_succ k hk x, htrunc_succ k hk y]
      have h4 := h4coc (trunc k x) (x i • e i) (trunc k y) (y i • e i)
      calc vk x * vk y * σ1 (trunc k x) (trunc k y) *
            (fi i (x i) * fi i (y i) * σ1 (x i • e i) (y i • e i)) *
            σ1 (trunc k x + trunc k y) (x i • e i + y i • e i)
          = vk x * fi i (x i) * (vk y * fi i (y i)) *
            (σ1 (trunc k x) (trunc k y) * σ1 (x i • e i) (y i • e i) *
              σ1 (trunc k x + trunc k y) (x i • e i + y i • e i)) := by ring
        _ = vk x * fi i (x i) * (vk y * fi i (y i)) *
            (σ1 (trunc k x) (x i • e i) * σ1 (trunc k y) (y i • e i) *
              σ1 (trunc k x + x i • e i) (trunc k y + y i • e i)) := by rw [h4]
        _ = vk x * fi i (x i) * σ1 (trunc k x) (x i • e i) *
            (vk y * fi i (y i) * σ1 (trunc k y) (y i • e i)) *
            σ1 (trunc k x + x i • e i) (trunc k y + y i • e i) := by ring
  obtain ⟨v, hv_norm, hv_add⟩ := hind n le_rfl
  refine ⟨c0, v, B, hc0_norm, hv_norm, fun a b => ?_⟩
  have hv_ab : v (a + b) = v a * v b * σ1 a b := by
    simpa [htrunc_n] using hv_add a b
  have hvs : ∀ x, v x * star (v x) = 1 := fun x => by rw [mul_star_self_eq_norm_sq, hv_norm]; simp
  have hcs : c0 * star c0 = 1 := by rw [mul_star_self_eq_norm_sq, hc0_norm]; simp
  have hBs : ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b)) = 1 := by
    rw [mul_star_self_eq_norm_sq, norm_stdAddChar]; simp
  calc F0 a b = F0 a b * (c0 * star c0) * (ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b))) *
          (v a * star (v a)) * (v b * star (v b)) := by
        rw [hcs, hBs, hvs, hvs]; ring
    _ = c0 * ZMod.stdAddChar (B a b) * (v a * v b * (F0 a b * star c0 * star (ZMod.stdAddChar (B a b)))) *
        star (v a) * star (v b) := by ring
    _ = c0 * ZMod.stdAddChar (B a b) * v (a + b) * star (v a) * star (v b) := by
        rw [← hv_ab]

/-! #### Theorem A.1 and Corollary A.4: Near-Equality Stability -/

/-- Theorem A.1 (Near-equality stability in reflected coordinates): for any 1-bounded
`f : 𝔽ₚⁿ × 𝔽ₚⁿ → ℂ` (odd prime `p ≠ 2`), there exists a global test phase
`s(x, y) = a x * b y * c (x - y) * ZMod.stdAddChar (B x y)` (with `‖a‖ = ‖b‖ = ‖c‖ = 1`)
such that `E_{x,y} ‖f (x, y) - s (x, y)‖² ≤ 32768 * (1 - cubeAvg f)`. -/
@[category API, AMS 5 11]
private lemma near_equality_stability {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ∃ (a b c : (Fin n → ZMod p) → ℂ)
      (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      (∀ x, ‖a x‖ = 1) ∧ (∀ y, ‖b y‖ = 1) ∧ (∀ d, ‖c d‖ = 1) ∧
      ravg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        ‖f z - a z.1 * b z.2 * c (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2)‖ ^ 2) ≤
      32768 * (1 - cubeAvg f) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set ε : ℝ := 1 - cubeAvg f
  have hε0 : 0 ≤ ε := by
    have hle : cubeAvg f ≤ 1 := by
      unfold cubeAvg
      simp_rw [boxNorm4_eq_boxNorm4']
      calc ravg (fun h => boxNorm4' (multiplicativeDerivative (h, h) f))
          ≤ ravg (fun _ => (1 : ℝ)) := ravg_mono fun h => boxNorm4'_le_one fun z => by
            simp only [multiplicativeDerivative, norm_mul, norm_star]
            exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
        _ = 1 := ravg_const _
    linarith
  by_cases hbig : (1 : ℝ) / 16384 ≤ ε
  · -- Trivial case `ε ≥ 1/16384`: choose constant phase `u0` with `Re E f * star u0 ≥ 0`.
    let μ : ℂ := avg f
    let u0 : ℂ := if μ = 0 then 1 else μ / (‖μ‖ : ℂ)
    have hu0 : ‖u0‖ = 1 := by
      dsimp only [u0]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hre_nn : 0 ≤ (avg (fun z => f z * star u0)).re := by
      have : avg (fun z => f z * star u0) = μ * star u0 := by
        unfold avg μ; dsimp only; rw [← Finset.sum_mul, ← mul_assoc]; rfl
      rw [this]; dsimp only [u0]; split_ifs with h0
      · simp [h0]
      · have hprod : μ * star (μ / (‖μ‖ : ℂ)) = (‖μ‖ : ℂ) := by
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal, mul_div_assoc',
            ← Complex.star_def, mul_star_self_eq_norm_sq, Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
        rw [hprod, Complex.ofReal_re]; exact norm_nonneg _
    refine ⟨fun _ => u0, fun _ => 1, fun _ => 1, 0,
      fun _ => hu0, fun _ => norm_one, fun _ => norm_one, ?_⟩
    have hbd : ravg (fun z => ‖f z - u0 * 1 * 1 * ZMod.stdAddChar ((0 : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) z.1 z.2)‖ ^ 2) ≤ 2 := by
      have h1 : ∀ z, ‖f z - u0 * 1 * 1 * ZMod.stdAddChar ((0 : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) z.1 z.2)‖ ^ 2 =
          ‖f z‖ ^ 2 + 1 - 2 * (f z * star u0).re := by
        intro z
        simp only [LinearMap.zero_apply, AddChar.map_zero_eq_one, mul_one]
        rw [norm_sub_sq (𝕜 := ℂ), hu0, one_pow]
        have hin : RCLike.re (inner ℂ (f z) u0) = (f z * star u0).re := by
          change (u0 * star (f z)).re = (f z * star u0).re
          have hconj : star (f z * star u0) = u0 * star (f z) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        rw [hin]; ring
      simp_rw [h1, ravg_sub, ravg_add, ravg_const, ravg_const_mul]
      have hf2 : ravg (fun z => ‖f z‖ ^ 2) ≤ 1 :=
        (ravg_mono fun z => by nlinarith [hf z, norm_nonneg (f z)]).trans (ravg_const 1).le
      have havg_re : ravg (fun z => (f z * star u0).re) = (avg (fun z => f z * star u0)).re :=
        (avg_re _).symm
      linarith
    linarith
  · -- Main case `ε < 1/16384`.
    push Not at hbig
    -- Polar decomposition `f z = ‖f z‖ * g z` with `‖g z‖ = 1`.
    let g : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ := fun z =>
      if f z = 0 then 1 else f z / (‖f z‖ : ℂ)
    have hg_norm : ∀ z, ‖g z‖ = 1 := fun z => by
      dsimp only [g]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hfg : ∀ z, f z = (‖f z‖ : ℂ) * g z := fun z => by
      dsimp only [g]; split_ifs with h0
      · simp [h0]
      · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
    -- Relate `cubeAvg f` to the cube product of `m = |f|` and `C = cube(g)`.
    let Ccube : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) →
        (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ :=
      fun X Y a b c =>
        rectProd (multiplicativeDerivative (b, b) g) (X, X + a, Y - b, Y - b - c)
    let mcube : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) →
        (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ :=
      fun X Y a b c =>
        ‖f (X, Y - b)‖ * ‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
        ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖
    have hcube_eq : cubeAvg f =
        ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
          mcube X Y a b c * (Ccube X Y a b c).re))))) := by
      -- Rewrite `cubeAvg f` by shifting `(x0, x1, y0, y1) = (X, X+a, Y-b, Y-b-c)`.
      have hinner : ∀ b : Fin n → ZMod p,
          boxNorm4' (multiplicativeDerivative (b, b) f) =
          ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun c =>
            mcube X Y a b c * (Ccube X Y a b c).re)))) := by
        intro b
        have hre : boxNorm4' (multiplicativeDerivative (b, b) f) =
            (avg (fun w : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) =>
              rectProd (multiplicativeDerivative (b, b) f) w)).re := rfl
        rw [hre]
        let e : ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) ≃
            ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) :=
          { toFun := fun ⟨X, Y, a, c⟩ => (X, X + a, Y - b, Y - b - c)
            invFun := fun ⟨x0, x1, y0, y1⟩ => (x0, y0 + b, x1 - x0, y0 - y1)
            left_inv := fun ⟨X, Y, a, c⟩ => by
              simp only [Prod.mk.injEq]; exact ⟨trivial, by abel, by abel, by abel⟩
            right_inv := fun ⟨x0, x1, y0, y1⟩ => by
              simp only [Prod.mk.injEq]; exact ⟨trivial, by abel, by abel, by abel⟩ }
        rw [← avg_equiv e, avg_re, ravg_prod]
        refine ravg_congr fun X => ?_
        rw [ravg_prod]
        refine ravg_congr fun Y => ?_
        rw [ravg_prod]
        refine ravg_congr fun a => ravg_congr fun c => ?_
        have hfac : rectProd (multiplicativeDerivative (b, b) f) (e (X, Y, a, c)) =
            (mcube X Y a b c : ℂ) * Ccube X Y a b c := by
          have h1 : Y - b + b = Y := by abel
          have h2 : Y - b - c + b = Y - c := by abel
          have hmd : ∀ z, multiplicativeDerivative (b, b) f z =
              ((‖f z‖ * ‖f (z + (b, b))‖ : ℝ) : ℂ) * multiplicativeDerivative (b, b) g z := by
            intro z
            simp only [multiplicativeDerivative]
            conv_lhs => arg 1; rw [hfg z]
            conv_lhs => arg 2; rw [hfg (z + (b, b))]
            simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
            push_cast; ring
          simp only [e, Equiv.coe_fn_mk, rectProd, Ccube, mcube, hmd, Prod.mk_add_mk, h1, h2,
            star_mul', Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        rw [hfac, Complex.re_ofReal_mul]
      unfold cubeAvg
      simp_rw [boxNorm4_eq_boxNorm4', hinner]
      rw [ravg_comm (f := fun b X => _)]
      refine ravg_congr fun X => ?_
      rw [ravg_comm (f := fun b Y => _)]
      refine ravg_congr fun Y => ?_
      exact ravg_comm (f := fun b a => _)
    have hm_le1 : ∀ X Y a b c, 0 ≤ mcube X Y a b c ∧ mcube X Y a b c ≤ 1 := by
      intro X Y a b c
      dsimp only [mcube]
      constructor
      · positivity
      · exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀
          (mul_le_one₀ (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _))
          (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _))
          (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)
    have hC_re_le1 : ∀ X Y a b c, (Ccube X Y a b c).re ≤ 1 := by
      intro X Y a b c
      have hn : ‖Ccube X Y a b c‖ = 1 := by
        simp [Ccube, rectProd, multiplicativeDerivative, hg_norm]
      exact (Complex.re_le_norm _).trans hn.le
    have h1m_le_eps : ravg (fun z => 1 - ‖f z‖) ≤ ε := by
      have hm_le_f : ∀ X Y a b c, mcube X Y a b c ≤ ‖f (X, Y - b)‖ := by
        intro X Y a b c
        dsimp only [mcube]
        have h7 : ‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
            ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖ ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀
            (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _))
            (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)
        calc ‖f (X, Y - b)‖ * ‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
              ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖
            = ‖f (X, Y - b)‖ * (‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
              ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖) := by ring
          _ ≤ ‖f (X, Y - b)‖ * 1 := mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
          _ = ‖f (X, Y - b)‖ := mul_one _
      have havg_f : ravg (fun z => ‖f z‖) =
          ravg (fun X : Fin n → ZMod p => ravg (fun Y : Fin n → ZMod p =>
            ravg (fun _ : Fin n → ZMod p => ravg (fun b : Fin n → ZMod p =>
              ravg (fun _ : Fin n → ZMod p => ‖f (X, Y - b)‖))))) := by
        rw [ravg_prod]
        refine ravg_congr fun X => ?_
        have h1 : ∀ Y b : Fin n → ZMod p, ravg (fun _ : Fin n → ZMod p => ‖f (X, Y - b)‖) = ‖f (X, Y - b)‖ :=
          fun Y b => ravg_const _
        simp_rw [h1, ravg_const]
        rw [ravg_comm]
        have hsh : ∀ b : Fin n → ZMod p, ravg (fun Y => ‖f (X, Y - b)‖) = ravg (fun Y => ‖f (X, Y)‖) := by
          intro b
          have := ravg_add_right (-b) (fun Y => ‖f (X, Y)‖)
          simpa [sub_eq_add_neg] using this
        simp_rw [hsh, ravg_const]
      have hcube_le_m : cubeAvg f ≤
          ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))) := by
        rw [hcube_eq]
        refine ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => ?_
        calc mcube X Y a b c * (Ccube X Y a b c).re
            ≤ mcube X Y a b c * 1 := mul_le_mul_of_nonneg_left (hC_re_le1 X Y a b c) (hm_le1 X Y a b c).1
          _ = mcube X Y a b c := mul_one _
      have hm_le_avg : ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))) ≤
          ravg (fun z => ‖f z‖) := by
        rw [havg_f]
        exact ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => hm_le_f X Y a b c
      rw [ravg_sub, ravg_const]
      linarith
    have h1C_le_2eps :
        ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
          ‖1 - Ccube X Y a b c‖ ^ 2))))) ≤ 4 * ε := by
      have hpt : ∀ X Y a b c, ‖1 - Ccube X Y a b c‖ ^ 2 ≤
          2 * ((1 - mcube X Y a b c * (Ccube X Y a b c).re) + (1 - mcube X Y a b c)) := by
        intro X Y a b c
        have hn : ‖Ccube X Y a b c‖ = 1 := by
          simp [Ccube, rectProd, multiplicativeDerivative, hg_norm]
        have hsq : ‖1 - Ccube X Y a b c‖ ^ 2 = 2 * (1 - (Ccube X Y a b c).re) := by
          rw [norm_sub_sq (𝕜 := ℂ), norm_one, hn, one_pow]
          have hin : RCLike.re (inner ℂ (1 : ℂ) (Ccube X Y a b c)) = (Ccube X Y a b c).re := by
            simp [inner]
          rw [hin]; ring
        rw [hsq]
        have hC_ge : -1 ≤ (Ccube X Y a b c).re := by
          have := neg_abs_le (Ccube X Y a b c).re
          have habs : |(Ccube X Y a b c).re| ≤ 1 :=
            (Complex.abs_re_le_norm _).trans hn.le
          linarith
        nlinarith [(hm_le1 X Y a b c).1, (hm_le1 X Y a b c).2, hC_re_le1 X Y a b c]
      calc ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
              ‖1 - Ccube X Y a b c‖ ^ 2)))))
          ≤ ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
              2 * ((1 - mcube X Y a b c * (Ccube X Y a b c).re) + (1 - mcube X Y a b c))))))) :=
            ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => hpt X Y a b c
        _ = 2 * ((1 - cubeAvg f) +
            (1 - ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))))) := by
            simp only [ravg_const_mul, ravg_add, ravg_sub, ravg_const, ← hcube_eq]
        _ ≤ 4 * ε := by
            have hle : cubeAvg f ≤ ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))) := by
              rw [hcube_eq]
              refine ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => ?_
              have := mul_le_mul_of_nonneg_left (hC_re_le1 X Y a b c) (hm_le1 X Y a b c).1
              linarith
            linarith
    -- Pick `(X, Y)` where the `(a, b, c)` defect average is `≤ 4 * ε`.
    have hXY_ex : ∃ XY : (Fin n → ZMod p) × (Fin n → ZMod p),
        ravg (fun a => ravg (fun b => ravg (fun c => ‖1 - Ccube XY.1 XY.2 a b c‖ ^ 2))) ≤ 4 * ε := by
      obtain ⟨XY, hXY⟩ := exists_le_ravg (fun XY : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        ravg (fun a => ravg (fun b => ravg (fun c => ‖1 - Ccube XY.1 XY.2 a b c‖ ^ 2))))
      rw [ravg_prod] at hXY
      exact ⟨XY, hXY.trans h1C_le_2eps⟩
    obtain ⟨⟨X, Y⟩, hXY⟩ := hXY_ex
    -- Define rectangle phase `F a b = g(X+a, Y-b) g(X, Y) star g(X+a, Y) star g(X, Y-b)`.
    let F : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun a b =>
      g (X + a, Y - b) * g (X, Y) * star (g (X + a, Y)) * star (g (X, Y - b))
    have hF_norm : ∀ a b, ‖F a b‖ = 1 := fun a b => by
      simp [F, hg_norm]
    have hdef_eq : ∀ a b c, cocycleDefect F a b c = Ccube X Y a b c := by
      intro a b c
      have hgu : ∀ z, g z * star (g z) = 1 := fun z => by rw [mul_star_self_eq_norm_sq, hg_norm]; simp
      simp only [cocycleDefect, F, Ccube, rectProd, multiplicativeDerivative, Prod.mk_add_mk,
        star_mul', star_star]
      have h1 : Y - b + b = Y := by abel
      have h2 : Y - b - c + b = Y - c := by abel
      have h3 : Y - (b + c) = Y - b - c := by abel
      rw [h1, h2, h3, ← add_assoc X a b]
      calc g (X + b, Y - c) * g (X, Y) * star (g (X + b, Y)) * star (g (X, Y - c)) *
            (g (X + a, Y - b - c) * g (X, Y) * star (g (X + a, Y)) * star (g (X, Y - b - c))) *
            (star (g (X + a + b, Y - c)) * star (g (X, Y)) * g (X + a + b, Y) * g (X, Y - c)) *
            (star (g (X + a, Y - b)) * star (g (X, Y)) * g (X + a, Y) * g (X, Y - b))
          = (g (X, Y) * star (g (X, Y))) * (g (X, Y) * star (g (X, Y))) *
            (g (X, Y - c) * star (g (X, Y - c))) * (g (X + a, Y) * star (g (X + a, Y))) *
            (g (X, Y - b) * star (g (X + b, Y)) * (star (g (X, Y - b - c)) * g (X + b, Y - c)) *
            (star (g (X + a, Y - b)) * g (X + a + b, Y)) *
            (g (X + a, Y - b - c) * star (g (X + a + b, Y - c)))) := by ring
        _ = g (X, Y - b) * star (g (X + b, Y)) * (star (g (X, Y - b - c)) * g (X + b, Y - c)) *
            (star (g (X + a, Y - b)) * g (X + a + b, Y)) *
            (g (X + a, Y - b - c) * star (g (X + a + b, Y - c))) := by
              simp only [hgu, one_mul]
    -- Apply Lemma A.2 with `q = √(4 * ε) < 1/64`!
    set q : ℝ := Real.sqrt (4 * ε)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq_sq : q ^ 2 = 4 * ε := Real.sq_sqrt (by linarith)
    have hq_le : q ≤ 1 / 64 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 64)]
      apply Real.sqrt_le_sqrt
      linarith
    have hdef_F : ravg (fun a => ravg (fun b => ravg (fun x => ‖1 - cocycleDefect F x a b‖ ^ 2))) ≤ q ^ 2 := by
      rw [hq_sq]
      -- Permute `(a, b, x)` to `(x, a, b)` using `ravg_comm`.
      have hperm : ravg (fun a => ravg (fun b => ravg (fun x => ‖1 - cocycleDefect F x a b‖ ^ 2))) =
          ravg (fun x => ravg (fun a => ravg (fun b => ‖1 - Ccube X Y x a b‖ ^ 2))) := by
        simp_rw [hdef_eq]
        calc ravg (fun a => ravg (fun b => ravg (fun x => ‖1 - Ccube X Y x a b‖ ^ 2)))
            = ravg (fun a => ravg (fun x => ravg (fun b => ‖1 - Ccube X Y x a b‖ ^ 2))) :=
              ravg_congr fun a => ravg_comm _
          _ = ravg (fun x => ravg (fun a => ravg (fun b => ‖1 - Ccube X Y x a b‖ ^ 2))) :=
              ravg_comm _
      rw [hperm]; exact hXY
    obtain ⟨F0, hF0_norm, hF0_coc, hF_F0⟩ := cocycle_correction F hF_norm hq0 hq_le hdef_F
    -- Apply Lemma A.3 to `F0`.
    obtain ⟨c0, v0, B0, hc0_norm, hv0_norm, hF0_form⟩ := exact_cocycle_structure hp2 F0 hF0_norm hF0_coc
    -- Reconstruct the global reflected test phase `s(x, y)`.
    let a_fn : (Fin n → ZMod p) → ℂ := fun x =>
      c0 * g (x, Y) * star (g (X, Y)) * star (v0 (x - X)) *
      ZMod.stdAddChar (B0 x Y - B0 X Y)
    let b_fn : (Fin n → ZMod p) → ℂ := fun y =>
      g (X, y) * star (v0 (Y - y)) * ZMod.stdAddChar (B0 X y)
    let c_fn : (Fin n → ZMod p) → ℂ := fun d => v0 (d + (Y - X))
    let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := -B0
    have ha_norm : ∀ x, ‖a_fn x‖ = 1 := fun x => by
      simp [a_fn, hc0_norm, hg_norm, hv0_norm]
    have hb_norm : ∀ y, ‖b_fn y‖ = 1 := fun y => by
      simp [b_fn, hg_norm, hv0_norm]
    have hc_norm : ∀ d, ‖c_fn d‖ = 1 := fun d => hv0_norm _
    refine ⟨a_fn, b_fn, c_fn, B, ha_norm, hb_norm, hc_norm, ?_⟩
    let s : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ :=
      fun z => a_fn z.1 * b_fn z.2 * c_fn (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2)
    have hs_norm : ∀ z, ‖s z‖ = 1 := fun z => by
      simp [s, ha_norm, hb_norm, hc_norm]
    have hgs_eq : ∀ a b : Fin n → ZMod p,
        ‖g (X + a, Y - b) - s (X + a, Y - b)‖ = ‖F a b - F0 a b‖ := by
      intro a b
      have hs_val : s (X + a, Y - b) =
          F0 a b * g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) := by
        simp only [s, a_fn, b_fn, c_fn, B, hF0_form a b, LinearMap.neg_apply]
        have h1 : X + a - X = a := by abel
        have h2 : Y - (Y - b) = b := by abel
        have h3 : (X + a) - (Y - b) + (Y - X) = a + b := by abel
        rw [h1, h2, h3]
        have hB_id : B0 a b = (B0 (X + a) Y - B0 X Y) + B0 X (Y - b) + -B0 (X + a) (Y - b) := by
          simp only [map_add, map_sub, LinearMap.add_apply]; ring
        have hchi : ZMod.stdAddChar (B0 a b) =
            ZMod.stdAddChar (B0 (X + a) Y - B0 X Y) * ZMod.stdAddChar (B0 X (Y - b)) *
            ZMod.stdAddChar (-B0 (X + a) (Y - b)) := by
          rw [hB_id, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        rw [hchi]; ring
      have hgu : ∀ z, g z * star (g z) = 1 := fun z => by rw [mul_star_self_eq_norm_sq, hg_norm]; simp
      have hfac : g (X + a, Y - b) - s (X + a, Y - b) =
          (g (X + a, Y) * g (X, Y - b) * star (g (X, Y))) * (F a b - F0 a b) := by
        rw [hs_val]; dsimp only [F]
        calc g (X + a, Y - b) - F0 a b * g (X + a, Y) * g (X, Y - b) * star (g (X, Y))
            = g (X + a, Y - b) * (g (X, Y) * star (g (X, Y))) *
                (g (X + a, Y) * star (g (X + a, Y))) * (g (X, Y - b) * star (g (X, Y - b))) -
              F0 a b * g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) := by
                rw [hgu, hgu, hgu]; ring
          _ = _ := by ring
      rw [hfac, norm_mul]
      have hunit : ‖g (X + a, Y) * g (X, Y - b) * star (g (X, Y))‖ = 1 := by
        simp [hg_norm]
      rw [hunit, one_mul]
    have hgs_L2 : ravg (fun z => ‖g z - s z‖ ^ 2) ≤ (64 * q) ^ 2 := by
      let e : ((Fin n → ZMod p) × (Fin n → ZMod p)) ≃ ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
        { toFun := fun ⟨a, b⟩ => (X + a, Y - b)
          invFun := fun ⟨x, y⟩ => (x - X, Y - y)
          left_inv := fun ⟨a, b⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩
          right_inv := fun ⟨x, y⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩ }
      rw [← ravg_equiv e, ravg_prod]
      have : ∀ a b, ‖g (e (a, b)) - s (e (a, b))‖ ^ 2 = ‖F a b - F0 a b‖ ^ 2 := fun a b => by
        simp only [e, Equiv.coe_fn_mk]; rw [hgs_eq]
      simp_rw [this]; exact hF_F0
    -- Pass from `‖g - s‖_2²` to `‖f - s‖_2²` using `E |f - g| = E (1 - |f|) ≤ ε`.
    have hfg_dist : ∀ z, ‖f z - g z‖ = 1 - ‖f z‖ := by
      intro z
      have : f z - g z = (((‖f z‖ - 1 : ℝ) : ℂ)) * g z := by
        conv_lhs => rw [hfg z]
        push_cast; ring
      rw [this, norm_mul, hg_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hf z])]
      ring
    have hre_gs : 1 - (1 / 2 : ℝ) * (64 * q) ^ 2 ≤ ravg (fun z => (g z * star (s z)).re) := by
      have hexp : ∀ z, ‖g z - s z‖ ^ 2 = 2 - 2 * (g z * star (s z)).re := by
        intro z
        rw [norm_sub_sq (𝕜 := ℂ), hg_norm, hs_norm, one_pow]
        have hin : RCLike.re (inner ℂ (g z) (s z)) = (g z * star (s z)).re := by
          change (s z * star (g z)).re = (g z * star (s z)).re
          have hconj : star (g z * star (s z)) = s z * star (g z) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        rw [hin]; ring
      simp_rw [hexp, ravg_sub, ravg_const, ravg_const_mul] at hgs_L2
      linarith
    have hre_fs : 1 - 16384 * ε ≤ ravg (fun z => (f z * star (s z)).re) := by
      have hdiff : ravg (fun z => (g z * star (s z)).re) - ravg (fun z => (f z * star (s z)).re) ≤ ε := by
        rw [← ravg_sub]
        calc ravg (fun z => (g z * star (s z)).re - (f z * star (s z)).re)
            ≤ ravg (fun z => 1 - ‖f z‖) := ravg_mono fun z => by
              rw [← Complex.sub_re, ← sub_mul]
              calc ((g z - f z) * star (s z)).re ≤ ‖(g z - f z) * star (s z)‖ := Complex.re_le_norm _
                _ = ‖f z - g z‖ * ‖s z‖ := by rw [norm_mul, norm_star, norm_sub_rev]
                _ = 1 - ‖f z‖ := by rw [hfg_dist, hs_norm, mul_one]
          _ ≤ ε := h1m_le_eps
      linarith [hq_sq]
    have hfs_L2 : ravg (fun z => ‖f z - s z‖ ^ 2) ≤ 2 * (1 - ravg (fun z => (f z * star (s z)).re)) := by
      have hexp : ∀ z, ‖f z - s z‖ ^ 2 = ‖f z‖ ^ 2 + 1 - 2 * (f z * star (s z)).re := by
        intro z
        rw [norm_sub_sq (𝕜 := ℂ), hs_norm, one_pow]
        have hin : RCLike.re (inner ℂ (f z) (s z)) = (f z * star (s z)).re := by
          change (s z * star (f z)).re = (f z * star (s z)).re
          have hconj : star (f z * star (s z)) = s z * star (f z) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        rw [hin]; ring
      simp_rw [hexp, ravg_sub, ravg_add, ravg_const, ravg_const_mul]
      have hf2 : ravg (fun z => ‖f z‖ ^ 2) ≤ 1 :=
        (ravg_mono fun z => by nlinarith [hf z, norm_nonneg (f z)]).trans (ravg_const 1).le
      linarith
    linarith

/-- Corollary A.4 (Near-equality stability restricted to a product of cosets `C = (a0 + H) × (b0 + H)`):
given a subspace `H ≤ 𝔽ₚⁿ` and 1-bounded `g : H × H → ℂ` representing a function on `C`,
there exists a GLOBAL test phase `s(a, b) = u a * v b * w (a - b) * ZMod.stdAddChar (B a b)`
on `𝔽ₚⁿ × 𝔽ₚⁿ` whose restriction to `(a0 + H) × (b0 + H)` approximates `g` with squared `L²` error
at most `32768 * (1 - cubeAvg g)`. -/
@[category API, AMS 5 11]
private lemma near_equality_coset_prod {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (H : Submodule (ZMod p) (Fin n → ZMod p)) [Fintype ↥H]
    (a0 b0 : Fin n → ZMod p)
    (g : ↥H × ↥H → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1) :
    ∃ (u v w : (Fin n → ZMod p) → ℂ)
      (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ (∀ d, ‖w d‖ = 1) ∧
      ravg (fun z : ↥H × ↥H =>
        ‖g z - u (a0 + z.1.1) * v (b0 + z.2.1) * w ((a0 + z.1.1) - (b0 + z.2.1)) *
          ZMod.stdAddChar (B (a0 + z.1.1) (b0 + z.2.1))‖ ^ 2) ≤
      32768 * (1 - cubeAvg g) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let d := Module.finrank (ZMod p) H
  let eH : (Fin d → ZMod p) ≃ₗ[ZMod p] ↥H := (Module.finBasis (ZMod p) H).equivFun.symm
  -- Pull `g` back to `(Fin d → ZMod p) × (Fin d → ZMod p)`.
  let g' : (Fin d → ZMod p) × (Fin d → ZMod p) → ℂ := fun z => g (eH z.1, eH z.2)
  have hcube_eq : cubeAvg g' = cubeAvg g := by
    unfold cubeAvg
    simp_rw [boxNorm4_eq_boxNorm4']
    rw [← ravg_equiv eH.toEquiv]
    refine ravg_congr fun h => ?_
    unfold boxNorm4'
    let e4 : ((Fin d → ZMod p) × (Fin d → ZMod p) × (Fin d → ZMod p) × (Fin d → ZMod p)) ≃
        (↥H × ↥H × ↥H × ↥H) :=
      Equiv.prodCongr eH.toEquiv (Equiv.prodCongr eH.toEquiv (Equiv.prodCongr eH.toEquiv eH.toEquiv))
    rw [← avg_equiv e4]
    congr 1; refine avg_congr fun ⟨x0, x1, y0, y1⟩ => ?_
    simp [e4, multiplicativeDerivative, g', map_add]
  obtain ⟨aH, bH, cH, BH, haH, hbH, hcH, hbound⟩ :=
    near_equality_stability hp2 g' (fun z => hg (eH z.1, eH z.2))
  -- Extend `BH` to a global bilinear form on `𝔽ₚⁿ` via a complement `Q` of `H`.
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl H
  let π : (Fin n → ZMod p) →ₗ[ZMod p] ↥H := H.projectionOnto Q hQ
  have hπ_mem : ∀ x : ↥H, π x.1 = x := H.projectionOnto_apply_left hQ
  let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x =>
        { toFun := fun y => BH (eH.symm (π x)) (eH.symm (π y))
          map_add' := fun y1 y2 => by simp [map_add]
          map_smul' := fun s y => by simp [map_smul] }
      map_add' := fun x1 x2 => by ext y; simp [map_add]
      map_smul' := fun s x => by ext y; simp [map_smul] }
  let u : (Fin n → ZMod p) → ℂ := fun x =>
    if hx : x - a0 ∈ H then
      aH (eH.symm ⟨x - a0, hx⟩) * ZMod.stdAddChar (-B x b0 + B a0 b0)
    else 1
  let v : (Fin n → ZMod p) → ℂ := fun y =>
    if hy : y - b0 ∈ H then
      bH (eH.symm ⟨y - b0, hy⟩) * ZMod.stdAddChar (-B a0 y)
    else 1
  let w : (Fin n → ZMod p) → ℂ := fun d_vec =>
    if hd : d_vec - (a0 - b0) ∈ H then
      cH (eH.symm ⟨d_vec - (a0 - b0), hd⟩)
    else 1
  have hu_norm : ∀ x, ‖u x‖ = 1 := fun x => by
    dsimp only [u]; split_ifs
    · simp [haH]
    · exact norm_one
  have hv_norm : ∀ y, ‖v y‖ = 1 := fun y => by
    dsimp only [v]; split_ifs
    · simp [hbH]
    · exact norm_one
  have hw_norm : ∀ d_vec, ‖w d_vec‖ = 1 := fun d_vec => by
    dsimp only [w]; split_ifs
    · exact hcH _
    · exact norm_one
  refine ⟨u, v, w, B, hu_norm, hv_norm, hw_norm, ?_⟩
  let e2 : ((Fin d → ZMod p) × (Fin d → ZMod p)) ≃ (↥H × ↥H) :=
    Equiv.prodCongr eH.toEquiv eH.toEquiv
  rw [← hcube_eq, ← ravg_equiv e2]
  refine (le_of_eq ?_).trans hbound
  refine ravg_congr fun ⟨x, y⟩ => ?_
  have hxH : (a0 + (eH x).1) - a0 = (eH x).1 := by abel
  have hyH : (b0 + (eH y).1) - b0 = (eH y).1 := by abel
  have hdH : ((a0 + (eH x).1) - (b0 + (eH y).1)) - (a0 - b0) = (eH (x - y)).1 := by
    rw [map_sub]; simp only [Submodule.coe_sub]; abel
  have hu_val : u (a0 + (eH x).1) = aH x * ZMod.stdAddChar (-B (a0 + (eH x).1) b0 + B a0 b0) := by
    have hmem : (a0 + (eH x).1) - a0 ∈ H := by rw [hxH]; exact (eH x).2
    simp only [u, dif_pos hmem]
    congr 2; apply eH.injective; rw [eH.apply_symm_apply]; exact Subtype.ext hxH
  have hv_val : v (b0 + (eH y).1) = bH y * ZMod.stdAddChar (-B a0 (b0 + (eH y).1)) := by
    have hmem : (b0 + (eH y).1) - b0 ∈ H := by rw [hyH]; exact (eH y).2
    simp only [v, dif_pos hmem]
    congr 2; apply eH.injective; rw [eH.apply_symm_apply]; exact Subtype.ext hyH
  have hw_val : w ((a0 + (eH x).1) - (b0 + (eH y).1)) = cH (x - y) := by
    have hmem : ((a0 + (eH x).1) - (b0 + (eH y).1)) - (a0 - b0) ∈ H := by
      rw [hdH]; exact (eH (x - y)).2
    simp only [w, dif_pos hmem]
    congr 1; apply eH.injective; rw [eH.apply_symm_apply]; exact Subtype.ext hdH
  have hB_val : (-B (a0 + (eH x).1) b0 + B a0 b0) + (-B a0 (b0 + (eH y).1)) +
      B (a0 + (eH x).1) (b0 + (eH y).1) = BH x y := by
    have hBxy : B (eH x).1 (eH y).1 = BH x y := by
      simp [B, hπ_mem]
    rw [← hBxy]
    simp only [map_add, LinearMap.add_apply]; ring
  have hchi : ZMod.stdAddChar (-B (a0 + (eH x).1) b0 + B a0 b0) *
      ZMod.stdAddChar (-B a0 (b0 + (eH y).1)) *
      ZMod.stdAddChar (B (a0 + (eH x).1) (b0 + (eH y).1)) = ZMod.stdAddChar (BH x y) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hB_val]
  simp only [e2, Equiv.prodCongr_apply, Prod.map_apply, LinearEquiv.coe_toEquiv, g']
  rw [hu_val, hv_val, hw_val]
  have hprod : aH x * ZMod.stdAddChar (-B (a0 + (eH x).1) b0 + B a0 b0) *
      (bH y * ZMod.stdAddChar (-B a0 (b0 + (eH y).1))) * cH (x - y) *
      ZMod.stdAddChar (B (a0 + (eH x).1) (b0 + (eH y).1)) =
      aH x * bH y * cH (x - y) * ZMod.stdAddChar (BH x y) := by
    rw [← hchi]; ring
  rw [hprod]

end NearEqualityStability

/-! ### Section 4: Spectral Spaces & Pivoted Gram-Schmidt Coordinates

We construct the diagonal Hermitian positive-semidefinite operator `A_mat f z`, select a
spectral cutoff `λ ∈ [δ/8, δ/4]` avoiding `spec(A_mat f z)` via finite pigeonhole, approximate
the kernel entries `N * P_mat f λ z i j` by a finite `M × M` matrix formula `(108)–(110)`,
and construct exact orthonormal bases with rectangular step approximants via deterministic
`r`-step Pivoted Gram-Schmidt (replacing Gaussian combinations and polar decomposition).
-/

section SpectralSpaces

open scoped Matrix ComplexOrder

/-! #### 4.1 General Helpers: Step Tuples, Matrix Sampling, CFC Identities, Projections -/

@[category API, AMS 5 11]
private lemma isStep_pi {G ι α : Type*} [Fintype ι] [Nonempty G] {L : ℕ}
    {F : ι → G × G → α} (hF : ∀ i, IsStep L (F i)) :
    IsStep (L ^ Fintype.card ι) (fun z i => F i z) := by
  classical
  choose P Q T hT using hF
  let e : (ι → Fin L) ≃ Fin (L ^ Fintype.card ι) :=
    (Fintype.equivFin (ι → Fin L)).trans
      (finCongr (by simp [Fintype.card_fin]))
  refine ⟨fun a => e (fun i => P i a), fun b => e (fun i => Q i b),
    fun u v i => T i (e.symm u i) (e.symm v i), fun a b => ?_⟩
  ext i
  simp only [Equiv.symm_apply_apply]
  exact hT i a b

/-- Sampling a Hilbert-space average of matrix-valued functions (`Lemma 2.2` for matrices). -/
@[category API, AMS 5 11]
private lemma hilbert_sample_matrix {Ω α m n : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype α] [Nonempty α]
    [Fintype m] [Nonempty m] [Fintype n] [Nonempty n]
    (M : Ω → α → Matrix m n ℂ) {B : ℝ} (hB : 0 < B)
    (hM : ravg (fun ω => ravg (fun a => frobSq (M ω a))) ≤ B ^ 2)
    {q : ℕ} (hq : 0 < q) :
    ∃ s : Fin q → Ω,
      ravg (fun a : α =>
        frobSq ((q : ℂ)⁻¹ • (∑ j : Fin q, M (s j) a) -
          Matrix.of (fun i k => avg (fun ω => M ω a i k)))) ≤ B ^ 2 / (q : ℝ) := by
  have hc_pos : (0 : ℝ) < (Fintype.card m : ℝ) * (Fintype.card n : ℝ) := by
    positivity
  let cR : ℝ := Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) / B
  have hcR_pos : 0 < cR := div_pos (Real.sqrt_pos.mpr hc_pos) hB
  have hcR_sq : cR ^ 2 = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) / B ^ 2 := by
    dsimp only [cR]
    rw [div_pow, Real.sq_sqrt hc_pos.le]
  let X : Ω → (α × m × n) → ℂ := fun ω p => (cR : ℂ) * M ω p.1 p.2.1 p.2.2
  have hX_norm : ∀ ω : Ω, ravg (fun p : α × m × n => ‖X ω p‖ ^ 2) =
      (B ^ 2)⁻¹ * ravg (fun a => frobSq (M ω a)) := by
    intro ω
    rw [ravg_prod]
    have hinner : ∀ a : α, ravg (fun p : m × n => ‖X ω (a, p)‖ ^ 2) =
        (B ^ 2)⁻¹ * frobSq (M ω a) := by
      intro a
      rw [ravg_prod]
      unfold ravg frobSq
      simp only [X, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcR_pos.le, mul_pow,
        ← Finset.mul_sum]
      rw [hcR_sq]
      field_simp [hc_pos.ne', hB.ne']
    simp_rw [hinner, ravg_const_mul]
  have hX : ravg (fun ω => ravg (fun p : α × m × n => ‖X ω p‖ ^ 2)) ≤ 1 := by
    have h1 : ∀ ω, ravg (fun p : α × m × n => ‖X ω p‖ ^ 2) =
        (B ^ 2)⁻¹ * ravg (fun a => frobSq (M ω a)) := by
      intro ω
      have := hX_norm ω
      simpa using this
    simp_rw [h1, ravg_const_mul]
    calc (B ^ 2)⁻¹ * ravg (fun ω => ravg (fun a => frobSq (M ω a)))
        ≤ (B ^ 2)⁻¹ * B ^ 2 := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hB.ne')
  obtain ⟨s, hs⟩ := hilbert_sample X hX hq
  refine ⟨s, ?_⟩
  have heq : ravg (fun p : α × m × n =>
      ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) p) - avg (fun ω => X ω p)‖ ^ 2) =
      (B ^ 2)⁻¹ * ravg (fun a : α =>
        frobSq ((q : ℂ)⁻¹ • (∑ j : Fin q, M (s j) a) -
          Matrix.of (fun i k => avg (fun ω => M ω a i k)))) := by
    rw [ravg_prod]
    have hinner : ∀ a : α, ravg (fun p : m × n =>
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) (a, p)) - avg (fun ω => X ω (a, p))‖ ^ 2) =
        (B ^ 2)⁻¹ * frobSq ((q : ℂ)⁻¹ • (∑ j : Fin q, M (s j) a) -
          Matrix.of (fun i k => avg (fun ω => M ω a i k))) := by
      intro a
      rw [ravg_prod]
      unfold ravg frobSq
      have hentry : ∀ i k,
          ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) (a, i, k)) - avg (fun ω => X ω (a, i, k))‖ ^ 2 =
          cR ^ 2 * ‖((q : ℂ)⁻¹ • (∑ j : Fin q, M (s j) a) -
            Matrix.of (fun i' k' => avg (fun ω => M ω a i' k'))) i k‖ ^ 2 := by
        intro i k
        have hfac : (q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) (a, i, k)) - avg (fun ω => X ω (a, i, k)) =
            (cR : ℂ) * (((q : ℂ)⁻¹ • (∑ j : Fin q, M (s j) a) -
              Matrix.of (fun i' k' => avg (fun ω => M ω a i' k'))) i k) := by
          simp only [X, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
            smul_eq_mul, avg_const_mul, ← Finset.mul_sum]
          ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcR_pos.le, mul_pow]
      simp_rw [hentry, ← Finset.mul_sum]
      rw [hcR_sq]
      field_simp [hc_pos.ne', hB.ne']
    simp_rw [hinner, ravg_const_mul]
  rw [heq] at hs
  have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg B)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hB.ne'), one_mul, ← div_eq_mul_inv] at hmul
  exact hmul

/-- Finite-pigeonhole grid threshold avoiding a finite list of real values per point. -/
@[category API, AMS 5 11]
private lemma exists_grid_avoiding {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {a b : ℝ} (hab : a < b) (Q : ℕ) (hQ : 0 < Q)
    (m : ℕ) (Y : Ω → Fin m → ℝ) :
    let v := (b - a) / (2 * (Q : ℝ))
    ∃ k : Fin Q,
      let t := a + (2 * (k.val : ℝ) + 1) * v
      a ≤ t ∧ t ≤ b ∧
      ravg (fun ω => if ∃ j : Fin m, |Y ω j - t| ≤ v / 2 then (1 : ℝ) else 0) ≤
        (m : ℝ) / (Q : ℝ) := by
  classical
  intro v
  have hv_pos : 0 < v := by
    dsimp only [v]; positivity
  let grid : Fin Q → ℝ := fun k => a + (2 * (k.val : ℝ) + 1) * v
  have hgrid_mem : ∀ k : Fin Q, a ≤ grid k ∧ grid k ≤ b := by
    intro k
    have hk_lt : (k.val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast k.isLt
    constructor
    · dsimp only [grid]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
    · dsimp only [grid, v]
      have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
      have : (2 * (k.val : ℝ) + 1) * ((b - a) / (2 * (Q : ℝ))) ≤
          (2 * (Q : ℝ)) * ((b - a) / (2 * (Q : ℝ))) := by
        apply mul_le_mul_of_nonneg_right (by linarith) hv_pos.le
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
  -- Each real number `y` falls in at most one interval `[grid k - v/2, grid k + v/2]`.
  have hdisj : ∀ y : ℝ, ∑ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0) ≤ 1 := by
    intro y
    by_cases hex : ∃ k : Fin Q, |y - grid k| ≤ v / 2
    · obtain ⟨k0, hk0⟩ := hex
      calc ∑ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0)
          = if |y - grid k0| ≤ v / 2 then 1 else 0 := by
            refine Finset.sum_eq_single k0 (fun k _ hne => ?_) (fun h => absurd (Finset.mem_univ k0) h)
            rw [if_neg]
            intro hk
            have hdiff : 2 * v ≤ |grid k - grid k0| := by
              have hne_val : k.val ≠ k0.val := fun h => hne (Fin.ext h)
              have h1 : (1 : ℝ) ≤ |(k.val : ℝ) - (k0.val : ℝ)| := by
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have : (k.val : ℝ) + 1 ≤ (k0.val : ℝ) := by exact_mod_cast hlt
                  rw [abs_of_neg (by linarith)]; linarith
                · have : (k0.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hgt
                  rw [abs_of_pos (by linarith)]; linarith
              have hgd : grid k - grid k0 = (2 * v) * ((k.val : ℝ) - (k0.val : ℝ)) := by
                dsimp only [grid]; ring
              rw [hgd, abs_mul, abs_of_pos (by linarith)]
              nlinarith
            have htri : |grid k - grid k0| ≤ |y - grid k| + |y - grid k0| := by
              have : grid k - grid k0 = (y - grid k0) - (y - grid k) := by ring
              rw [this]
              linarith [abs_sub (y - grid k0) (y - grid k)]
            linarith
        _ = 1 := if_pos hk0
        _ ≤ 1 := le_rfl
    · push Not at hex
      have : ∀ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0) = 0 :=
        fun k => if_neg (not_le.mpr (hex k))
      simp [this]
  have havg_le : ravg (fun k : Fin Q =>
      ravg (fun ω => if ∃ j : Fin m, |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0)) ≤
      (m : ℝ) / (Q : ℝ) := by
    rw [ravg_comm]
    calc ravg (fun ω => ravg (fun k : Fin Q =>
            if ∃ j : Fin m, |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0))
        ≤ ravg (fun _ : Ω => (m : ℝ) / (Q : ℝ)) := by
          refine ravg_mono fun ω => ?_
          unfold ravg
          rw [Fintype.card_fin, show (m : ℝ) / (Q : ℝ) = (Q : ℝ)⁻¹ * (m : ℝ) by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ k : Fin Q, (if ∃ j : Fin m, |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0)
              ≤ ∑ k : Fin Q, ∑ j : Fin m, (if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun k _ => ?_
                split_ifs with h
                · obtain ⟨j0, hj0⟩ := h
                  calc (1 : ℝ) = if |Y ω j0 - grid k| ≤ v / 2 then 1 else 0 := (if_pos hj0).symm
                    _ ≤ ∑ j : Fin m, (if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0) :=
                        Finset.single_le_sum
                          (f := fun j : Fin m => if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0)
                          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
                · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
            _ = ∑ j : Fin m, ∑ k : Fin Q, (if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0) :=
                Finset.sum_comm
            _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => hdisj (Y ω j)
            _ = (m : ℝ) := by simp
      _ = (m : ℝ) / (Q : ℝ) := ravg_const _
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  obtain ⟨k, hk⟩ := exists_of_ravg_le havg_le
  exact ⟨k, (hgrid_mem k).1, (hgrid_mem k).2, hk⟩

/-- Action of `hA.cfc q` on any eigenvector of `A` with real eigenvalue `μ`. -/
@[category API, AMS 5 11]
private lemma cfc_mulVec_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (q : ℝ → ℝ) {μ : ℝ} {v : n → ℂ}
    (hv : A *ᵥ v = (μ : ℂ) • v) :
    hA.cfc q *ᵥ v = (q μ : ℂ) • v := by
  let b := hA.eigenvectorBasis
  let vE : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hv_sum : v = ∑ i : n, b.repr vE i • (b i).ofLp := by
    have h1 := (b.sum_repr vE).symm
    ext k
    have hk := congr_arg (fun x : EuclideanSpace ℂ n => x.ofLp k) h1
    simpa [vE] using hk
  have hcomp_zero : ∀ i : n, hA.eigenvalues i ≠ μ → b.repr vE i = 0 := by
    intro i hne
    have h1 : b.repr vE i = inner ℂ (b i) vE := b.repr_apply_apply vE i
    have h2 : inner ℂ (b i) vE = star (b i).ofLp ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h3 : ((hA.eigenvalues i : ℂ) - (μ : ℂ)) * (star (b i).ofLp ⬝ᵥ v) = 0 := by
      have hAi : A *ᵥ (b i).ofLp = (hA.eigenvalues i : ℂ) • (b i).ofLp := by
        have := hA.mulVec_eigenvectorBasis i
        ext k; simpa [b, Complex.real_smul] using congr_fun this k
      have hstar : star (A *ᵥ (b i).ofLp) ⬝ᵥ v = star (b i).ofLp ⬝ᵥ (A *ᵥ v) := by
        rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
      have hl : star (A *ᵥ (b i).ofLp) ⬝ᵥ v = (hA.eigenvalues i : ℂ) * (star (b i).ofLp ⬝ᵥ v) := by
        rw [hAi, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
      have hr : star (b i).ofLp ⬝ᵥ (A *ᵥ v) = (μ : ℂ) * (star (b i).ofLp ⬝ᵥ v) := by
        rw [hv, dotProduct_smul, smul_eq_mul]
      rw [hl, hr] at hstar
      linear_combination hstar
    rw [h1, h2]
    rcases mul_eq_zero.mp h3 with hsub | hdot
    · exfalso; apply hne
      have : (hA.eigenvalues i : ℂ) = (μ : ℂ) := sub_eq_zero.mp hsub
      exact Complex.ofReal_injective this
    · exact hdot
  have hcfc_basis : ∀ i : n, hA.cfc q *ᵥ (b i).ofLp = (q (hA.eigenvalues i) : ℂ) • (b i).ofLp := by
    intro i
    have hU_col : ∀ k, (hA.eigenvectorUnitary : Matrix n n ℂ) k i = (b i).ofLp k := by
      intro k; rfl
    have hU_mul : ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *ᵥ
        (b i).ofLp = Pi.single (M := fun _ => ℂ) i (1 : ℂ) := by
      ext j
      rw [Matrix.mulVec, dotProduct]
      have hstar : ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) j =
          fun k => star ((b j).ofLp k) := by
        ext k; rfl
      have hsum : ∑ k : n, ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) j k *
          (b i).ofLp k = inner ℂ (b j) (b i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm]; rfl
      rw [hsum, orthonormal_iff_ite.mp b.orthonormal j i, Pi.single_apply]
    have hcfc_eq : hA.cfc q = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun j => (q (hA.eigenvalues j) : ℂ)) *
        ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := rfl
    rw [hcfc_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_mul]
    have hdiag : Matrix.diagonal (fun j => (q (hA.eigenvalues j) : ℂ)) *ᵥ Pi.single (M := fun _ => ℂ) i (1 : ℂ) =
        (q (hA.eigenvalues i) : ℂ) • Pi.single (M := fun _ => ℂ) i (1 : ℂ) := by
      ext j; rw [Matrix.mulVec_diagonal]; simp [Pi.single_apply]; split_ifs with h <;> simp [h]
    rw [hdiag, Matrix.mulVec_smul]
    congr 1; ext k; simp [Matrix.mulVec_single]; exact hU_col k
  conv_lhs => rw [hv_sum]
  rw [Matrix.mulVec_sum]
  conv_rhs => rw [hv_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, hcfc_basis i, smul_smul, smul_smul]
  by_cases hμ : hA.eigenvalues i = μ
  · rw [hμ, mul_comm]
  · rw [hcomp_zero i hμ, mul_zero, zero_mul]

/-- Two matrices agreeing on an orthonormal basis of `A` are equal. -/
@[category API, AMS 5 11]
private lemma matrix_eq_of_mulVec_eigenvectorBasis {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {M N : Matrix m n ℂ}
    (h : ∀ i : n, M *ᵥ (hA.eigenvectorBasis i).ofLp = N *ᵥ (hA.eigenvectorBasis i).ofLp) :
    M = N := by
  have hvec : ∀ v : n → ℂ, M *ᵥ v = N *ᵥ v := by
    intro v
    let b := hA.eigenvectorBasis
    let vE : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hv_sum : v = ∑ i : n, b.repr vE i • (b i).ofLp := by
      have h1 := (b.sum_repr vE).symm
      ext k
      have hk := congr_arg (fun x : EuclideanSpace ℂ n => x.ofLp k) h1
      simpa [vE] using hk
    rw [hv_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h i]
  ext i j
  have := congr_fun (hvec (Pi.single (M := fun _ => ℂ) j (1 : ℂ))) i
  simpa using this

/-- Unitary conjugation commutes with Hermitian functional calculus. -/
@[category API, AMS 5 11]
private lemma cfc_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (U : Matrix.unitaryGroup n ℂ)
    (hUAU : ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).IsHermitian) (q : ℝ → ℝ) :
    hUAU.cfc q = (U : Matrix n n ℂ) * hA.cfc q * (U : Matrix n n ℂ)ᴴ := by
  apply matrix_eq_of_mulVec_eigenvectorBasis hUAU
  intro i
  set v := (hUAU.eigenvectorBasis i).ofLp
  set μ := hUAU.eigenvalues i
  have hv : ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) *ᵥ v = (μ : ℂ) • v := by
    have := hUAU.mulVec_eigenvectorBasis i
    ext k; simpa [v, μ, Complex.real_smul] using congr_fun this k
  have hUU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hUU' : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hw : A *ᵥ ((U : Matrix n n ℂ)ᴴ *ᵥ v) = (μ : ℂ) • ((U : Matrix n n ℂ)ᴴ *ᵥ v) := by
    have h1 := congr_arg ((U : Matrix n n ℂ)ᴴ *ᵥ ·) hv
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hUU, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
    exact h1
  rw [cfc_mulVec_of_mulVec_eq hUAU q hv]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cfc_mulVec_of_mulVec_eq hA q hw,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]

/-- Singular-value functional calculus identity (Equation (108)):
`χ(Bᴴ B) = Bᴴ ψ(B Bᴴ) B` when `χ(s) = s * ψ(s)`. -/
@[category API, AMS 5 11]
private lemma cfc_conjTranspose_mul_self {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α β ℂ) (ψ : ℝ → ℝ)
    (hA : (Bᴴ * B).IsHermitian) (hK : (B * Bᴴ).IsHermitian) :
    hA.cfc (fun s => s * ψ s) = Bᴴ * hK.cfc ψ * B := by
  apply matrix_eq_of_mulVec_eigenvectorBasis hA
  intro i
  set v := (hA.eigenvectorBasis i).ofLp
  set μ := hA.eigenvalues i
  have hv : (Bᴴ * B) *ᵥ v = (μ : ℂ) • v := by
    have := hA.mulVec_eigenvectorBasis i
    ext k; simpa [v, μ, Complex.real_smul] using congr_fun this k
  have hBv : (B * Bᴴ) *ᵥ (B *ᵥ v) = (μ : ℂ) • (B *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rw [cfc_mulVec_of_mulVec_eq hA _ hv]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cfc_mulVec_of_mulVec_eq hK ψ hBv,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv, smul_smul]
  push_cast; rw [mul_comm]

/-- Dual singular-value functional calculus identity (Equation (110)):
`ψ(T Tᴴ) = T ϕ(Tᴴ T) Tᴴ` when `ψ(s) = s * ϕ(s)`. -/
@[category API, AMS 5 11]
private lemma cfc_mul_conjTranspose_self {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : Matrix α β ℂ) (ϕ : ℝ → ℝ)
    (hK : (T * Tᴴ).IsHermitian) (hD : (Tᴴ * T).IsHermitian) :
    hK.cfc (fun s => s * ϕ s) = T * hD.cfc ϕ * Tᴴ := by
  apply matrix_eq_of_mulVec_eigenvectorBasis hK
  intro i
  set v := (hK.eigenvectorBasis i).ofLp
  set μ := hK.eigenvalues i
  have hv : (T * Tᴴ) *ᵥ v = (μ : ℂ) • v := by
    have := hK.mulVec_eigenvectorBasis i
    ext k; simpa [v, μ, Complex.real_smul] using congr_fun this k
  have hTv : (Tᴴ * T) *ᵥ (Tᴴ *ᵥ v) = (μ : ℂ) • (Tᴴ *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rw [cfc_mulVec_of_mulVec_eq hK _ hv]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cfc_mulVec_of_mulVec_eq hD ϕ hTv,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv, smul_smul]
  push_cast; rw [mul_comm]

/-- Congruence of `hA.cfc` on the spectrum of `A`. -/
@[category API, AMS 5 11]
private lemma cfc_congr_on_spec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {q₁ q₂ : ℝ → ℝ}
    (h : ∀ i : n, q₁ (hA.eigenvalues i) = q₂ (hA.eigenvalues i)) :
    hA.cfc q₁ = hA.cfc q₂ := by
  unfold Matrix.IsHermitian.cfc
  congr 2; ext i; simp [h i]

/-- Nearest unitary matrix to `M` via `exists_unitary_max_re_trace`. -/
private noncomputable def nearestUnitary {r : Type*} [Fintype r] [DecidableEq r]
    (M : Matrix r r ℂ) : Matrix.unitaryGroup r ℂ :=
  star (Classical.choose (exists_unitary_max_re_trace M))

@[category API, AMS 5 11]
private lemma frobNorm_nearestUnitary_sub_le {r : Type*} [Fintype r] [DecidableEq r]
    (M : Matrix r r ℂ) (W : Matrix.unitaryGroup r ℂ) :
    frobNorm ((nearestUnitary M : Matrix r r ℂ) - (W : Matrix r r ℂ)) ≤
      2 * frobNorm (M - (W : Matrix r r ℂ)) := by
  let U0 := nearestUnitary M
  have hmax : ∀ U : Matrix.unitaryGroup r ℂ,
      ((U : Matrix r r ℂ)ᴴ * M).trace.re ≤ ((U0 : Matrix r r ℂ)ᴴ * M).trace.re := by
    intro U
    have hspec := Classical.choose_spec (exists_unitary_max_re_trace M)
    have hop : opNormM ((star U : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) ≤ 1 :=
      opNormM_unitary_le_one (star U)
    have h1 := hspec ((star U : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) hop
    have hU0_star : (U0 : Matrix r r ℂ)ᴴ =
        ((Classical.choose (exists_unitary_max_re_trace M) : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) := by
      have hss : star U0 = Classical.choose (exists_unitary_max_re_trace M) := star_star _
      exact congr_arg (fun V : Matrix.unitaryGroup r ℂ => (V : Matrix r r ℂ)) hss
    rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm ((U0 : Matrix r r ℂ)ᴴ) M, hU0_star]
    exact h1
  have hexp : ∀ U : Matrix.unitaryGroup r ℂ,
      frobSq ((U : Matrix r r ℂ) - M) =
      frobSq (U : Matrix r r ℂ) + frobSq M - 2 * ((U : Matrix r r ℂ)ᴴ * M).trace.re := by
    intro U
    rw [frobSq_eq_trace_re, Matrix.conjTranspose_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re,
      ← frobSq_eq_trace_re, ← frobSq_eq_trace_re]
    have htr_symm : (Mᴴ * (U : Matrix r r ℂ)).trace.re = ((U : Matrix r r ℂ)ᴴ * M).trace.re := by
      have hc : (Mᴴ * (U : Matrix r r ℂ))ᴴ = (U : Matrix r r ℂ)ᴴ * M := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [← hc, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    linarith
  have hU0_sq : frobSq (U0 : Matrix r r ℂ) = frobSq (W : Matrix r r ℂ) := by
    rw [frobSq_eq_trace_re, frobSq_eq_trace_re]
    have h1 : (U0 : Matrix r r ℂ)ᴴ * (U0 : Matrix r r ℂ) = 1 := Unitary.coe_star_mul_self U0
    have h2 : (W : Matrix r r ℂ)ᴴ * (W : Matrix r r ℂ) = 1 := Unitary.coe_star_mul_self W
    rw [h1, h2]
  have hle_sq : frobSq ((U0 : Matrix r r ℂ) - M) ≤ frobSq ((W : Matrix r r ℂ) - M) := by
    rw [hexp U0, hexp W, hU0_sq]
    linarith [hmax W]
  have hle_norm : frobNorm ((U0 : Matrix r r ℂ) - M) ≤ frobNorm (M - (W : Matrix r r ℂ)) := by
    have hrev : frobSq ((W : Matrix r r ℂ) - M) = frobSq (M - (W : Matrix r r ℂ)) := by
      have : (W : Matrix r r ℂ) - M = -(M - (W : Matrix r r ℂ)) := by abel
      rw [this]; unfold frobSq; simp only [Matrix.neg_apply, norm_neg]
    rw [hrev] at hle_sq
    exact Real.sqrt_le_sqrt hle_sq
  have htri : frobNorm ((U0 : Matrix r r ℂ) - (W : Matrix r r ℂ)) ≤
      frobNorm ((U0 : Matrix r r ℂ) - M) + frobNorm (M - (W : Matrix r r ℂ)) := by
    have hsplit : (U0 : Matrix r r ℂ) - (W : Matrix r r ℂ) =
        ((U0 : Matrix r r ℂ) - M) + (M - (W : Matrix r r ℂ)) := by abel
    rw [hsplit]
    exact frobNorm_add_le _ _
  linarith

/-- Radial projection of a complex vector onto the closed Euclidean ball of radius `R ≥ 0`. -/
private noncomputable def projBall {r : Type*} [Fintype r] (R : ℝ) (v : r → ℂ) : r → ℂ :=
  let nv := Real.sqrt (∑ k : r, ‖v k‖ ^ 2)
  if nv ≤ R then v else ((R / nv : ℝ) : ℂ) • v

@[category API, AMS 5 11]
private lemma projBall_norm_sq_le {r : Type*} [Fintype r] {R : ℝ} (hR : 0 ≤ R) (v : r → ℂ) :
    ∑ k : r, ‖projBall R v k‖ ^ 2 ≤ R ^ 2 := by
  dsimp only [projBall]
  set nv := Real.sqrt (∑ k : r, ‖v k‖ ^ 2)
  have hnv0 : 0 ≤ nv := Real.sqrt_nonneg _
  have hnv_sq : nv ^ 2 = ∑ k : r, ‖v k‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  split_ifs with hle
  · rw [← hnv_sq]; nlinarith
  · push Not at hle
    have hnv_pos : 0 < nv := lt_of_le_of_lt hR hle
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hR hnv_pos.le), mul_pow, ← Finset.mul_sum, ← hnv_sq]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hnv_pos.ne')]

@[category API, AMS 5 11]
private lemma projBall_sub_sq_le {r : Type*} [Fintype r] {R : ℝ} (hR : 0 ≤ R)
    (v w : r → ℂ) (hw : ∑ k : r, ‖w k‖ ^ 2 ≤ R ^ 2) :
    ∑ k : r, ‖projBall R v k - w k‖ ^ 2 ≤ ∑ k : r, ‖v k - w k‖ ^ 2 := by
  dsimp only [projBall]
  set nv := Real.sqrt (∑ k : r, ‖v k‖ ^ 2)
  have hnv_sq : nv ^ 2 = ∑ k : r, ‖v k‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  split_ifs with hle
  · exact le_rfl
  · push Not at hle
    have hnv_pos : 0 < nv := lt_of_le_of_lt hR hle
    set c : ℝ := R / nv
    have hc0 : 0 ≤ c := div_nonneg hR hnv_pos.le
    have hc1 : c < 1 := (div_lt_one hnv_pos).mpr hle
    have hexp : ∀ t : ℝ, ∑ k : r, ‖(t : ℂ) * v k - w k‖ ^ 2 =
        t ^ 2 * nv ^ 2 - 2 * t * (∑ k : r, (v k * star (w k)).re) + ∑ k : r, ‖w k‖ ^ 2 := by
      intro t
      have hpt : ∀ k : r, ‖(t : ℂ) * v k - w k‖ ^ 2 =
          t ^ 2 * ‖v k‖ ^ 2 - 2 * t * (v k * star (w k)).re + ‖w k‖ ^ 2 := by
        intro k
        rw [norm_sub_sq (𝕜 := ℂ), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hin : RCLike.re (inner ℂ ((t : ℂ) * v k) (w k)) = t * (v k * star (w k)).re := by
          change (w k * star ((t : ℂ) * v k)).re = t * (v k * star (w k)).re
          have hc' : star ((t : ℂ) * v k * star (w k)) = w k * star ((t : ℂ) * v k) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hc', Complex.star_def, Complex.conj_re, mul_assoc, Complex.re_ofReal_mul]
        rw [hin]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hnv_sq]
    have hcs : ∑ k : r, (v k * star (w k)).re ≤ nv * R := by
      have h1 : ∑ k : r, (v k * star (w k)).re ≤ ∑ k : r, ‖v k‖ * ‖w k‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc (v k * star (w k)).re ≤ ‖v k * star (w k)‖ := Complex.re_le_norm _
          _ = ‖v k‖ * ‖w k‖ := by rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset r) (fun k => ‖v k‖) (fun k => ‖w k‖)
      rw [← hnv_sq] at h2
      have h3 : (∑ k : r, ‖v k‖ * ‖w k‖) ^ 2 ≤ (nv * R) ^ 2 := by
        calc (∑ k : r, ‖v k‖ * ‖w k‖) ^ 2 ≤ nv ^ 2 * ∑ k : r, ‖w k‖ ^ 2 := h2
          _ ≤ nv ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
          _ = (nv * R) ^ 2 := by ring
      have hsum_nn : 0 ≤ ∑ k : r, ‖v k‖ * ‖w k‖ := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [mul_nonneg hnv_pos.le hR]
    have hL := hexp c
    have hR' := hexp 1
    simp only [Complex.ofReal_one, one_mul, one_pow] at hR'
    change ∑ k : r, ‖(c : ℂ) * v k - w k‖ ^ 2 ≤ ∑ k : r, ‖v k - w k‖ ^ 2
    rw [hL, hR']
    have hcnv : c * nv = R := div_mul_cancel₀ R hnv_pos.ne'
    have hdiff : (1 - c) * ((1 + c) * nv ^ 2 - 2 * ∑ k : r, (v k * star (w k)).re) ≥ 0 := by
      apply mul_nonneg (by linarith)
      have : (1 + c) * nv ^ 2 = nv ^ 2 + nv * R := by nlinarith [hcnv]
      nlinarith [hcs, hle, hnv_pos]
    nlinarith

/-! #### 4.2 The Diagonal Positive-Semidefinite Operator `A_mat f z` -/

/-- The kernel `w_t(a, b) = E_{c, s} star(ρ_t(c, b)) * star(ρ_t(a, s)) * ρ_t(c, s)`. -/
private noncomputable def wKer {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (t : G) (z : G × G) : ℂ :=
  avg (fun p : G × G =>
    star (multiplicativeDerivative (t, t) f (p.1, z.2)) *
    star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
    multiplicativeDerivative (t, t) f (p.1, p.2))

/-- Feature vector `ξ_{z, i}(c, s)` whose Gram matrix is `A_mat f z`. -/
private noncomputable def xiVec {G : Type*} [AddCommGroup G]
    (f : G × G → ℂ) (z : G × G) (i : G) (p : G × G) : ℂ :=
  f (p.1 + i, z.2 + i) * f (z.1 + i, p.2 + i) * star (f (p.1 + i, p.2 + i))

/-- Rescaled matrix `B_mat f z : Matrix (G × G) G ℂ` satisfying `B_matᴴ * B_mat = A_mat`. -/
private noncomputable def B_mat {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) : Matrix (G × G) G ℂ :=
  fun p i =>
    ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) * xiVec f z i p

/-- Diagonal Hermitian PSD operator `A_mat f z (i, j) = |G|⁻¹ * w_{j - i}(z + (i, i))`. -/
private noncomputable def A_mat {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) : Matrix G G ℂ :=
  fun i j => ((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (j - i) (z + (i, i))

/-- Conjugate diagonal vector `v_z(i) = |G|^{-1/2} * star(f(z + (i, i)))`. -/
private noncomputable def vVec {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) : G → ℂ :=
  fun i => ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) * star (f (z + (i, i)))

/-- Unitary shift matrix `(shiftMat h *ᵥ v) i = v (i + h)`. -/
private def shiftMat {G : Type*} [AddCommGroup G] [DecidableEq G] (h : G) : Matrix G G ℂ :=
  fun i j => if j = i + h then 1 else 0

@[category API, AMS 5 11]
private lemma shiftMat_mem_unitary {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G) : shiftMat h ∈ Matrix.unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, shiftMat]
  rw [Finset.sum_eq_single (i + h)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : i + h ≠ j + h := fun heq => hij (add_right_cancel heq)
      simp [hij, hne]
  · intro k _ hk; simp [hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def shiftU {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (h : G) :
    Matrix.unitaryGroup G ℂ :=
  ⟨shiftMat h, shiftMat_mem_unitary h⟩

@[category API, AMS 5 11]
private lemma shiftMat_mulVec {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G) (v : G → ℂ) (i : G) : (shiftMat h *ᵥ v) i = v (i + h) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (i + h)]
  · simp [shiftMat]
  · intro k _ hk; simp [shiftMat, hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

@[category API, AMS 5 11]
private lemma shiftMat_add {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h k : G) : shiftMat (h + k) = shiftMat h * shiftMat k := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (i + h)]
  · simp [shiftMat, add_assoc]
  · intro t _ ht; simp [shiftMat, ht]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

@[category API, AMS 5 11]
private lemma wKer_eq_avg_xiVec {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) (i j : G) :
    wKer f (j - i) (z + (i, i)) = avg (fun p : G × G => star (xiVec f z i p) * xiVec f z j p) := by
  unfold wKer
  let e : (G × G) ≃ (G × G) :=
    { toFun := fun p => (p.1 + i, p.2 + i)
      invFun := fun p => (p.1 - i, p.2 - i)
      left_inv := fun ⟨a, b⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩
      right_inv := fun ⟨a, b⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩ }
  rw [← avg_equiv e]
  refine avg_congr fun ⟨c, s⟩ => ?_
  have hj1 : c + i + (j - i) = c + j := by abel
  have hj2 : s + i + (j - i) = s + j := by abel
  have hj3 : z.1 + i + (j - i) = z.1 + j := by abel
  have hj4 : z.2 + i + (j - i) = z.2 + j := by abel
  simp only [e, Equiv.coe_fn_mk, multiplicativeDerivative, xiVec, Prod.mk_add_mk,
    Prod.fst_add, Prod.snd_add, star_mul', star_star, hj1, hj2, hj3, hj4]
  ring

@[category API, AMS 5 11]
private lemma A_mat_eq_B_conjTranspose_mul_B {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) (z : G × G) :
    A_mat f z = (B_mat f z)ᴴ * B_mat f z := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext i j
  rw [A_mat, wKer_eq_avg_xiVec, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, B_mat, avg, star_mul', Complex.star_def,
    Complex.conj_ofReal, Fintype.card_prod, Nat.cast_mul]
  have hfac : ∀ p : G × G,
      (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        (starRingEnd ℂ) (xiVec f z i p) *
      ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        xiVec f z j p) =
      (((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        ((starRingEnd ℂ) (xiVec f z i p) * xiVec f z j p) := by
    intro p
    have hsq : ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹) *
        ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹) =
        (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt hNpos.le]
      field_simp [hNpos.ne']
    have hsqC : ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) =
        (((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hsq
    calc (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (starRingEnd ℂ) (xiVec f z i p) *
          ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            xiVec f z j p)
        = ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((starRingEnd ℂ) (xiVec f z i p) * xiVec f z j p) := by ring
      _ = _ := by rw [hsqC]
  simp_rw [hfac, ← Finset.mul_sum]
  push_cast; ring

@[category API, AMS 5 11]
private lemma A_mat_posSemidef {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) (z : G × G) : (A_mat f z).PosSemidef := by
  rw [A_mat_eq_B_conjTranspose_mul_B]
  exact Matrix.posSemidef_conjTranspose_mul_self (B_mat f z)

@[category API, AMS 5 11]
private lemma A_mat_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) (z : G × G) : (A_mat f z).IsHermitian :=
  (A_mat_posSemidef f z).isHermitian

@[category API, AMS 5 11]
private lemma norm_xiVec_le_one {G : Type*} [AddCommGroup G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) (i : G) (p : G × G) :
    ‖xiVec f z i p‖ ≤ 1 := by
  simp only [xiVec, norm_mul, norm_star]
  exact mul_le_one₀ (mul_le_one₀ (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)

@[category API, AMS 5 11]
private lemma norm_wKer_le_one {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (t : G) (z : G × G) :
    ‖wKer f t z‖ ≤ 1 := by
  unfold wKer
  calc ‖avg _‖ ≤ ravg (fun p : G × G =>
        ‖star (multiplicativeDerivative (t, t) f (p.1, z.2)) *
          star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
          multiplicativeDerivative (t, t) f (p.1, p.2)‖) := norm_avg_le _
    _ ≤ ravg (fun _ : G × G => (1 : ℝ)) := ravg_mono fun p => by
        have hmd : ∀ w, ‖multiplicativeDerivative (t, t) f w‖ ≤ 1 := fun w => by
          simp only [multiplicativeDerivative, norm_mul, norm_star]
          exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
        simp only [norm_mul, norm_star]
        exact mul_le_one₀ (mul_le_one₀ (hmd _) (norm_nonneg _) (hmd _)) (norm_nonneg _) (hmd _)
    _ = 1 := ravg_const _

@[category API, AMS 5 11]
private lemma A_mat_trace_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) :
    ∑ i : G, (A_mat_isHermitian f z).eigenvalues i ≤ 1 := by
  have htr : ∑ i : G, (A_mat_isHermitian f z).eigenvalues i = (A_mat f z).trace.re := by
    have h1 := (A_mat_isHermitian f z).trace_eq_sum_eigenvalues
    rw [h1, Complex.re_sum]
    simp
  rw [htr, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply]
  calc ∑ i : G, (A_mat f z i i).re
      ≤ ∑ _i : G, (Fintype.card G : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [A_mat]
        rw [show ((Fintype.card G : ℝ)⁻¹ : ℂ) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
        have hle : (wKer f (i - i) (z + (i, i))).re ≤ 1 :=
          (Complex.re_le_norm _).trans (norm_wKer_le_one hf _ _)
        nlinarith [show (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ by positivity]
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

@[category API, AMS 5 11]
private lemma A_mat_eigenvalues_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] (f : G × G → ℂ) (z : G × G) (i : G) :
    0 ≤ (A_mat_isHermitian f z).eigenvalues i :=
  (A_mat_posSemidef f z).eigenvalues_nonneg i

@[category API, AMS 5 11]
private lemma A_mat_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G × G → ℂ) (z : G × G) (h : G) :
    A_mat f (z + (h, h)) = shiftMat h * A_mat f z * (shiftMat h)ᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (j + h)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (i + h)]
    · simp only [shiftMat, Matrix.conjTranspose_apply, ↓reduceIte, one_mul, mul_one, star_one, A_mat]
      have h1 : (j + h) - (i + h) = j - i := by abel
      have h2 : z + (i + h, i + h) = z + (h, h) + (i, i) := by
        ext <;> simp <;> abel
      rw [h1, h2]
    · intro k _ hk; simp [shiftMat, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hk; simp [shiftMat, Matrix.conjTranspose_apply, hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm

@[category API, AMS 5 11]
private lemma vVec_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G × G → ℂ) (z : G × G) (h : G) :
    vVec f (z + (h, h)) = shiftMat h *ᵥ vVec f z := by
  ext i
  rw [shiftMat_mulVec]
  simp only [vVec]
  have h1 : z + (h, h) + (i, i) = z + (i + h, i + h) := by ext <;> simp <;> abel
  rw [h1]

@[category API, AMS 5 11]
private lemma vVec_norm_sq_le_one {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) :
    ∑ i : G, ‖vVec f z i‖ ^ 2 ≤ 1 := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : G, ‖vVec f z i‖ ^ 2 ≤ (Fintype.card G : ℝ)⁻¹ := by
    intro i
    simp only [vVec, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt (Fintype.card G : ℝ))⁻¹),
      norm_star, mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
    have : ‖f (z + (i, i))‖ ^ 2 ≤ 1 := by nlinarith [hf (z + (i, i)), norm_nonneg (f (z + (i, i)))]
    nlinarith [show (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ by positivity]
  calc ∑ i : G, ‖vVec f z i‖ ^ 2 ≤ ∑ _i : G, (Fintype.card G : ℝ)⁻¹ :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']

@[category API, AMS 5 11]
private lemma ravg_vVec_A_mat {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) :
    ravg (fun z : G × G => (star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z)).re) = cubeAvg f := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ z : G × G,
      star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z) =
      avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) f (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) := by
    intro z
    rw [dotProduct]
    unfold avg A_mat vVec Matrix.mulVec dotProduct
    simp only [Pi.star_apply, star_mul', Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) = ((Fintype.card G : ℝ)⁻¹ : ℂ) := by
      have : (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Real.sqrt (Fintype.card G : ℝ))⁻¹ =
          (Fintype.card G : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
      exact_mod_cast this
    have hj : z + (i, i) + (j - i, j - i) = z + (j, j) := by ext <;> simp
    simp only [multiplicativeDerivative, hj, Complex.star_def]
    calc (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * f (z + (i, i)) *
          (((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (j - i) (z + (i, i)) *
            ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (f (z + (j, j)))))
        = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((Fintype.card G : ℝ)⁻¹ : ℂ) *
          (f (z + (i, i)) * (starRingEnd ℂ) (f (z + (j, j))) * wKer f (j - i) (z + (i, i))) := by ring
      _ = _ := by rw [hsq]; push_cast; ring
  have h1 : ravg (fun z : G × G => (star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z)).re) =
      (avg (fun z : G × G => avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) f (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))))).re := by
    rw [← avg_re]; congr 1; exact avg_congr hpt
  rw [h1, avg_comm]
  have hshift : ∀ i : G,
      avg (fun z : G × G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) f (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) =
      avg (fun t : G => avg (fun z : G × G =>
        multiplicativeDerivative (t, t) f z * wKer f t z)) := by
    intro i
    rw [avg_add_right (i, i) (fun z : G × G => avg (fun j : G =>
      multiplicativeDerivative (j - i, j - i) f z * wKer f (j - i) z))]
    rw [avg_comm]
    let e : G ≃ G := Equiv.subRight i
    rw [← avg_equiv e.symm]
    refine avg_congr fun t => ?_
    simp [e]
  simp_rw [hshift, avg_const]
  rw [avg_re]
  unfold cubeAvg
  simp_rw [boxNorm4_eq_boxNorm4']
  refine ravg_congr fun t => ?_
  unfold boxNorm4' wKer
  congr 1
  rw [avg_prod, avg_prod]
  refine avg_congr fun a => ?_
  rw [avg_prod]
  conv_lhs =>
    arg 1; intro b; rw [avg_prod, ← avg_const_mul]
    arg 1; intro c; rw [← avg_const_mul]
  rw [avg_comm]
  refine avg_congr fun c => ?_
  rw [avg_prod]
  refine avg_congr fun b => ?_
  refine avg_congr fun s => ?_
  ring

/-! #### 4.3 Spectral Projection `P_mat` and Ramp Approximations -/

/-- Spectral projection of `A_mat f z` onto eigenvalues strictly greater than `lam`. -/
private noncomputable def P_mat {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) : Matrix G G ℂ :=
  (A_mat_isHermitian f z).cfc (fun s => if lam < s then (1 : ℝ) else 0)

@[category API, AMS 5 11]
private lemma P_mat_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) : (P_mat f lam z).IsHermitian :=
  isHermitian_cfc _ _

@[category API, AMS 5 11]
private lemma P_mat_mul_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) : P_mat f lam z * P_mat f lam z = P_mat f lam z := by
  unfold P_mat
  rw [cfc_mul_cfc]
  congr 1; ext s; split_ifs <;> simp

@[category API, AMS 5 11]
private lemma P_mat_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) (h : G) :
    P_mat f lam (z + (h, h)) = shiftMat h * P_mat f lam z * (shiftMat h)ᴴ := by
  unfold P_mat
  have htr := A_mat_translate f z h
  have h1 := cfc_conj_unitary (A_mat_isHermitian f z) (shiftU h)
    (by change (shiftMat h * A_mat f z * (shiftMat h)ᴴ).IsHermitian
        rw [← htr]; exact A_mat_isHermitian f (z + (h, h)))
    (fun s => if lam < s then (1 : ℝ) else 0)
  have heq : (A_mat_isHermitian f (z + (h, h))).cfc (fun s => if lam < s then (1 : ℝ) else 0) =
      (show (shiftMat h * A_mat f z * (shiftMat h)ᴴ).IsHermitian by
        rw [← htr]; exact A_mat_isHermitian f (z + (h, h))).cfc
        (fun s => if lam < s then (1 : ℝ) else 0) := by
    congr!
  rw [heq]; exact h1

@[category API, AMS 5 11]
private lemma P_mat_trace_eq_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] (f : G × G → ℂ) (lam : ℝ) (z : G × G) :
    (P_mat f lam z).trace =
      ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℂ) := by
  unfold P_mat Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  have hcyc : (((A_mat_isHermitian f z).eigenvectorUnitary : Matrix G G ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ (fun s => if lam < s then (1 : ℝ) else 0) ∘
        (A_mat_isHermitian f z).eigenvalues) *
      (star (A_mat_isHermitian f z).eigenvectorUnitary : Matrix G G ℂ)).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ (fun s => if lam < s then (1 : ℝ) else 0) ∘
        (A_mat_isHermitian f z).eigenvalues)).trace := by
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [hcyc, Matrix.trace_diagonal]
  simp only [Function.comp_apply]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

@[category API, AMS 5 11]
private lemma P_mat_rank_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (z : G × G) :
    ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ) ≤
      lam⁻¹ := by
  have hsum : lam * ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ) ≤
      ∑ i : G, (A_mat_isHermitian f z).eigenvalues i := by
    calc lam * ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i), lam := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i),
            (A_mat_isHermitian f z).eigenvalues i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i : G, (A_mat_isHermitian f z).eigenvalues i :=
          Finset.sum_le_univ_sum_of_nonneg (A_mat_eigenvalues_nonneg f z)
  have h1 := hsum.trans (A_mat_trace_le_one hf z)
  calc ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ)
      = lam⁻¹ * (lam * _) := by field_simp [hlam.ne']
    _ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
    _ = lam⁻¹ := mul_one _

@[category API, AMS 5 11]
private lemma P_mat_diag_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (z : G × G) (i : G) :
    (Fintype.card G : ℝ) * (P_mat f lam z i i).re ≤ lam⁻¹ := by
  have hpsd : ((A_mat_isHermitian f z).cfc
      (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0)).PosSemidef := by
    apply cfc_posSemidef
    intro k
    have hk := A_mat_eigenvalues_nonneg f z k
    split_ifs with hlt
    · have : 1 ≤ lam⁻¹ * (A_mat_isHermitian f z).eigenvalues k := by
        rw [← inv_mul_cancel₀ hlam.ne']
        exact mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hlam.le)
      linarith
    · nlinarith [inv_nonneg.mpr hlam.le]
  have hmat : (A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) =
      ((lam⁻¹ : ℝ) : ℂ) • A_mat f z - P_mat f lam z := by
    have hsub : (A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) +
        P_mat f lam z = ((lam⁻¹ : ℝ) : ℂ) • A_mat f z := by
      unfold P_mat
      rw [cfc_add_cfc]
      have hsimp : (fun s => (lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) +
          if lam < s then (1 : ℝ) else 0) = fun s => lam⁻¹ * s := by ext s; ring
      rw [hsimp]
      have hconst : (A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s) =
          (A_mat_isHermitian f z).cfc (fun _ => lam⁻¹) * (A_mat_isHermitian f z).cfc id := by
        rw [cfc_mul_cfc]; rfl
      rw [hconst, cfc_id]
      have hc : (A_mat_isHermitian f z).cfc (fun _ => lam⁻¹) = ((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix G G ℂ) := by
        unfold Matrix.IsHermitian.cfc
        have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => lam⁻¹) ∘ (A_mat_isHermitian f z).eigenvalues) =
            ((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix G G ℂ) := by
          ext a b; by_cases h : a = b <;> simp [h]
        rw [this, map_smul, map_one]
      rw [hc, Matrix.smul_mul, Matrix.one_mul]
    exact eq_sub_of_add_eq hsub
  have hdiag_nn : 0 ≤ ((((lam⁻¹ : ℝ) : ℂ) • A_mat f z - P_mat f lam z) i i).re := by
    rw [← hmat]
    have hq := hpsd.re_dotProduct_nonneg (Pi.single (M := fun _ => ℂ) i (1 : ℂ))
    have hval : star (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) ⬝ᵥ
        ((A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) *ᵥ
          Pi.single (M := fun _ => ℂ) i (1 : ℂ)) =
        ((A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0)) i i := by
      rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hval] at hq
    exact hq
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, A_mat] at hdiag_nn
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (wKer f (i - i) (z + (i, i))).re ≤ 1 :=
    (Complex.re_le_norm _).trans (norm_wKer_le_one hf _ _)
  have hP_le : (P_mat f lam z i i).re ≤ lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * 1) := by
    have : lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * (wKer f (i - i) (z + (i, i))).re) ≤
        lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
    have hinvC : (((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (i - i) (z + (i, i))).re =
        (Fintype.card G : ℝ)⁻¹ * (wKer f (i - i) (z + (i, i))).re := by
      rw [show ((Fintype.card G : ℝ)⁻¹ : ℂ) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [hinvC] at hdiag_nn
    linarith
  calc (Fintype.card G : ℝ) * (P_mat f lam z i i).re
      ≤ (Fintype.card G : ℝ) * (lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * 1)) :=
        mul_le_mul_of_nonneg_left hP_le hNpos.le
    _ = lam⁻¹ := by field_simp [hNpos.ne']

@[category API, AMS 5 11]
private lemma ravg_P_mat_vVec_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    cubeAvg f - lam ≤ ravg (fun z : G × G => ∑ i : G, ‖(P_mat f lam z *ᵥ vVec f z) i‖ ^ 2) := by
  have hpt : ∀ z : G × G,
      (star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z)).re ≤
      lam + ∑ i : G, ‖(P_mat f lam z *ᵥ vVec f z) i‖ ^ 2 := by
    intro z
    have hle1 : (A_mat f z).PosSemidef := A_mat_posSemidef f z
    have hev_le : ∀ k : G, (A_mat_isHermitian f z).eigenvalues k ≤ 1 := by
      intro k
      calc (A_mat_isHermitian f z).eigenvalues k
          ≤ ∑ j : G, (A_mat_isHermitian f z).eigenvalues j :=
            Finset.single_le_sum (fun j _ => A_mat_eigenvalues_nonneg f z j) (Finset.mem_univ k)
        _ ≤ 1 := A_mat_trace_le_one hf z
    have hpsd : ((A_mat_isHermitian f z).cfc
        (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s)).PosSemidef := by
      apply cfc_posSemidef; intro k
      have hk1 := hev_le k
      split_ifs with hlt <;> linarith
    have hmat : (A_mat_isHermitian f z).cfc (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s) =
        (lam : ℂ) • (1 : Matrix G G ℂ) + P_mat f lam z - A_mat f z := by
      have h1 : (A_mat_isHermitian f z).cfc (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s) +
          A_mat f z = (lam : ℂ) • (1 : Matrix G G ℂ) + P_mat f lam z := by
        conv_lhs => arg 2; rw [← cfc_id (A_mat_isHermitian f z)]
        rw [cfc_add_cfc]
        have hsimp : (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s + id s) =
            fun s => lam + if lam < s then (1 : ℝ) else 0 := by ext s; simp
        rw [hsimp, ← cfc_add_cfc]
        congr 1
        unfold Matrix.IsHermitian.cfc
        have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => lam) ∘ (A_mat_isHermitian f z).eigenvalues) =
            (lam : ℂ) • (1 : Matrix G G ℂ) := by
          ext a b; by_cases h : a = b <;> simp [h]
        rw [this, map_smul, map_one]
      exact eq_sub_of_add_eq h1
    have hre := hpsd.re_dotProduct_nonneg (vVec f z)
    rw [hmat, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul] at hre
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.add_re, smul_eq_mul,
      Complex.re_ofReal_mul] at hre
    have hv_ip : (star (vVec f z) ⬝ᵥ vVec f z).re = ∑ i : G, ‖vVec f z i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    have hP_ip : (star (vVec f z) ⬝ᵥ (P_mat f lam z *ᵥ vVec f z)).re =
        ∑ i : G, ‖(P_mat f lam z *ᵥ vVec f z) i‖ ^ 2 := by
      have h1 : star (vVec f z) ⬝ᵥ (P_mat f lam z *ᵥ vVec f z) =
          star (P_mat f lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f lam z *ᵥ vVec f z) := by
        rw [Matrix.star_mulVec, (P_mat_isHermitian f lam z).eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, P_mat_mul_self]
      rw [h1, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hv_ip, hP_ip] at hre
    have hv1 := vVec_norm_sq_le_one hf z
    nlinarith
  have havg := ravg_mono hpt
  rw [ravg_vVec_A_mat, ravg_add, ravg_const] at havg
  linarith

/-- Spectral cutoff lemma via finite pigeonhole on `[δ/8, δ/4]`. -/
@[category API, AMS 5 11]
private lemma exists_spectral_cutoff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (Q : ℕ) (hQ : 0 < Q) :
    let v := δ / (16 * (Q : ℝ))
    ∃ lam : ℝ, δ / 8 ≤ lam ∧ lam ≤ δ / 4 ∧
      ravg (fun z : G × G =>
        if ∃ i : G, |(A_mat_isHermitian f z).eigenvalues i - lam| ≤ v / 2 then (1 : ℝ) else 0) ≤
      16 / (δ * (Q : ℝ)) := by
  classical
  intro v
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  let grid : Fin Q → ℝ := fun k => δ / 8 + (2 * (k.val : ℝ) + 1) * v
  have hgrid_mem : ∀ k : Fin Q, δ / 8 ≤ grid k ∧ grid k ≤ δ / 4 := by
    intro k
    have hk_lt : (k.val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast k.isLt
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    constructor
    · dsimp only [grid]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
    · dsimp only [grid, v]
      have : (2 * (k.val : ℝ) + 1) * (δ / (16 * (Q : ℝ))) ≤
          (2 * (Q : ℝ)) * (δ / (16 * (Q : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) hv_pos.le
      have h2 : (2 * (Q : ℝ)) * (δ / (16 * (Q : ℝ))) = δ / 8 := by field_simp [hQpos.ne']; ring
      linarith
  have hdisj : ∀ y : ℝ, ∑ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0) ≤ 1 := by
    intro y
    by_cases hex : ∃ k : Fin Q, |y - grid k| ≤ v / 2
    · obtain ⟨k0, hk0⟩ := hex
      calc ∑ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0)
          = if |y - grid k0| ≤ v / 2 then 1 else 0 := by
            refine Finset.sum_eq_single k0 (fun k _ hne => ?_) (fun h => absurd (Finset.mem_univ k0) h)
            rw [if_neg]; intro hk
            have hdiff : 2 * v ≤ |grid k - grid k0| := by
              have hne_val : k.val ≠ k0.val := fun h => hne (Fin.ext h)
              have h1 : (1 : ℝ) ≤ |(k.val : ℝ) - (k0.val : ℝ)| := by
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have : (k.val : ℝ) + 1 ≤ (k0.val : ℝ) := by exact_mod_cast hlt
                  rw [abs_of_neg (by linarith)]; linarith
                · have : (k0.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hgt
                  rw [abs_of_pos (by linarith)]; linarith
              have hgd : grid k - grid k0 = (2 * v) * ((k.val : ℝ) - (k0.val : ℝ)) := by
                dsimp only [grid]; ring
              rw [hgd, abs_mul, abs_of_pos (by linarith)]
              nlinarith
            have htri : |grid k - grid k0| ≤ |y - grid k| + |y - grid k0| := by
              have : grid k - grid k0 = (y - grid k0) - (y - grid k) := by ring
              rw [this]; linarith [abs_sub (y - grid k0) (y - grid k)]
            linarith
        _ = 1 := if_pos hk0
        _ ≤ 1 := le_rfl
    · push Not at hex
      have : ∀ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0) = 0 :=
        fun k => if_neg (not_le.mpr (hex k))
      simp [this]
  have hv_le : v / 2 ≤ δ / 16 := by
    dsimp only [v]
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have : δ / (16 * (Q : ℝ)) ≤ δ / 16 := by
      apply div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
    linarith
  have havg_le : ravg (fun k : Fin Q => ravg (fun z : G × G =>
      if ∃ i : G, |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0)) ≤
      16 / (δ * (Q : ℝ)) := by
    rw [ravg_comm]
    calc ravg (fun z => ravg (fun k : Fin Q =>
            if ∃ i : G, |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0))
        ≤ ravg (fun _ : G × G => 16 / (δ * (Q : ℝ))) := by
          refine ravg_mono fun z => ?_
          unfold ravg; rw [Fintype.card_fin]
          set big := Finset.univ.filter (fun i : G => δ / 16 ≤ (A_mat_isHermitian f z).eigenvalues i)
          have hbig_card : (big.card : ℝ) ≤ 16 / δ := by
            have hsum : (δ / 16) * (big.card : ℝ) ≤ ∑ i : G, (A_mat_isHermitian f z).eigenvalues i := by
              calc (δ / 16) * (big.card : ℝ) = ∑ _i ∈ big, (δ / 16) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
                _ ≤ ∑ i ∈ big, (A_mat_isHermitian f z).eigenvalues i :=
                    Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
                _ ≤ ∑ i : G, (A_mat_isHermitian f z).eigenvalues i :=
                    Finset.sum_le_univ_sum_of_nonneg (A_mat_eigenvalues_nonneg f z)
            have h1 := hsum.trans (A_mat_trace_le_one hf z)
            rw [le_div_iff₀ hδ]; linarith
          have hsum_k : ∑ k : Fin Q,
              (if ∃ i : G, |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0) ≤
              (big.card : ℝ) := by
            calc ∑ k : Fin Q, (if ∃ i : G, |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0)
                ≤ ∑ k : Fin Q, ∑ i ∈ big,
                    (if |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  split_ifs with h
                  · obtain ⟨i0, hi0⟩ := h
                    have hi0_big : i0 ∈ big := by
                      rw [Finset.mem_filter]
                      refine ⟨Finset.mem_univ _, ?_⟩
                      have hgk := (hgrid_mem k).1
                      have hlo := (abs_le.mp hi0).1
                      linarith
                    calc (1 : ℝ) = if |(A_mat_isHermitian f z).eigenvalues i0 - grid k| ≤ v / 2 then 1 else 0 :=
                          (if_pos hi0).symm
                      _ ≤ ∑ i ∈ big, (if |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0) :=
                          Finset.single_le_sum
                            (f := fun i : G => if |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0)
                            (fun i _ => by split_ifs <;> norm_num) hi0_big
                  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
              _ = ∑ i ∈ big, ∑ k : Fin Q,
                    (if |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0) :=
                  Finset.sum_comm
              _ ≤ ∑ _i ∈ big, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdisj _
              _ = (big.card : ℝ) := by simp
          calc (Q : ℝ)⁻¹ * ∑ k : Fin Q, _
              ≤ (Q : ℝ)⁻¹ * (big.card : ℝ) := mul_le_mul_of_nonneg_left hsum_k (by positivity)
            _ ≤ (Q : ℝ)⁻¹ * (16 / δ) := mul_le_mul_of_nonneg_left hbig_card (by positivity)
            _ = 16 / (δ * (Q : ℝ)) := by ring
      _ = 16 / (δ * (Q : ℝ)) := ravg_const _
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  obtain ⟨k, hk⟩ := exists_of_ravg_le havg_le
  exact ⟨grid k, (hgrid_mem k).1, (hgrid_mem k).2, hk⟩

/-! #### 4.4 Smooth Ramp Functions and Finite Matrix Approximation to `N * P_mat` -/

/-- Piecewise-linear ramp from `0` on `(-∞, lam - r0]` to `1` on `[lam + r0, ∞)`. -/
private noncomputable def chiRamp (lam r0 s : ℝ) : ℝ :=
  if s ≤ lam - r0 then 0
  else if lam + r0 ≤ s then 1
  else (s - (lam - r0)) / (2 * r0)

private noncomputable def psiRamp (lam r0 s : ℝ) : ℝ :=
  if s ≤ lam - r0 then 0 else chiRamp lam r0 s / s

private noncomputable def phiRamp (lam r0 s : ℝ) : ℝ :=
  if s ≤ lam - r0 then 0 else chiRamp lam r0 s / s ^ 2

@[category API, AMS 5 11]
private lemma chiRamp_bounds (lam : ℝ) {r0 : ℝ} (hr0 : 0 < r0) (s : ℝ) :
    0 ≤ chiRamp lam r0 s ∧ chiRamp lam r0 s ≤ 1 := by
  unfold chiRamp
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h1 h2
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]; linarith

@[category API, AMS 5 11]
private lemma chiRamp_eq_max_min {lam r0 : ℝ} (hr0 : 0 < r0) (s : ℝ) :
    chiRamp lam r0 s = max 0 (min 1 ((s - (lam - r0)) / (2 * r0))) := by
  have hr2 : 0 < 2 * r0 := by positivity
  unfold chiRamp
  split_ifs with h1 h2
  · have hle : (s - (lam - r0)) / (2 * r0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr2.le
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  · have hge : 1 ≤ (s - (lam - r0)) / (2 * r0) := (one_le_div hr2).mpr (by linarith)
    rw [min_eq_left hge, max_eq_right zero_le_one]
  · push Not at h1 h2
    have h0 : 0 ≤ (s - (lam - r0)) / (2 * r0) := div_nonneg (by linarith) hr2.le
    have hle1 : (s - (lam - r0)) / (2 * r0) ≤ 1 := (div_le_one hr2).mpr (by linarith)
    rw [min_eq_right hle1, max_eq_right h0]

@[category API, AMS 5 11]
private lemma chiRamp_lip {lam r0 : ℝ} (hr0 : 0 < r0) (x y : ℝ) :
    |chiRamp lam r0 x - chiRamp lam r0 y| ≤ (2 * r0)⁻¹ * |x - y| := by
  have hr2 : 0 < 2 * r0 := by positivity
  rw [chiRamp_eq_max_min hr0 x, chiRamp_eq_max_min hr0 y,
    max_comm (0 : ℝ), max_comm (0 : ℝ), min_comm (1 : ℝ), min_comm (1 : ℝ)]
  have h1 : |max (min ((x - (lam - r0)) / (2 * r0)) (1 : ℝ)) (0 : ℝ) -
      max (min ((y - (lam - r0)) / (2 * r0)) (1 : ℝ)) (0 : ℝ)| ≤
      |min ((x - (lam - r0)) / (2 * r0)) (1 : ℝ) - min ((y - (lam - r0)) / (2 * r0)) (1 : ℝ)| :=
    abs_max_sub_max_le_abs _ _ _
  have h2 : |min ((x - (lam - r0)) / (2 * r0)) (1 : ℝ) - min ((y - (lam - r0)) / (2 * r0)) (1 : ℝ)| ≤
      |(x - (lam - r0)) / (2 * r0) - (y - (lam - r0)) / (2 * r0)| := by
    have hmin : ∀ p q c : ℝ, |min p c - min q c| ≤ |p - q| := by
      intro p q c
      rcases le_total p c with h1 | h1 <;> rcases le_total q c with h2 | h2
      · simp [min_eq_left h1, min_eq_left h2]
      · simp only [min_eq_left h1, min_eq_right h2]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · simp only [min_eq_right h1, min_eq_left h2]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · simp [min_eq_right h1, min_eq_right h2]
    exact hmin _ _ _
  have h3 : (x - (lam - r0)) / (2 * r0) - (y - (lam - r0)) / (2 * r0) = (2 * r0)⁻¹ * (x - y) := by
    field_simp [hr2.ne']; ring
  rw [h3, abs_mul, abs_of_pos (inv_pos.mpr hr2)] at h2
  exact h1.trans h2

@[category API, AMS 5 11]
private lemma psiRamp_lip {lam r0 : ℝ} (hr0 : 0 < r0) (hlo : 0 < lam - r0) (x y : ℝ) :
    |psiRamp lam r0 x - psiRamp lam r0 y| ≤
      ((2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹) * |x - y| := by
  set a := lam - r0
  set L := (2 * r0 * a)⁻¹ + (a ^ 2)⁻¹
  have hL0 : 0 ≤ L := by positivity
  have hstep : ∀ u v : ℝ, u ≤ v → |psiRamp lam r0 u - psiRamp lam r0 v| ≤ L * (v - u) := by
    intro u v huv
    by_cases hv : v ≤ lam - r0
    · have hu : u ≤ lam - r0 := huv.trans hv
      simp only [psiRamp, if_pos hu, if_pos hv, sub_self, abs_zero]
      exact mul_nonneg hL0 (by linarith)
    · push Not at hv
      by_cases hu : u ≤ lam - r0
      · simp only [psiRamp, if_pos hu, if_neg (not_le.mpr hv), zero_sub, abs_neg]
        have hcb := chiRamp_bounds lam hr0 v
        have hca : chiRamp lam r0 a = 0 := by simp [chiRamp, a]
        have hclip := chiRamp_lip (lam := lam) hr0 v a
        rw [hca, sub_zero, abs_of_nonneg hcb.1, abs_of_pos (by linarith : 0 < v - a)] at hclip
        rw [abs_of_nonneg (div_nonneg hcb.1 (by linarith))]
        calc chiRamp lam r0 v / v
            ≤ chiRamp lam r0 v / a := div_le_div_of_nonneg_left hcb.1 hlo hv.le
          _ ≤ ((2 * r0)⁻¹ * (v - a)) / a := div_le_div_of_nonneg_right hclip hlo.le
          _ = (2 * r0 * a)⁻¹ * (v - a) := by field_simp [hr0.ne', hlo.ne']
          _ ≤ L * (v - a) := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith [show (0 : ℝ) ≤ (a ^ 2)⁻¹ by positivity]) (by linarith)
          _ ≤ L * (v - u) := mul_le_mul_of_nonneg_left (by linarith) hL0
      · push Not at hu
        simp only [psiRamp, if_neg (not_le.mpr hu), if_neg (not_le.mpr hv)]
        have hu0 : 0 < u := lt_trans hlo hu
        have hv0 : 0 < v := lt_trans hlo hv
        have hdiff : chiRamp lam r0 u / u - chiRamp lam r0 v / v =
            (chiRamp lam r0 u - chiRamp lam r0 v) / u + chiRamp lam r0 v * (v - u) / (u * v) := by
          field_simp [hu0.ne', hv0.ne']; ring
        rw [hdiff]
        have hcb := chiRamp_bounds lam hr0 v
        have hclip := chiRamp_lip (lam := lam) hr0 u v
        rw [abs_sub_comm u v, abs_of_nonneg (by linarith : 0 ≤ v - u)] at hclip
        calc |(chiRamp lam r0 u - chiRamp lam r0 v) / u + chiRamp lam r0 v * (v - u) / (u * v)|
            ≤ |(chiRamp lam r0 u - chiRamp lam r0 v) / u| + |chiRamp lam r0 v * (v - u) / (u * v)| :=
              abs_add_le _ _
          _ = |chiRamp lam r0 u - chiRamp lam r0 v| / u + chiRamp lam r0 v * (v - u) / (u * v) := by
              rw [abs_div, abs_of_pos hu0, abs_of_nonneg (div_nonneg (mul_nonneg hcb.1 (by linarith)) (mul_pos hu0 hv0).le)]
          _ ≤ ((2 * r0)⁻¹ * (v - u)) / a + (1 * (v - u)) / (a ^ 2) := by
              have h1 : |chiRamp lam r0 u - chiRamp lam r0 v| / u ≤ ((2 * r0)⁻¹ * (v - u)) / a :=
                (div_le_div_of_nonneg_right hclip hu0.le).trans
                  (div_le_div_of_nonneg_left (by positivity) hlo hu.le)
              have h2 : chiRamp lam r0 v * (v - u) / (u * v) ≤ (1 * (v - u)) / (a ^ 2) := by
                have hnum : chiRamp lam r0 v * (v - u) ≤ 1 * (v - u) :=
                  mul_le_mul_of_nonneg_right hcb.2 (by linarith)
                have hden : a ^ 2 ≤ u * v := by nlinarith
                exact (div_le_div_of_nonneg_right hnum (mul_pos hu0 hv0).le).trans
                  (div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hlo) hden)
              linarith
          _ = L * (v - u) := by dsimp only [L]; field_simp [hr0.ne', hlo.ne']
  rcases le_total x y with hxy | hyx
  · rw [show |x - y| = y - x by rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
    exact hstep x y hxy
  · rw [abs_sub_comm (psiRamp lam r0 x), show |x - y| = x - y by exact abs_of_nonneg (by linarith)]
    exact hstep y x hyx

@[category API, AMS 5 11]
private lemma phiRamp_lip {lam r0 : ℝ} (hr0 : 0 < r0) (hlo : 0 < lam - r0) (x y : ℝ) :
    |phiRamp lam r0 x - phiRamp lam r0 y| ≤
      ((2 * r0 * (lam - r0) ^ 2)⁻¹ + 2 * ((lam - r0) ^ 3)⁻¹) * |x - y| := by
  set a := lam - r0
  set L := (2 * r0 * a ^ 2)⁻¹ + 2 * (a ^ 3)⁻¹
  have hL0 : 0 ≤ L := by positivity
  have hstep : ∀ u v : ℝ, u ≤ v → |phiRamp lam r0 u - phiRamp lam r0 v| ≤ L * (v - u) := by
    intro u v huv
    by_cases hv : v ≤ lam - r0
    · have hu : u ≤ lam - r0 := huv.trans hv
      simp only [phiRamp, if_pos hu, if_pos hv, sub_self, abs_zero]
      exact mul_nonneg hL0 (by linarith)
    · push Not at hv
      by_cases hu : u ≤ lam - r0
      · simp only [phiRamp, if_pos hu, if_neg (not_le.mpr hv), zero_sub, abs_neg]
        have hcb := chiRamp_bounds lam hr0 v
        have hca : chiRamp lam r0 a = 0 := by simp [chiRamp, a]
        have hclip := chiRamp_lip (lam := lam) hr0 v a
        rw [hca, sub_zero, abs_of_nonneg hcb.1, abs_of_pos (by linarith : 0 < v - a)] at hclip
        rw [abs_of_nonneg (div_nonneg hcb.1 (sq_nonneg v))]
        calc chiRamp lam r0 v / v ^ 2
            ≤ chiRamp lam r0 v / a ^ 2 := div_le_div_of_nonneg_left hcb.1 (sq_pos_of_pos hlo) (by nlinarith)
          _ ≤ ((2 * r0)⁻¹ * (v - a)) / a ^ 2 := div_le_div_of_nonneg_right hclip (sq_nonneg a)
          _ = (2 * r0 * a ^ 2)⁻¹ * (v - a) := by field_simp [hr0.ne', hlo.ne']
          _ ≤ L * (v - a) := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith [show (0 : ℝ) ≤ 2 * (a ^ 3)⁻¹ by positivity]) (by linarith)
          _ ≤ L * (v - u) := mul_le_mul_of_nonneg_left (by linarith) hL0
      · push Not at hu
        simp only [phiRamp, if_neg (not_le.mpr hu), if_neg (not_le.mpr hv)]
        have hu0 : 0 < u := lt_trans hlo hu
        have hv0 : 0 < v := lt_trans hlo hv
        have hdiff : chiRamp lam r0 u / u ^ 2 - chiRamp lam r0 v / v ^ 2 =
            (chiRamp lam r0 u - chiRamp lam r0 v) / u ^ 2 +
            chiRamp lam r0 v * (v - u) * (v + u) / (u ^ 2 * v ^ 2) := by
          field_simp [hu0.ne', hv0.ne']; ring
        rw [hdiff]
        have hcb := chiRamp_bounds lam hr0 v
        have hclip := chiRamp_lip (lam := lam) hr0 u v
        rw [abs_sub_comm u v, abs_of_nonneg (by linarith : 0 ≤ v - u)] at hclip
        have hfrac : (v + u) / (u ^ 2 * v ^ 2) ≤ 2 / a ^ 3 := by
          have hau2 : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hlo.le hu.le 2
          have hav2 : a ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hlo.le hv.le 2
          have h1 : 1 / (u ^ 2 * v) ≤ 1 / a ^ 3 :=
            div_le_div_of_nonneg_left zero_le_one (pow_pos hlo 3)
              (by calc a ^ 3 = a ^ 2 * a := by ring
                    _ ≤ u ^ 2 * v := mul_le_mul hau2 hv.le hlo.le (sq_nonneg u))
          have h2 : 1 / (u * v ^ 2) ≤ 1 / a ^ 3 :=
            div_le_div_of_nonneg_left zero_le_one (pow_pos hlo 3)
              (by calc a ^ 3 = a * a ^ 2 := by ring
                    _ ≤ u * v ^ 2 := mul_le_mul hu.le hav2 (sq_nonneg a) hu0.le)
          have hsplit : (v + u) / (u ^ 2 * v ^ 2) = 1 / (u ^ 2 * v) + 1 / (u * v ^ 2) := by
            field_simp [hu0.ne', hv0.ne']
          calc (v + u) / (u ^ 2 * v ^ 2) = 1 / (u ^ 2 * v) + 1 / (u * v ^ 2) := hsplit
            _ ≤ 1 / a ^ 3 + 1 / a ^ 3 := add_le_add h1 h2
            _ = 2 / a ^ 3 := by ring
        calc |(chiRamp lam r0 u - chiRamp lam r0 v) / u ^ 2 +
                chiRamp lam r0 v * (v - u) * (v + u) / (u ^ 2 * v ^ 2)|
            ≤ |(chiRamp lam r0 u - chiRamp lam r0 v) / u ^ 2| +
              |chiRamp lam r0 v * (v - u) * (v + u) / (u ^ 2 * v ^ 2)| := abs_add_le _ _
          _ = |chiRamp lam r0 u - chiRamp lam r0 v| / u ^ 2 +
              chiRamp lam r0 v * (v - u) * ((v + u) / (u ^ 2 * v ^ 2)) := by
              rw [abs_div, abs_of_pos (sq_pos_of_pos hu0),
                abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hcb.1 (by linarith)) (by linarith)) (by positivity)),
                mul_div_assoc]
          _ ≤ ((2 * r0)⁻¹ * (v - u)) / a ^ 2 + (1 * (v - u)) * (2 / a ^ 3) := by
              have h1 : |chiRamp lam r0 u - chiRamp lam r0 v| / u ^ 2 ≤ ((2 * r0)⁻¹ * (v - u)) / a ^ 2 :=
                (div_le_div_of_nonneg_right hclip (sq_nonneg u)).trans
                  (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlo) (pow_le_pow_left₀ hlo.le hu.le 2))
              have h2 : chiRamp lam r0 v * (v - u) * ((v + u) / (u ^ 2 * v ^ 2)) ≤
                  (1 * (v - u)) * (2 / a ^ 3) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hcb.2 (by linarith)) hfrac
                  (div_nonneg (by linarith) (by positivity)) (by linarith)
              linarith
          _ = L * (v - u) := by dsimp only [L]; field_simp [hr0.ne', hlo.ne']
  rcases le_total x y with hxy | hyx
  · rw [show |x - y| = y - x by rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
    exact hstep x y hxy
  · rw [abs_sub_comm (phiRamp lam r0 x), show |x - y| = x - y by exact abs_of_nonneg (by linarith)]
    exact hstep y x hyx

@[category API, AMS 5 11]
private lemma chiRamp_eq_mul_psiRamp {lam r0 : ℝ} (hlo : 0 < lam - r0) (s : ℝ) :
    chiRamp lam r0 s = s * psiRamp lam r0 s := by
  unfold psiRamp
  split_ifs with h
  · simp [chiRamp, h]
  · push Not at h
    have hs : s ≠ 0 := (lt_trans hlo h).ne'
    field_simp [hs]

@[category API, AMS 5 11]
private lemma psiRamp_eq_mul_phiRamp {lam r0 : ℝ} (hlo : 0 < lam - r0) (s : ℝ) :
    psiRamp lam r0 s = s * phiRamp lam r0 s := by
  unfold psiRamp phiRamp
  split_ifs with h
  · simp
  · push Not at h
    have hs : s ≠ 0 := (lt_trans hlo h).ne'
    field_simp [hs]

/-- Finite `M × M` matrix `D_samp` of sampled kernel entries (Equation (110)). -/
private noncomputable def D_samp {G : Type*} [AddCommGroup G] [Fintype G] {M : ℕ}
    (f : G × G → ℂ) (ns : Fin M → G) (z : G × G) : Matrix (Fin M) (Fin M) ℂ :=
  fun ℓ ℓ' => ((M : ℝ)⁻¹ : ℂ) * wKer f (ns ℓ' - ns ℓ) (z + (ns ℓ, ns ℓ))

/-- Sampled column vector `a_samp` for index `i : G` (Equation (110)). -/
private noncomputable def a_samp {G : Type*} [AddCommGroup G] [Fintype G] {M : ℕ}
    (f : G × G → ℂ) (ns : Fin M → G) (z : G × G) (i : G) : Fin M → ℂ :=
  fun ℓ => ((Real.sqrt (M : ℝ))⁻¹ : ℝ) * wKer f (i - ns ℓ) (z + (ns ℓ, ns ℓ))

/-- Matrix `T_samp : Matrix (G × G) (Fin M) ℂ` whose `T_sampᴴ * T_samp = D_samp`. -/
private noncomputable def T_samp {G : Type*} [AddCommGroup G] [Fintype G] {M : ℕ}
    (f : G × G → ℂ) (ns : Fin M → G) (z : G × G) : Matrix (G × G) (Fin M) ℂ :=
  fun p ℓ => ((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) * xiVec f z (ns ℓ) p

@[category API, AMS 5 11]
private lemma D_samp_eq_T_conjTranspose_mul_T {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {M : ℕ} (hM : 0 < M) (f : G × G → ℂ) (ns : Fin M → G) (z : G × G) :
    D_samp f ns z = (T_samp f ns z)ᴴ * T_samp f ns z := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext ℓ ℓ'
  rw [D_samp, wKer_eq_avg_xiVec, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, T_samp, avg, star_mul', Complex.star_def,
    Complex.conj_ofReal, Fintype.card_prod, Nat.cast_mul]
  have hfac : ∀ p : G × G,
      (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (xiVec f z (ns ℓ) p) *
      ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * xiVec f z (ns ℓ') p) =
      (((M : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        ((starRingEnd ℂ) (xiVec f z (ns ℓ) p) * xiVec f z (ns ℓ') p) := by
    intro p
    have hsq : ((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹) *
        ((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹) =
        (M : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt hMpos.le]
      field_simp [hMpos.ne', hNpos.ne']
    have hsqC : ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) =
        (((M : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hsq
    calc (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (xiVec f z (ns ℓ) p) *
          ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * xiVec f z (ns ℓ') p)
        = ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((starRingEnd ℂ) (xiVec f z (ns ℓ) p) * xiVec f z (ns ℓ') p) := by ring
      _ = _ := by rw [hsqC]
  simp_rw [hfac, ← Finset.mul_sum]
  push_cast; ring

@[category API, AMS 5 11]
private lemma D_samp_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {M : ℕ} (hM : 0 < M) (f : G × G → ℂ) (ns : Fin M → G) (z : G × G) :
    (D_samp f ns z).IsHermitian := by
  rw [D_samp_eq_T_conjTranspose_mul_T hM]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian

/-- Finite matrix approximation `(110)` to the rescaled projection entry `|G| * P_mat f lam z i j`. -/
private noncomputable def approxPEntry {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {M : ℕ} (hM : 0 < M) (f : G × G → ℂ) (ns : Fin M → G) (lam r0 : ℝ)
    (z : G × G) (i j : G) : ℂ :=
  star (a_samp f ns z i) ⬝ᵥ ((D_samp_isHermitian hM f ns z).cfc (phiRamp lam r0) *ᵥ a_samp f ns z j)

/-- Bilinear operator-norm bound `‖star u ⬝ᵥ (X *ᵥ v)‖ ≤ ‖u‖₂ * opNormM X * ‖v‖₂`. -/
@[category API, AMS 5 11]
private lemma norm_star_dotProduct_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (u : m → ℂ) (X : Matrix m n ℂ) (v : n → ℂ) :
    ‖star u ⬝ᵥ (X *ᵥ v)‖ ≤ ‖WithLp.toLp 2 u‖ * opNormM X * ‖WithLp.toLp 2 v‖ := by
  have hin : star u ⬝ᵥ (X *ᵥ v) = inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 (X *ᵥ v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hin]
  calc ‖inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 (X *ᵥ v))‖
      ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 (X *ᵥ v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 u‖ * (opNormM X * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le X _) (norm_nonneg _)
    _ = ‖WithLp.toLp 2 u‖ * opNormM X * ‖WithLp.toLp 2 v‖ := by ring

/-- Existence of `M` sample indices `ns` whose finite kernel formula approximates `|G| * P_mat`
uniformly in `(i, j)` off the spectral gap bad set (Equations (108)–(110)). -/
@[category API, AMS 5 11]
private lemma exists_kernel_sample_approx {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam r0 : ℝ} (hr0 : 0 < r0) (hlo : 0 < lam - r0) {M : ℕ} (hM : 0 < M) :
    let Lψ := (2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹
    ∃ ns : Fin M → G,
      ravg (fun z : G × G =>
        frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ)) ≤ (M : ℝ)⁻¹ ∧
      ∀ z : G × G, (∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0) →
        ∀ i j : G,
          ‖(Fintype.card G : ℂ) * P_mat f lam z i j - approxPEntry hM f ns lam r0 z i j‖ ≤
            Lψ * frobNorm (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ) := by
  intro Lψ
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Write `B_mat z * (B_mat z)ᴴ = avg_{i : G} Y_i(z)` where `Y_i(z)` has `frobSq ≤ 1`.
  let Y : G → (G × G) → Matrix (G × G) (G × G) ℂ := fun i z p q =>
    (((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ) * (xiVec f z i p * star (xiVec f z i q))
  have hY_frob : ∀ i z, frobSq (Y i z) ≤ 1 := by
    intro i z
    unfold frobSq Y
    have hpt : ∀ p q : G × G,
        ‖(((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ) * (xiVec f z i p * star (xiVec f z i q))‖ ^ 2 ≤
        ((Fintype.card G : ℝ) ^ 2)⁻¹ ^ 2 := by
      intro p q
      rw [norm_mul, norm_mul, norm_star]
      have h1 : ‖xiVec f z i p‖ * ‖xiVec f z i q‖ ≤ 1 :=
        mul_le_one₀ (norm_xiVec_le_one hf _ _ _) (norm_nonneg _) (norm_xiVec_le_one hf _ _ _)
      have h1sq : (‖xiVec f z i p‖ * ‖xiVec f z i q‖) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (norm_nonneg (xiVec f z i p)) (norm_nonneg (xiVec f z i q))]
      have h2 : ‖(((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ)‖ = ((Fintype.card G : ℝ) ^ 2)⁻¹ := by
        rw [show (((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ) = ((((Fintype.card G : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h2, mul_pow]
      nlinarith [sq_nonneg ((Fintype.card G : ℝ) ^ 2)⁻¹]
    calc ∑ p : G × G, ∑ q : G × G, ‖Y i z p q‖ ^ 2
        ≤ ∑ _p : G × G, ∑ _q : G × G, ((Fintype.card G : ℝ) ^ 2)⁻¹ ^ 2 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hpt p q
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
            Nat.cast_mul]
          field_simp [hNpos.ne']
  have hY_avg : ravg (fun i : G => ravg (fun z : G × G => frobSq (Y i z))) ≤ (1 : ℝ) ^ 2 := by
    rw [one_pow]
    exact (ravg_mono fun i => (ravg_mono fun z => hY_frob i z).trans (ravg_const 1).le).trans
      (ravg_const 1).le
  obtain ⟨ns, hns⟩ := hilbert_sample_matrix Y zero_lt_one hY_avg hM
  have hK_eq : ∀ z, Matrix.of (fun p q => avg (fun i => Y i z p q)) = B_mat f z * (B_mat f z)ᴴ := by
    intro z; ext p q
    simp only [Matrix.of_apply, avg, Y, Matrix.mul_apply, Matrix.conjTranspose_apply, B_mat,
      star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹) *
        ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹) =
        (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt hNpos.le]; field_simp [hNpos.ne']
    have hsqC : ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) =
        (((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hsq
    calc ((Fintype.card G : ℂ))⁻¹ * ((((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ) * (xiVec f z i p * (starRingEnd ℂ) (xiVec f z i q)))
        = (((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            (xiVec f z i p * (starRingEnd ℂ) (xiVec f z i q)) := by push_cast; ring
      _ = ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
            (xiVec f z i p * (starRingEnd ℂ) (xiVec f z i q)) := by rw [hsqC]
      _ = _ := by ring
  have hK'_eq : ∀ z, (M : ℂ)⁻¹ • (∑ j : Fin M, Y (ns j) z) = T_samp f ns z * (T_samp f ns z)ᴴ := by
    intro z; ext p q
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, T_samp, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hsq : ((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹) *
        ((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹) =
        (M : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt hMpos.le]; field_simp [hMpos.ne', hNpos.ne']
    have hsqC : ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) =
        (((M : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hsq
    calc (M : ℂ)⁻¹ * ((((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ) * (xiVec f z (ns ℓ) p * (starRingEnd ℂ) (xiVec f z (ns ℓ) q)))
        = (((M : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            (xiVec f z (ns ℓ) p * (starRingEnd ℂ) (xiVec f z (ns ℓ) q)) := by push_cast; ring
      _ = ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
            (xiVec f z (ns ℓ) p * (starRingEnd ℂ) (xiVec f z (ns ℓ) q)) := by rw [hsqC]
      _ = _ := by ring
  refine ⟨ns, ?_, ?_⟩
  · have heq : ∀ z, frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ) =
        frobSq ((M : ℂ)⁻¹ • (∑ j : Fin M, Y (ns j) z) - Matrix.of (fun p q => avg (fun i => Y i z p q))) := by
      intro z
      rw [hK_eq z, hK'_eq z]
      have : B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ =
          -(T_samp f ns z * (T_samp f ns z)ᴴ - B_mat f z * (B_mat f z)ᴴ) := by abel
      rw [this]; unfold frobSq; simp only [Matrix.neg_apply, norm_neg]
    simp_rw [heq]; simpa using hns
  · intro z hgap i j
    -- Off the gap bad set, `P_mat f lam z = (A_mat_isHermitian f z).cfc (chiRamp lam r0)`.
    have hP_chi : P_mat f lam z = (A_mat_isHermitian f z).cfc (chiRamp lam r0) := by
      apply cfc_congr_on_spec
      intro k
      have hk := hgap k
      unfold chiRamp
      by_cases hlt : lam < (A_mat_isHermitian f z).eigenvalues k
      · have hgt : lam + r0 ≤ (A_mat_isHermitian f z).eigenvalues k := by
          rw [abs_of_pos (by linarith)] at hk; linarith
        have hnot : ¬ (A_mat_isHermitian f z).eigenvalues k ≤ lam - r0 := by linarith
        simp [hlt, hgt, hnot]
      · have hle : (A_mat_isHermitian f z).eigenvalues k ≤ lam - r0 := by
          rw [abs_of_nonpos (by linarith)] at hk; linarith
        simp [hlt, hle]
    let Kz := B_mat f z * (B_mat f z)ᴴ
    let Kz' := T_samp f ns z * (T_samp f ns z)ᴴ
    have hKz : Kz.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose (B_mat f z)).isHermitian
    have hKz' : Kz'.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose (T_samp f ns z)).isHermitian
    have hA_B : A_mat f z = (B_mat f z)ᴴ * B_mat f z := A_mat_eq_B_conjTranspose_mul_B f z
    have hchi_K : (A_mat_isHermitian f z).cfc (chiRamp lam r0) =
        (B_mat f z)ᴴ * hKz.cfc (psiRamp lam r0) * B_mat f z := by
      have hfn : chiRamp lam r0 = fun s => s * psiRamp lam r0 s := by
        ext s; exact chiRamp_eq_mul_psiRamp hlo s
      rw [hfn]
      have h1 := cfc_conjTranspose_mul_self (B_mat f z) (psiRamp lam r0)
        (by rw [← hA_B]; exact A_mat_isHermitian f z) hKz
      have heq : (A_mat_isHermitian f z).cfc (fun s => s * psiRamp lam r0 s) =
          (show ((B_mat f z)ᴴ * B_mat f z).IsHermitian by rw [← hA_B]; exact A_mat_isHermitian f z).cfc
            (fun s => s * psiRamp lam r0 s) := by congr!
      rw [heq]; exact h1
    have hpsi_K' : hKz'.cfc (psiRamp lam r0) =
        T_samp f ns z * (D_samp_isHermitian hM f ns z).cfc (phiRamp lam r0) * (T_samp f ns z)ᴴ := by
      have hfn : psiRamp lam r0 = fun s => s * phiRamp lam r0 s := by
        ext s; exact psiRamp_eq_mul_phiRamp hlo s
      rw [hfn]
      have hD_T := D_samp_eq_T_conjTranspose_mul_T hM f ns z
      have h1 := cfc_mul_conjTranspose_self (T_samp f ns z) (phiRamp lam r0) hKz'
        (by rw [← hD_T]; exact D_samp_isHermitian hM f ns z)
      have heq : (D_samp_isHermitian hM f ns z).cfc (phiRamp lam r0) =
          (show ((T_samp f ns z)ᴴ * T_samp f ns z).IsHermitian by
            rw [← hD_T]; exact D_samp_isHermitian hM f ns z).cfc (phiRamp lam r0) := by congr!
      rw [heq]; exact h1
    -- Define normalized vectors `xi_i_n = |G|⁻¹ • xiVec f z i` of Euclidean norm `≤ 1`.
    let xN : G → (G × G) → ℂ := fun k p => ((Fintype.card G : ℝ)⁻¹ : ℂ) * xiVec f z k p
    have hxN_norm : ∀ k : G, ‖WithLp.toLp 2 (xN k)‖ ≤ 1 := by
      intro k
      have hsq : ‖WithLp.toLp 2 (xN k)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ p : G × G, ‖((Fintype.card G : ℝ)⁻¹ : ℂ) * xiVec f z k p‖ ^ 2 ≤ 1
        calc ∑ p : G × G, ‖((Fintype.card G : ℝ)⁻¹ : ℂ) * xiVec f z k p‖ ^ 2
            ≤ ∑ _p : G × G, ((Fintype.card G : ℝ)⁻¹) ^ 2 := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [norm_mul, show ((Fintype.card G : ℝ)⁻¹ : ℂ) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
              have h1 := norm_xiVec_le_one hf z k p
              have h1sq : ‖xiVec f z k p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (xiVec f z k p)]
              nlinarith [sq_nonneg (Fintype.card G : ℝ)⁻¹]
          _ = 1 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
              field_simp [hNpos.ne']
      nlinarith [norm_nonneg (WithLp.toLp 2 (xN k))]
    have hT_xN : ∀ k : G, (T_samp f ns z)ᴴ *ᵥ xN k = a_samp f ns z k := by
      intro k; ext ℓ
      rw [Matrix.mulVec, dotProduct, a_samp, wKer_eq_avg_xiVec]
      simp only [Matrix.conjTranspose_apply, T_samp, xN, avg, star_mul', Complex.star_def,
        Complex.conj_ofReal, Fintype.card_prod, Nat.cast_mul]
      have hpt : ∀ p : G × G,
          (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (xiVec f z (ns ℓ) p) *
          (((Fintype.card G : ℝ)⁻¹ : ℂ) * xiVec f z k p) =
          (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * ((((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℂ) *
            ((starRingEnd ℂ) (xiVec f z (ns ℓ) p) * xiVec f z k p)) := by
        intro p
        have hsc : (Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ * (Fintype.card G : ℝ)⁻¹ =
            (Real.sqrt (M : ℝ))⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ := by
          field_simp [hMpos.ne', hNpos.ne']
        have hscC : ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) * ((Fintype.card G : ℝ)⁻¹ : ℂ) =
            ((((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ)) * (((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℂ) := by
          exact_mod_cast hsc
        calc (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (xiVec f z (ns ℓ) p) *
              (((Fintype.card G : ℝ)⁻¹ : ℂ) * xiVec f z k p)
            = ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * ((Fintype.card G : ℝ)⁻¹ : ℂ)) *
              ((starRingEnd ℂ) (xiVec f z (ns ℓ) p) * xiVec f z k p) := by ring
          _ = _ := by rw [hscC]; ring
      simp_rw [hpt, ← Finset.mul_sum]
      push_cast; ring
    have hP_ip : (Fintype.card G : ℂ) * P_mat f lam z i j =
        star (xN i) ⬝ᵥ (hKz.cfc (psiRamp lam r0) *ᵥ xN j) := by
      rw [hP_chi, hchi_K]
      have hcol : ∀ k p, B_mat f z p k = ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) * xN k p := by
        intro k p; simp only [B_mat, xN]
        have : (Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ =
            (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Fintype.card G : ℝ)⁻¹ := mul_inv _ _
        rw [this]; push_cast; ring
      simp_rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hcol i p, hcol j q, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : (Fintype.card G : ℝ) * ((Real.sqrt (Fintype.card G : ℝ))⁻¹ *
          (Real.sqrt (Fintype.card G : ℝ))⁻¹) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hNpos.le, mul_inv_cancel₀ hNpos.ne']
      have hsqC : (Fintype.card G : ℂ) * ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) = 1 := by exact_mod_cast hsq
      calc (Fintype.card G : ℂ) *
            (((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (xN i p)) *
              hKz.cfc (psiRamp lam r0) p q *
              ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * xN j q))
          = ((Fintype.card G : ℂ) * ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ))) *
            ((starRingEnd ℂ) (xN i p) * (hKz.cfc (psiRamp lam r0) p q * xN j q)) := by ring
        _ = (starRingEnd ℂ) (xN i p) * (hKz.cfc (psiRamp lam r0) p q * xN j q) := by rw [hsqC, one_mul]
    have hA_ip : approxPEntry hM f ns lam r0 z i j =
        star (xN i) ⬝ᵥ (hKz'.cfc (psiRamp lam r0) *ᵥ xN j) := by
      unfold approxPEntry
      rw [hpsi_K', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hT_xN j, ← hT_xN i,
        Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
    rw [hP_ip, hA_ip, ← dotProduct_sub, ← Matrix.sub_mulVec]
    set D_psi : Matrix (G × G) (G × G) ℂ := hKz.cfc (psiRamp lam r0) - hKz'.cfc (psiRamp lam r0)
    have hcs : ‖star (xN i) ⬝ᵥ (D_psi *ᵥ xN j)‖ ≤ opNormM D_psi := by
      have h1 := norm_star_dotProduct_mulVec_le (xN i) D_psi (xN j)
      calc ‖star (xN i) ⬝ᵥ (D_psi *ᵥ xN j)‖
          ≤ ‖WithLp.toLp 2 (xN i)‖ * opNormM D_psi * ‖WithLp.toLp 2 (xN j)‖ := h1
        _ ≤ 1 * opNormM D_psi * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hxN_norm i) (opNormM_nonneg _))
              (hxN_norm j) (norm_nonneg _) (mul_nonneg zero_le_one (opNormM_nonneg _))
        _ = opNormM D_psi := by ring
    have hLψ0 : 0 ≤ Lψ := by dsimp only [Lψ]; positivity
    have hlip := frobSq_cfc_sub_le hKz hKz' hLψ0 (psiRamp_lip hr0 hlo)
    have hfrob : frobNorm D_psi ≤ Lψ * frobNorm (Kz - Kz') := by
      rw [frobNorm, frobNorm, ← Real.sqrt_sq hLψ0, ← Real.sqrt_mul (sq_nonneg Lψ)]
      exact Real.sqrt_le_sqrt hlip
    exact hcs.trans ((opNormM_le_frobNorm _).trans hfrob)

/-- Sensitivity of `approxPEntry` to perturbing the underlying `wKer` values (using Hermitian
symmetrization of the perturbed `M × M` matrix `D'`). -/
private noncomputable def approxPEntryRaw {M : ℕ}
    (D : Matrix (Fin M) (Fin M) ℂ) (ai aj : Fin M → ℂ) (lam r0 : ℝ) : ℂ :=
  let DH := ((1 / 2 : ℝ) : ℂ) • (D + Dᴴ)
  have hDH : DH.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  star ai ⬝ᵥ (hDH.cfc (phiRamp lam r0) *ᵥ aj)

@[category API, AMS 5 11]
private lemma approxPEntryRaw_eq_approxPEntry {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {M : ℕ} (hM : 0 < M) (f : G × G → ℂ) (ns : Fin M → G) (lam r0 : ℝ) (z : G × G) (i j : G) :
    approxPEntryRaw (D_samp f ns z) (a_samp f ns z i) (a_samp f ns z j) lam r0 =
    approxPEntry hM f ns lam r0 z i j := by
  unfold approxPEntryRaw approxPEntry
  have hH := D_samp_isHermitian hM f ns z
  have hDH : ((1 / 2 : ℝ) : ℂ) • (D_samp f ns z + (D_samp f ns z)ᴴ) = D_samp f ns z := by
    rw [hH.eq]; ext a b; simp; ring
  congr!

@[category API, AMS 5 11]
private lemma norm_approxPEntryRaw_sub_le {M : ℕ} (hM : 0 < M)
    {lam r0 : ℝ} (hr0 : 0 < r0) (hlo : 0 < lam - r0)
    (D D' : Matrix (Fin M) (Fin M) ℂ) (hD : D.IsHermitian)
    (ai ai' aj aj' : Fin M → ℂ)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hai : ∀ ℓ, ‖ai ℓ‖ ≤ (Real.sqrt (M : ℝ))⁻¹)
    (haj : ∀ ℓ, ‖aj ℓ‖ ≤ (Real.sqrt (M : ℝ))⁻¹)
    (hDD' : ∀ ℓ ℓ', ‖D' ℓ ℓ' - D ℓ ℓ'‖ ≤ (M : ℝ)⁻¹ * ε)
    (hai' : ∀ ℓ, ‖ai' ℓ - ai ℓ‖ ≤ (Real.sqrt (M : ℝ))⁻¹ * ε)
    (haj' : ∀ ℓ, ‖aj' ℓ - aj ℓ‖ ≤ (Real.sqrt (M : ℝ))⁻¹ * ε) :
    let Lϕ := (2 * r0 * (lam - r0) ^ 2)⁻¹ + 2 * ((lam - r0) ^ 3)⁻¹
    let Mϕ := ((lam - r0) ^ 2)⁻¹
    ‖approxPEntryRaw D' ai' aj' lam r0 - approxPEntryRaw D ai aj lam r0‖ ≤
      (Lϕ + Mϕ * (2 + ε)) * ε := by
  intro Lϕ Mϕ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let DH' : Matrix (Fin M) (Fin M) ℂ := ((1 / 2 : ℝ) : ℂ) • (D' + D'ᴴ)
  have hDH' : DH'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hDH_eq : ((1 / 2 : ℝ) : ℂ) • (D + Dᴴ) = D := by
    rw [hD.eq]; ext a b; simp; ring
  have h1 : approxPEntryRaw D ai aj lam r0 = star ai ⬝ᵥ (hD.cfc (phiRamp lam r0) *ᵥ aj) := by
    unfold approxPEntryRaw; congr!
  have h2 : approxPEntryRaw D' ai' aj' lam r0 = star ai' ⬝ᵥ (hDH'.cfc (phiRamp lam r0) *ᵥ aj') := rfl
  rw [h1, h2]
  have hvec_norm : ∀ (v : Fin M → ℂ) (c : ℝ), 0 ≤ c → (∀ ℓ, ‖v ℓ‖ ≤ (Real.sqrt (M : ℝ))⁻¹ * c) →
      ‖WithLp.toLp 2 v‖ ≤ c := by
    intro v c hc hv
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ ℓ : Fin M, ‖v ℓ‖ ^ 2
          ≤ ∑ _ℓ : Fin M, (M : ℝ)⁻¹ * c ^ 2 := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            have := hv ℓ
            have hinv : ((Real.sqrt (M : ℝ))⁻¹ * c) ^ 2 = (M : ℝ)⁻¹ * c ^ 2 := by
              rw [mul_pow, inv_pow, Real.sq_sqrt hMpos.le]
            rw [← hinv]; nlinarith [norm_nonneg (v ℓ)]
        _ = c ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hni : ‖WithLp.toLp 2 ai‖ ≤ 1 := hvec_norm ai 1 zero_le_one (fun ℓ => by simpa using hai ℓ)
  have hnj : ‖WithLp.toLp 2 aj‖ ≤ 1 := hvec_norm aj 1 zero_le_one (fun ℓ => by simpa using haj ℓ)
  have hndi : ‖WithLp.toLp 2 (ai' - ai)‖ ≤ ε := hvec_norm (ai' - ai) ε hε0 hai'
  have hndj : ‖WithLp.toLp 2 (aj' - aj)‖ ≤ ε := hvec_norm (aj' - aj) ε hε0 haj'
  have hni' : ‖WithLp.toLp 2 ai'‖ ≤ 1 + ε := by
    have : WithLp.toLp 2 ai' = WithLp.toLp 2 ai + WithLp.toLp 2 (ai' - ai) := by
      ext ℓ; simp
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have hfrob_D : frobNorm (DH' - D) ≤ ε := by
    have hsq : frobSq (DH' - D) ≤ ε ^ 2 := by
      unfold frobSq
      calc ∑ ℓ : Fin M, ∑ ℓ' : Fin M, ‖(DH' - D) ℓ ℓ'‖ ^ 2
          ≤ ∑ _ℓ : Fin M, ∑ _ℓ' : Fin M, ((M : ℝ)⁻¹ * ε) ^ 2 := by
            refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun ℓ' _ => ?_
            have hent : (DH' - D) ℓ ℓ' = ((1 / 2 : ℝ) : ℂ) * ((D' ℓ ℓ' - D ℓ ℓ') + star (D' ℓ' ℓ - D ℓ' ℓ)) := by
              have hDsym : star (D ℓ' ℓ) = D ℓ ℓ' := by
                have := congr_fun (congr_fun hD.eq ℓ) ℓ'
                simpa [Matrix.conjTranspose_apply] using this
              simp only [DH', Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
                Matrix.conjTranspose_apply, smul_eq_mul, star_sub, hDsym]
              push_cast; ring
            have hn : ‖(DH' - D) ℓ ℓ'‖ ≤ (M : ℝ)⁻¹ * ε := by
              rw [hent, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              have hstar_le : ‖star (D' ℓ' ℓ - D ℓ' ℓ)‖ ≤ (M : ℝ)⁻¹ * ε := by
                rw [norm_star]; exact hDD' ℓ' ℓ
              have htri := (norm_add_le _ _).trans (add_le_add (hDD' ℓ ℓ') hstar_le)
              linarith
            nlinarith [norm_nonneg ((DH' - D) ℓ ℓ'), show (0 : ℝ) ≤ (M : ℝ)⁻¹ * ε by positivity]
        _ = ε ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hMpos.ne']
    rw [frobNorm, ← Real.sqrt_sq hε0]; exact Real.sqrt_le_sqrt hsq
  have hop_diff : opNormM (hDH'.cfc (phiRamp lam r0) - hD.cfc (phiRamp lam r0)) ≤ Lϕ * ε := by
    have hLϕ0 : 0 ≤ Lϕ := by dsimp only [Lϕ]; positivity
    have h1 := frobSq_cfc_sub_le hDH' hD hLϕ0 (phiRamp_lip hr0 hlo)
    have hfrob : frobNorm (hDH'.cfc (phiRamp lam r0) - hD.cfc (phiRamp lam r0)) ≤ Lϕ * frobNorm (DH' - D) := by
      rw [frobNorm, frobNorm, ← Real.sqrt_sq hLϕ0, ← Real.sqrt_mul (sq_nonneg Lϕ)]
      exact Real.sqrt_le_sqrt h1
    exact (opNormM_le_frobNorm _).trans (hfrob.trans (mul_le_mul_of_nonneg_left hfrob_D hLϕ0))
  have hop_D' : opNormM (hDH'.cfc (phiRamp lam r0)) ≤ Mϕ := by
    apply opNormM_cfc_le hDH' (phiRamp lam r0) (by dsimp only [Mϕ]; positivity)
    intro k
    unfold phiRamp
    split_ifs with h
    · rw [abs_zero]; dsimp only [Mϕ]; positivity
    · push Not at h
      have hcb := chiRamp_bounds lam hr0 (hDH'.eigenvalues k)
      rw [abs_of_nonneg (div_nonneg hcb.1 (sq_nonneg _))]
      simpa [Mϕ, one_div] using (div_le_div_of_nonneg_right hcb.2 (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hlo) (by nlinarith))
  have hop_D : opNormM (hD.cfc (phiRamp lam r0)) ≤ Mϕ := by
    apply opNormM_cfc_le hD (phiRamp lam r0) (by dsimp only [Mϕ]; positivity)
    intro k
    unfold phiRamp
    split_ifs with h
    · rw [abs_zero]; dsimp only [Mϕ]; positivity
    · push Not at h
      have hcb := chiRamp_bounds lam hr0 (hD.eigenvalues k)
      rw [abs_of_nonneg (div_nonneg hcb.1 (sq_nonneg _))]
      simpa [Mϕ, one_div] using (div_le_div_of_nonneg_right hcb.2 (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hlo) (by nlinarith))
  let ΦD := hD.cfc (phiRamp lam r0)
  let ΦD' := hDH'.cfc (phiRamp lam r0)
  have htele : star ai' ⬝ᵥ (ΦD' *ᵥ aj') - star ai ⬝ᵥ (ΦD *ᵥ aj) =
      star ai' ⬝ᵥ (ΦD' *ᵥ (aj' - aj)) +
      star (ai' - ai) ⬝ᵥ (ΦD' *ᵥ aj) +
      star ai ⬝ᵥ ((ΦD' - ΦD) *ᵥ aj) := by
    simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, star_sub, dotProduct_sub, sub_dotProduct]
    ring
  rw [htele]
  have ht1 : ‖star ai' ⬝ᵥ (ΦD' *ᵥ (aj' - aj))‖ ≤ (1 + ε) * Mϕ * ε :=
    (norm_star_dotProduct_mulVec_le _ _ _).trans (mul_le_mul (mul_le_mul hni' hop_D' (opNormM_nonneg _) (by linarith))
      hndj (norm_nonneg _) (mul_nonneg (by linarith) (by dsimp only [Mϕ]; positivity)))
  have ht2 : ‖star (ai' - ai) ⬝ᵥ (ΦD' *ᵥ aj)‖ ≤ ε * Mϕ * 1 :=
    (norm_star_dotProduct_mulVec_le _ _ _).trans (mul_le_mul (mul_le_mul hndi hop_D' (opNormM_nonneg _) hε0)
      hnj (norm_nonneg _) (mul_nonneg hε0 (by dsimp only [Mϕ]; positivity)))
  have ht3 : ‖star ai ⬝ᵥ ((ΦD' - ΦD) *ᵥ aj)‖ ≤ 1 * (Lϕ * ε) * 1 :=
    (norm_star_dotProduct_mulVec_le _ _ _).trans (mul_le_mul (mul_le_mul hni hop_diff (opNormM_nonneg _) zero_le_one)
      hnj (norm_nonneg _) (mul_nonneg zero_le_one (by dsimp only [Lϕ]; positivity)))
  calc ‖star ai' ⬝ᵥ (ΦD' *ᵥ (aj' - aj)) + star (ai' - ai) ⬝ᵥ (ΦD' *ᵥ aj) +
          star ai ⬝ᵥ ((ΦD' - ΦD) *ᵥ aj)‖
      ≤ ‖star ai' ⬝ᵥ (ΦD' *ᵥ (aj' - aj))‖ + ‖star (ai' - ai) ⬝ᵥ (ΦD' *ᵥ aj)‖ +
        ‖star ai ⬝ᵥ ((ΦD' - ΦD) *ᵥ aj)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (1 + ε) * Mϕ * ε + ε * Mϕ * 1 + 1 * (Lϕ * ε) * 1 := by linarith
    _ = (Lϕ + Mϕ * (2 + ε)) * ε := by ring

/-! #### 4.5 Deterministic Pivoted Gram-Schmidt and Lipschitz Stability -/

/-- Gram inner product `⟨u, e_j⟩_G = ∑ a, star (u a) * G a j`. -/
private def gsInner {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (u : Fin J → ℂ) (j : Fin J) : ℂ :=
  ∑ a : Fin J, star (u a) * G a j

/-- Residual squared norm of column `j` after `s` orthogonalization steps. -/
private noncomputable def gsResidVal {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ)
    (α : ℕ → Fin J → ℂ) (s : ℕ) (j : Fin J) : ℝ :=
  (G j j).re - ∑ t ∈ Finset.range s, ‖gsInner G (α t) j‖ ^ 2

/-- First index `j : Fin J` with `τ s < gsResidVal G α s j`, or `none`. -/
private noncomputable def gsPickPivot {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ)
    (α : ℕ → Fin J → ℂ) (τ : ℕ → ℝ) (s : ℕ) : Option (Fin J) :=
  (List.finRange J).find? (fun j => @decide (τ s < gsResidVal G α s j) (Classical.propDecidable _))

/-- Run `k` steps of pivoted Gram-Schmidt on Gram matrix `G` with thresholds `τ`. -/
private noncomputable def gsRun {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) :
    ℕ → (ℕ → Fin J → ℂ)
  | 0 => fun _ _ => 0
  | k + 1 =>
    let α := gsRun G τ k
    match gsPickPivot G α τ k with
    | none => α
    | some j0 =>
      let invNorm : ℂ := ((Real.sqrt (gsResidVal G α k j0))⁻¹ : ℝ)
      let vec : Fin J → ℂ := fun m =>
        invNorm * ((if m = j0 then (1 : ℂ) else 0) -
          ∑ t ∈ Finset.range k, gsInner G (α t) j0 * α t m)
      fun s => if s = k then vec else α s

/-- The `s`-th coefficient vector produced by pivoted Gram-Schmidt. -/
private noncomputable def gsCoeff {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) (s : ℕ) :
    Fin J → ℂ :=
  gsRun G τ (s + 1) s

/-- The pivot selected at step `s`. -/
private noncomputable def gsPivot {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) (s : ℕ) :
    Option (Fin J) :=
  gsPickPivot G (gsRun G τ s) τ s

/-- The residual squared norm of column `j` at step `s`. -/
private noncomputable def gsResid {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) (s : ℕ)
    (j : Fin J) : ℝ :=
  gsResidVal G (gsRun G τ s) s j

@[category API, AMS 5 11]
private lemma gsRun_eq_of_ge {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    {k s : ℕ} (h : k ≤ s) : gsRun G τ k s = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gsRun]
    have hne : s ≠ k := by omega
    cases gsPickPivot G (gsRun G τ k) τ k with
    | none => exact ih (by omega)
    | some j0 => simp [hne, ih (by omega)]

@[category API, AMS 5 11]
private lemma gsRun_step_of_lt {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    {k t : ℕ} (ht : t < k) : gsRun G τ (k + 1) t = gsRun G τ k t := by
  simp only [gsRun]
  have hne : t ≠ k := by omega
  cases gsPickPivot G (gsRun G τ k) τ k with
  | none => rfl
  | some j0 => simp [hne]

@[category API, AMS 5 11]
private lemma gsRun_eq_gsCoeff_of_lt {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    {k s : ℕ} (hs : s < k) : gsRun G τ k s = gsCoeff G τ s := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · rw [gsRun_step_of_lt G τ hlt, ih hlt]
    · subst heq; rfl

@[category API, AMS 5 11]
private lemma gsResid_eq_gsResidVal_gsCoeff {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    (s : ℕ) (j : Fin J) :
    gsResid G τ s j = gsResidVal G (gsCoeff G τ) s j := by
  unfold gsResid gsResidVal
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [gsRun_eq_gsCoeff_of_lt G τ (Finset.mem_range.mp ht)]

@[category API, AMS 5 11]
private lemma gsCoeff_eq_none {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) {s : ℕ}
    (h : gsPivot G τ s = none) : gsCoeff G τ s = 0 := by
  unfold gsCoeff gsRun
  dsimp only
  unfold gsPivot at h
  rw [h]
  exact gsRun_eq_of_ge G τ le_rfl

@[category API, AMS 5 11]
private lemma gsCoeff_eq_some {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) {s : ℕ}
    {j0 : Fin J} (h : gsPivot G τ s = some j0) :
    gsCoeff G τ s = fun m =>
      (((Real.sqrt (gsResid G τ s j0))⁻¹ : ℝ) : ℂ) *
        ((if m = j0 then (1 : ℂ) else 0) -
          ∑ t ∈ Finset.range s, gsInner G (gsCoeff G τ t) j0 * gsCoeff G τ t m) := by
  conv_lhs =>
    unfold gsCoeff gsRun
    dsimp only
    rw [show gsPickPivot G (gsRun G τ s) τ s = some j0 from h]
  ext m
  simp only [↓reduceIte]
  congr 2
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [gsRun_eq_gsCoeff_of_lt G τ (Finset.mem_range.mp ht)]

@[category API, AMS 5 11]
private lemma gsPivot_eq_some_gt {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    {s : ℕ} {j0 : Fin J} (h : gsPivot G τ s = some j0) :
    τ s < gsResid G τ s j0 := by
  have h1 := List.find?_some h
  exact of_decide_eq_true h1

@[category API, AMS 5 11]
private lemma gsPivot_eq_none_le {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    {s : ℕ} (h : gsPivot G τ s = none) (j : Fin J) :
    gsResid G τ s j ≤ τ s := by
  have h1 := List.find?_eq_none.mp h j (List.mem_finRange j)
  have h2 : ¬ (τ s < gsResid G τ s j) := by
    intro hlt
    exact h1 (decide_eq_true hlt)
  linarith

@[category API, AMS 5 11]
private lemma gsPivot_congr {J : ℕ} (G G' : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) (s : ℕ)
    (h : ∀ j : Fin J, τ s < gsResid G' τ s j ↔ τ s < gsResid G τ s j) :
    gsPivot G' τ s = gsPivot G τ s := by
  unfold gsPivot gsPickPivot
  congr 1; funext j
  change decide (τ s < gsResid G' τ s j) = decide (τ s < gsResid G τ s j)
  by_cases hj : τ s < gsResid G τ s j
  · have hj' : τ s < gsResid G' τ s j := (h j).mpr hj
    rw [decide_eq_true hj, decide_eq_true hj']
  · have hj' : ¬ (τ s < gsResid G' τ s j) := fun h' => hj ((h j).mp h')
    rw [decide_eq_false hj, decide_eq_false hj']

/-- Helper: `|1/√x - 1/√y| ≤ 16 * |x - y|` for `x, y ≥ 1/8`. -/
@[category API, AMS 5 11]
private lemma abs_inv_sqrt_sub_le {x y : ℝ} (hx : 1 / 8 ≤ x) (hy : 1 / 8 ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ 16 * |x - y| := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hden_pos : 0 < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by positivity
  have hid : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ =
      (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    have hsq : Real.sqrt y ^ 2 - Real.sqrt x ^ 2 = y - x := by
      rw [Real.sq_sqrt hy0.le, Real.sq_sqrt hx0.le]
    have hfac : (Real.sqrt y - Real.sqrt x) * (Real.sqrt x + Real.sqrt y) = y - x := by
      nlinarith
    field_simp [hsx.ne', hsy.ne', (show Real.sqrt x + Real.sqrt y ≠ 0 by positivity)]
    linarith
  rw [hid, abs_div, abs_sub_comm y x, abs_of_pos hden_pos]
  have hsx_lo : 1 / 4 ≤ Real.sqrt x := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsy_lo : 1 / 4 ≤ Real.sqrt y := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hden_lo : 1 / 16 ≤ Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by
    have h1 : 1 / 8 ≤ Real.sqrt x * Real.sqrt y := by
      have : Real.sqrt (1 / 8) * Real.sqrt (1 / 8) ≤ Real.sqrt x * Real.sqrt y :=
        mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (by norm_num)] at this
      exact this
    have h2 : 1 / 2 ≤ Real.sqrt x + Real.sqrt y := by linarith
    nlinarith
  calc |x - y| / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))
      ≤ |x - y| / (1 / 16) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden_lo
    _ = 16 * |x - y| := by ring

/-- Exact orthonormality and completeness of pivoted Gram-Schmidt when the sampled columns
approximate an orthogonal projection `P` of rank `m ≤ r` within Frobenius distance `1/2`. -/
@[category API, AMS 5 11]
private lemma pivotedGS_orthonormal {H : Type*} [Fintype H] [DecidableEq H]
    {J r m : ℕ} (hJ : 0 < J) (hm_le : m ≤ r)
    (P : Matrix H H ℂ) (hP_herm : P.IsHermitian) (hP_idem : P * P = P)
    (hP_tr : P.trace = (m : ℂ))
    (c : Fin J → H → ℂ) (hc_ran : ∀ j, P *ᵥ c j = c j)
    (hframe : frobNorm (((J : ℝ)⁻¹ : ℂ) • (∑ j : Fin J, Matrix.vecMulVec (c j) (star (c j))) - P) ≤ 1 / 2)
    (τ : ℕ → ℝ) (hτ_lo : ∀ s < r, 1 / 8 ≤ τ s) (hτ_hi : ∀ s < r, τ s ≤ 1 / 4) :
    let G : Matrix (Fin J) (Fin J) ℂ := fun a b => star (c a) ⬝ᵥ c b
    let e : ℕ → H → ℂ := fun s => ∑ a : Fin J, gsCoeff G τ s a • c a
    (∀ s < r, (gsPivot G τ s).isSome ↔ s < m) ∧
    (∀ s < m, star (e s) ⬝ᵥ e s = 1) ∧
    (∀ s < r, m ≤ s → e s = 0) ∧
    (∀ s < r, ∀ t < r, s ≠ t → star (e s) ⬝ᵥ e t = 0) ∧
    (∀ s < r, P *ᵥ e s = e s) ∧
    (∑ s ∈ Finset.range m, Matrix.vecMulVec (e s) (star (e s)) = P) := by
  intro G e
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have he_ran : ∀ s : ℕ, P *ᵥ e s = e s := by
    intro s; dsimp only [e]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_smul, hc_ran a]
  have hgsInner_eq : ∀ (u : Fin J → ℂ) (j : Fin J),
      gsInner G u j = star (∑ a : Fin J, u a • c a) ⬝ᵥ c j := by
    intro u j
    unfold gsInner
    simp only [G, dotProduct, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  -- Helper: given `k ≤ r` such that for `t < k`, `e t` are orthonormal if `t < m` and `0` if `m ≤ t`,
  -- compute `gsResid G τ k j = ∑ x, ‖w_j x‖^2` and show `Q = P - ∑_{t < min k m} e_t e_tᴴ` satisfies
  -- `w_j = Q *ᵥ c j`.
  have hstep_ind : ∀ k ≤ r,
      (∀ s < k, (gsPivot G τ s).isSome ↔ s < m) ∧
      (∀ s < k, s < m → star (e s) ⬝ᵥ e s = 1) ∧
      (∀ s < k, m ≤ s → e s = 0) ∧
      (∀ s < k, ∀ t < k, s ≠ t → star (e s) ⬝ᵥ e t = 0) := by
    intro k hk_le
    induction k with
    | zero => exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨hpiv_lt, hnorm_lt, hzero_lt, horth_lt⟩ := ih (by omega)
      -- Define orthogonal projection onto orthogonal complement of `e 0, ..., e (k-1)` inside `Ran P`.
      let Q : Matrix H H ℂ := P - ∑ t ∈ Finset.range k, Matrix.vecMulVec (e t) (star (e t))
      have he_ip : ∀ s < k, ∀ t < k,
          star (e s) ⬝ᵥ e t = if s = t then (if s < m then (1 : ℂ) else 0) else 0 := by
        intro s hs t ht
        by_cases hst : s = t
        · subst hst; rw [if_pos rfl]
          by_cases hsm : s < m
          · rw [if_pos hsm]; exact hnorm_lt s hs hsm
          · rw [if_neg hsm, hzero_lt s hs (by omega)]; simp
        · rw [if_neg hst]; exact horth_lt s hs t ht hst
      have hQ_mulVec_c : ∀ j : Fin J, Q *ᵥ c j =
          c j - ∑ t ∈ Finset.range k, (star (e t) ⬝ᵥ c j) • e t := by
        intro j; ext x
        simp only [Q, Matrix.sub_mulVec, hc_ran j, Matrix.sum_mulVec, Pi.sub_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc]
        rw [← Finset.mul_sum]; ring
      have hQ_herm : Q.IsHermitian := by
        unfold Q Matrix.IsHermitian
        rw [Matrix.conjTranspose_sub, hP_herm.eq, Matrix.conjTranspose_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      have hQ_idem : Q * Q = Q := by
        have hP_e : ∀ t ∈ Finset.range k,
            P * Matrix.vecMulVec (e t) (star (e t)) = Matrix.vecMulVec (e t) (star (e t)) := by
          intro t _; ext a b
          rw [Matrix.mul_apply]
          simp only [Matrix.vecMulVec_apply, Pi.star_apply, ← mul_assoc, ← Finset.sum_mul]
          have := congr_fun (he_ran t) a
          simp only [Matrix.mulVec, dotProduct] at this
          exact congr_arg (· * star (e t b)) this
        have he_P : ∀ t ∈ Finset.range k,
            Matrix.vecMulVec (e t) (star (e t)) * P = Matrix.vecMulVec (e t) (star (e t)) := by
          intro t ht
          have h1 := congr_arg Matrix.conjTranspose (hP_e t ht)
          have hsym : ∀ v : H → ℂ, (Matrix.vecMulVec v (star v))ᴴ = Matrix.vecMulVec v (star v) := by
            intro v; ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
          rw [Matrix.conjTranspose_mul, hP_herm.eq, hsym] at h1
          exact h1
        have hee : ∀ s ∈ Finset.range k, ∀ t ∈ Finset.range k,
            Matrix.vecMulVec (e s) (star (e s)) * Matrix.vecMulVec (e t) (star (e t)) =
            if s = t then Matrix.vecMulVec (e s) (star (e s)) else 0 := by
          intro s hs t ht; ext a b
          rw [Matrix.mul_apply]
          have hmul : ∑ x : H, Matrix.vecMulVec (e s) (star (e s)) a x *
              Matrix.vecMulVec (e t) (star (e t)) x b =
              e s a * (star (e s) ⬝ᵥ e t) * star (e t b) := by
            simp only [Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_; ring
          rw [hmul, he_ip s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht)]
          split_ifs with hst hsm
          · subst hst; simp [Matrix.vecMulVec_apply]
          · subst hst; simp [hzero_lt s (Finset.mem_range.mp hs) (by omega)]
          · simp
        unfold Q
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP_idem,
          Matrix.mul_sum, Matrix.sum_mul, Finset.sum_congr rfl hP_e, Finset.sum_congr rfl he_P]
        have hsum_sq : (∑ s ∈ Finset.range k, Matrix.vecMulVec (e s) (star (e s))) *
            (∑ t ∈ Finset.range k, Matrix.vecMulVec (e t) (star (e t))) =
            ∑ s ∈ Finset.range k, Matrix.vecMulVec (e s) (star (e s)) := by
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Matrix.mul_sum, Finset.sum_congr rfl (fun t ht => hee s hs t ht)]
          simp [hs]
        rw [hsum_sq]; abel
      have hQ_P : Q * P = Q := by
        unfold Q
        rw [Matrix.sub_mul, hP_idem, Matrix.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have h1 : P * Matrix.vecMulVec (e t) (star (e t)) = Matrix.vecMulVec (e t) (star (e t)) := by
          ext a b; rw [Matrix.mul_apply]
          simp only [Matrix.vecMulVec_apply, Pi.star_apply, ← mul_assoc, ← Finset.sum_mul]
          have := congr_fun (he_ran t) a
          simp only [Matrix.mulVec, dotProduct] at this
          exact congr_arg (· * star (e t b)) this
        have h2 := congr_arg Matrix.conjTranspose h1
        have hsym : ∀ v : H → ℂ, (Matrix.vecMulVec v (star v))ᴴ = Matrix.vecMulVec v (star v) := by
          intro v; ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
        rw [Matrix.conjTranspose_mul, hP_herm.eq, hsym] at h2
        exact h2
      have hQ_tr : Q.trace = ((m - min k m : ℕ) : ℂ) := by
        unfold Q
        rw [Matrix.trace_sub, hP_tr, Matrix.trace_sum]
        have htr_e : ∀ t ∈ Finset.range k, (Matrix.vecMulVec (e t) (star (e t))).trace =
            if t < m then (1 : ℂ) else 0 := by
          intro t ht
          have h1 : (Matrix.vecMulVec (e t) (star (e t))).trace = star (e t) ⬝ᵥ e t := by
            simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]
          rw [h1]
          by_cases htm : t < m
          · rw [if_pos htm]; exact hnorm_lt t (Finset.mem_range.mp ht) htm
          · rw [if_neg htm, hzero_lt t (Finset.mem_range.mp ht) (by omega)]; simp
        rw [Finset.sum_congr rfl htr_e]
        have hcnt : ∑ t ∈ Finset.range k, (if t < m then (1 : ℂ) else 0) = ((min k m : ℕ) : ℂ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hfilt : (Finset.range k).filter (fun t => t < m) = Finset.range (min k m) := by
            ext t; simp
          rw [hfilt, Finset.card_range]
        rw [hcnt, Nat.cast_sub (Nat.min_le_right k m)]
      -- Show `gsResid G τ k j = ∑ x, ‖(Q *ᵥ c j) x‖^2`.
      have hresid_eq : ∀ j : Fin J, gsResid G τ k j = ∑ x : H, ‖(Q *ᵥ c j) x‖ ^ 2 := by
        intro j
        rw [gsResid_eq_gsResidVal_gsCoeff]
        have hnorm_sq : (∑ x : H, ‖(Q *ᵥ c j) x‖ ^ 2 : ℝ) = (star (Q *ᵥ c j) ⬝ᵥ (Q *ᵥ c j)).re := by
          rw [dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
        rw [hnorm_sq]
        have hquad : star (Q *ᵥ c j) ⬝ᵥ (Q *ᵥ c j) =
            star (c j) ⬝ᵥ c j - ∑ t ∈ Finset.range k, ((‖star (e t) ⬝ᵥ c j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Matrix.star_mulVec, hQ_herm.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            hQ_idem, hQ_mulVec_c j, dotProduct_sub, dotProduct_sum]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [dotProduct_smul, smul_eq_mul]
          have hconj : star (c j) ⬝ᵥ e t = star (star (e t) ⬝ᵥ c j) := by
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
          rw [hconj, mul_star_self_eq_norm_sq]
        rw [hquad, Complex.sub_re, Complex.re_sum]
        unfold gsResidVal
        simp only [G, Complex.ofReal_re]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hgsInner_eq]
      -- Now split on `k < m` vs `m ≤ k`.
      by_cases hkm : k < m
      · -- Case `k < m`: average of `gsResid G τ k j` is `≥ 1/2 > τ k`, so `gsPivot G τ k = some j0`.
        have htr_ge : (1 : ℝ) ≤ ((m - min k m : ℕ) : ℝ) := by
          have : 1 ≤ m - min k m := by omega
          exact_mod_cast this
        have hfrobQ : frobNorm Q = Real.sqrt ((m - min k m : ℕ) : ℝ) := by
          rw [frobNorm, frobSq_eq_trace_re, hQ_herm.eq, hQ_idem, hQ_tr, Complex.natCast_re]
        let S : Matrix H H ℂ := ((J : ℝ)⁻¹ : ℂ) • ∑ j : Fin J, Matrix.vecMulVec (c j) (star (c j))
        have havg_resid : (J : ℝ)⁻¹ * ∑ j : Fin J, gsResid G τ k j = (Q * S).trace.re := by
          simp_rw [hresid_eq]
          have hpt : ∀ j : Fin J, ∑ x : H, ‖(Q *ᵥ c j) x‖ ^ 2 =
              (Q * Matrix.vecMulVec (c j) (star (c j))).trace.re := by
            intro j
            have h1 : (Q * Matrix.vecMulVec (c j) (star (c j))).trace =
                star (c j) ⬝ᵥ (Q *ᵥ c j) := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
                Pi.star_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              ring
            have h2 : star (c j) ⬝ᵥ (Q *ᵥ c j) = star (Q *ᵥ c j) ⬝ᵥ (Q *ᵥ c j) := by
              rw [Matrix.star_mulVec, hQ_herm.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                hQ_idem]
            rw [h1, h2, dotProduct, Complex.re_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
          simp_rw [hpt]
          simp only [S, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
            Matrix.trace_sum]
          rw [show ((J : ℝ)⁻¹ : ℂ) = (((J : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
            Complex.re_sum]
        have htr_lower : (1 / 2 : ℝ) ≤ (Q * S).trace.re := by
          have hsplit : (Q * S).trace.re = Q.trace.re + (Q * (S - P)).trace.re := by
            have : Q * S = Q + Q * (S - P) := by rw [Matrix.mul_sub, hQ_P]; abel
            rw [this, Matrix.trace_add, Complex.add_re]
          rw [hsplit, hQ_tr, Complex.natCast_re]
          have hcs : |(Q * (S - P)).trace.re| ≤ frobNorm Q * frobNorm (S - P) := by
            have h1 : (Q * (S - P)).trace = (Qᴴ * (S - P)).trace := by rw [hQ_herm.eq]
            rw [h1]
            exact (Complex.abs_re_le_norm _).trans (norm_trace_mul_le_frobNorm Q (S - P))
          have hbound : |(Q * (S - P)).trace.re| ≤ (1 / 2 : ℝ) * ((m - min k m : ℕ) : ℝ) := by
            have hsq_le : Real.sqrt ((m - min k m : ℕ) : ℝ) ≤ ((m - min k m : ℕ) : ℝ) := by
              have hnn : (0 : ℝ) ≤ ((m - min k m : ℕ) : ℝ) := Nat.cast_nonneg _
              conv_rhs => rw [← Real.sqrt_sq hnn]
              exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) (m - min k m))
            calc |(Q * (S - P)).trace.re| ≤ frobNorm Q * frobNorm (S - P) := hcs
              _ ≤ frobNorm Q * (1 / 2) := mul_le_mul_of_nonneg_left hframe (frobNorm_nonneg _)
              _ = (1 / 2) * Real.sqrt ((m - min k m : ℕ) : ℝ) := by rw [hfrobQ]; ring
              _ ≤ (1 / 2) * ((m - min k m : ℕ) : ℝ) := by linarith
          linarith [(abs_le.mp hbound).1]
        have hex : ∃ j : Fin J, τ k < gsResid G τ k j := by
          by_contra hno; push Not at hno
          have hsum_le : ∑ j : Fin J, gsResid G τ k j ≤ (J : ℝ) * τ k := by
            calc ∑ j : Fin J, gsResid G τ k j ≤ ∑ _j : Fin J, τ k := Finset.sum_le_sum fun j _ => hno j
              _ = (J : ℝ) * τ k := by simp
          have havg_le : (J : ℝ)⁻¹ * ∑ j : Fin J, gsResid G τ k j ≤ τ k := by
            calc (J : ℝ)⁻¹ * ∑ j : Fin J, gsResid G τ k j
                ≤ (J : ℝ)⁻¹ * ((J : ℝ) * τ k) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = τ k := by field_simp [hJpos.ne']
          have hτk := hτ_hi k (by omega)
          linarith
        have hpiv_some : (gsPivot G τ k).isSome := by
          cases hp : gsPivot G τ k with
          | some j0 => rfl
          | none =>
            obtain ⟨j, hj⟩ := hex
            exact absurd (gsPivot_eq_none_le G τ hp j) (not_le.mpr hj)
        obtain ⟨j0, hj0⟩ := Option.isSome_iff_exists.mp hpiv_some
        have hpos_res : 0 < gsResid G τ k j0 := lt_of_lt_of_le (by linarith [hτ_lo k (by omega)])
          (gsPivot_eq_some_gt G τ hj0).le
        -- Show `e k = ((Real.sqrt (gsResid G τ k j0))⁻¹ : ℂ) • (Q *ᵥ c j0)`.
        have hek_eq : e k = (((Real.sqrt (gsResid G τ k j0))⁻¹ : ℝ) : ℂ) • (Q *ᵥ c j0) := by
          dsimp only [e]
          rw [gsCoeff_eq_some G τ hj0, hQ_mulVec_c j0]
          ext x
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_assoc]
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_eq_single j0]
            · simp
            · intro a _ ha; simp [ha]
            · intro hm; exact absurd (Finset.mem_univ j0) hm
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hgsInner_eq]
            simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_; ring
        have hek_norm : star (e k) ⬝ᵥ e k = 1 := by
          rw [hek_eq, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hqq : star (Q *ᵥ c j0) ⬝ᵥ (Q *ᵥ c j0) = ((gsResid G τ k j0 : ℝ) : ℂ) := by
            rw [hresid_eq j0, dotProduct, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq]
          rw [hqq]
          have hreal : (Real.sqrt (gsResid G τ k j0))⁻¹ * ((Real.sqrt (gsResid G τ k j0))⁻¹ *
              gsResid G τ k j0) = 1 := by
            rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos_res.le, inv_mul_cancel₀ hpos_res.ne']
          exact_mod_cast hreal
        have hek_orth : ∀ t < k, star (e t) ⬝ᵥ e k = 0 := by
          intro t ht
          rw [hek_eq, dotProduct_smul, smul_eq_mul]
          have hQt : star (e t) ⬝ᵥ (Q *ᵥ c j0) = 0 := by
            rw [hQ_mulVec_c j0, dotProduct_sub, dotProduct_sum]
            have hsum : ∑ s ∈ Finset.range k, star (e t) ⬝ᵥ ((star (e s) ⬝ᵥ c j0) • e s) =
                star (e t) ⬝ᵥ c j0 := by
              rw [Finset.sum_eq_single t]
              · rw [dotProduct_smul, smul_eq_mul, hnorm_lt t ht (by omega), mul_one]
              · intro s hs hst
                rw [dotProduct_smul, smul_eq_mul, horth_lt t ht s (Finset.mem_range.mp hs) (Ne.symm hst), mul_zero]
              · intro hm; exact absurd (Finset.mem_range.mpr ht) hm
            rw [hsum, sub_self]
          rw [hQt, mul_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hpiv_lt s hlt
          · subst heq; exact ⟨fun _ => hkm, fun _ => hpiv_some⟩
        · intro s hs hsm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hnorm_lt s hlt hsm
          · subst heq; exact hek_norm
        · intro s hs hsm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hzero_lt s hlt hsm
          · omega
        · intro s hs t ht hst
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hslt | hseq
          · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htlt | hteq
            · exact horth_lt s hslt t htlt hst
            · subst hteq; exact hek_orth s hslt
          · subst s
            have htlt : t < k := by omega
            have hconj : star (e k) ⬝ᵥ e t = star (star (e t) ⬝ᵥ e k) := by
              simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
            rw [hconj, hek_orth t htlt, star_zero]
      · -- Case `m ≤ k`: `Q` has trace `0`, so `Q = 0`, `gsResid G τ k j = 0 < τ k`, `gsPivot = none`.
        have hQ_zero : Q = 0 := by
          have hf0 : frobSq Q = 0 := by
            rw [frobSq_eq_trace_re, hQ_herm.eq, hQ_idem, hQ_tr]
            have : m - min k m = 0 := by omega
            simp [this]
          exact (frobSq_eq_zero_iff Q).mp hf0
        have hpiv_none : gsPivot G τ k = none := by
          cases hp : gsPivot G τ k with
          | none => rfl
          | some j0 =>
            have hgt := gsPivot_eq_some_gt G τ hp
            have h0 : gsResid G τ k j0 = 0 := by rw [hresid_eq j0, hQ_zero]; simp
            have hτ := hτ_lo k (by omega)
            linarith
        have hek_zero : e k = 0 := by
          dsimp only [e]; rw [gsCoeff_eq_none G τ hpiv_none]; simp
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hpiv_lt s hlt
          · subst heq; simp [hpiv_none, hkm]
        · intro s hs hsm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hnorm_lt s hlt hsm
          · omega
        · intro s hs hsm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hzero_lt s hlt hsm
          · subst heq; exact hek_zero
        · intro s hs t ht hst
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hslt | hseq
          · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htlt | hteq
            · exact horth_lt s hslt t htlt hst
            · subst hteq; simp [hek_zero]
          · subst hseq; simp [hek_zero]
  obtain ⟨hpiv, hnorm, hzero, horth⟩ := hstep_ind r le_rfl
  refine ⟨hpiv, fun s hs => hnorm s (lt_of_lt_of_le hs hm_le) hs, hzero, horth,
    fun s _ => he_ran s, ?_⟩
  -- Finally, `Q_m = P - ∑_{s < m} e_s e_sᴴ` is Hermitian idempotent of trace `0`, hence `0`.
  let Qm : Matrix H H ℂ := P - ∑ s ∈ Finset.range m, Matrix.vecMulVec (e s) (star (e s))
  have hQm_herm : Qm.IsHermitian := by
    unfold Qm Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, hP_herm.eq, Matrix.conjTranspose_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ => ?_
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hQm_idem : Qm * Qm = Qm := by
    have hP_e : ∀ t ∈ Finset.range m,
        P * Matrix.vecMulVec (e t) (star (e t)) = Matrix.vecMulVec (e t) (star (e t)) := by
      intro t _; ext a b; rw [Matrix.mul_apply]
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, ← mul_assoc, ← Finset.sum_mul]
      have := congr_fun (he_ran t) a
      simp only [Matrix.mulVec, dotProduct] at this
      exact congr_arg (· * star (e t b)) this
    have he_P : ∀ t ∈ Finset.range m,
        Matrix.vecMulVec (e t) (star (e t)) * P = Matrix.vecMulVec (e t) (star (e t)) := by
      intro t ht
      have h1 := congr_arg Matrix.conjTranspose (hP_e t ht)
      have hsym : ∀ v : H → ℂ, (Matrix.vecMulVec v (star v))ᴴ = Matrix.vecMulVec v (star v) := by
        intro v; ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      rw [Matrix.conjTranspose_mul, hP_herm.eq, hsym] at h1
      exact h1
    have hee : ∀ s ∈ Finset.range m, ∀ t ∈ Finset.range m,
        Matrix.vecMulVec (e s) (star (e s)) * Matrix.vecMulVec (e t) (star (e t)) =
        if s = t then Matrix.vecMulVec (e s) (star (e s)) else 0 := by
      intro s hs t ht; ext a b; rw [Matrix.mul_apply]
      have hmul : ∑ x : H, Matrix.vecMulVec (e s) (star (e s)) a x *
          Matrix.vecMulVec (e t) (star (e t)) x b =
          e s a * (star (e s) ⬝ᵥ e t) * star (e t b) := by
        simp only [Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_; ring
      rw [hmul]
      by_cases hst : s = t
      · subst hst; rw [if_pos rfl, hnorm s (lt_of_lt_of_le (Finset.mem_range.mp hs) hm_le) (Finset.mem_range.mp hs)]
        simp [Matrix.vecMulVec_apply]
      · rw [if_neg hst, horth s (lt_of_lt_of_le (Finset.mem_range.mp hs) hm_le)
          t (lt_of_lt_of_le (Finset.mem_range.mp ht) hm_le) hst]; simp
    unfold Qm
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP_idem,
      Matrix.mul_sum, Matrix.sum_mul, Finset.sum_congr rfl hP_e, Finset.sum_congr rfl he_P]
    have hsum_sq : (∑ s ∈ Finset.range m, Matrix.vecMulVec (e s) (star (e s))) *
        (∑ t ∈ Finset.range m, Matrix.vecMulVec (e t) (star (e t))) =
        ∑ s ∈ Finset.range m, Matrix.vecMulVec (e s) (star (e s)) := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Matrix.mul_sum, Finset.sum_congr rfl (fun t ht => hee s hs t ht)]
      simp [hs]
    rw [hsum_sq]; abel
  have hQm_tr : Qm.trace = 0 := by
    unfold Qm
    rw [Matrix.trace_sub, hP_tr, Matrix.trace_sum]
    have h1 : ∀ s ∈ Finset.range m, (Matrix.vecMulVec (e s) (star (e s))).trace = 1 := by
      intro s hs
      have : (Matrix.vecMulVec (e s) (star (e s))).trace = star (e s) ⬝ᵥ e s := by
        simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]
      rw [this]; exact hnorm s (lt_of_lt_of_le (Finset.mem_range.mp hs) hm_le) (Finset.mem_range.mp hs)
    rw [Finset.sum_congr rfl h1]; simp
  have hQm_zero : Qm = 0 := (frobSq_eq_zero_iff Qm).mp (by
    rw [frobSq_eq_trace_re, hQm_herm.eq, hQm_idem, hQm_tr]; simp)
  exact (sub_eq_zero.mp hQm_zero).symm

/-- Lipschitz stability and identical pivot selection for `r`-step pivoted Gram-Schmidt.
The constants `A, C, D > 0` depend only on `(B, J, r)`. -/
@[category API, AMS 5 11]
private lemma pivotedGS_lipschitz {B : ℝ} (hB : 1 ≤ B) (J r : ℕ) :
    ∃ (A C D : ℝ), 0 < A ∧ 0 < C ∧ 0 < D ∧
      ∀ (G G' : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) (η ε : ℝ),
        (∀ s < r, 1 / 8 ≤ τ s) →
        (∀ i j, ‖G i j‖ ≤ B) →
        0 ≤ ε → ε ≤ 1 →
        (∀ i j, ‖G' i j - G i j‖ ≤ ε) →
        0 < η → D * ε < η →
        (∀ s < r, ∀ j : Fin J, η ≤ |gsResid G τ s j - τ s|) →
        (∀ s < r, ∑ j : Fin J, ‖gsCoeff G τ s j‖ ≤ A) ∧
        (∀ s < r, gsPivot G' τ s = gsPivot G τ s) ∧
        (∀ s < r, ∑ j : Fin J, ‖gsCoeff G' τ s j - gsCoeff G τ s j‖ ≤ C * ε) := by
  induction r with
  | zero =>
    exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩⟩
  | succ k ih =>
    obtain ⟨Ak, Ck, Dk, hAk, hCk, hDk, hih⟩ := ih
    -- Explicit step constants depending only on `(B, k, Ak, Ck, Dk)`.
    let L_in : ℝ := Ak + Ck * (B + 1)
    let D_res : ℝ := 1 + (k : ℝ) * (2 * Ak * B + L_in) * L_in
    let D_next : ℝ := max Dk (2 * D_res)
    let M_β : ℝ := 1 + (k : ℝ) * Ak * B * Ak
    let A_next : ℝ := max Ak (4 * M_β)
    let L_β : ℝ := (k : ℝ) * (L_in * Ak + (Ak * B + L_in) * Ck)
    let C_step : ℝ := 4 * L_β + 16 * D_res * M_β
    let C_next : ℝ := max Ck C_step
    have hLin : 0 < L_in := by dsimp only [L_in]; positivity
    have hDres : 0 < D_res := by dsimp only [D_res]; positivity
    have hMβ : 0 < M_β := by dsimp only [M_β]; positivity
    refine ⟨A_next, C_next, D_next, lt_of_lt_of_le hAk (le_max_left _ _),
      lt_of_lt_of_le hCk (le_max_left _ _), lt_of_lt_of_le hDk (le_max_left _ _), ?_⟩
    intro G G' τ η ε hτ hGB hε0 hε1 hGG' hη hDε hgap
    have hDkε : Dk * ε < η := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0) hDε
    obtain ⟨hA_lt, hpiv_lt, hC_lt⟩ := hih G G' τ η ε
      (fun s hs => hτ s (by omega)) hGB hε0 hε1 hGG' hη hDkε (fun s hs => hgap s (by omega))
    have hG'B : ∀ i j, ‖G' i j‖ ≤ B + 1 := fun i j => by
      have : G' i j = G i j + (G' i j - G i j) := by ring
      rw [this]; exact (norm_add_le _ _).trans (by linarith [hGB i j, hGG' i j])
    -- Bound `gsInner` and its perturbation for `t < k`.
    have hin_bound : ∀ t < k, ∀ j : Fin J, ‖gsInner G (gsCoeff G τ t) j‖ ≤ Ak * B := by
      intro t ht j
      unfold gsInner
      calc ‖∑ a : Fin J, star (gsCoeff G τ t a) * G a j‖
          ≤ ∑ a : Fin J, ‖star (gsCoeff G τ t a) * G a j‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin J, ‖gsCoeff G τ t a‖ * B := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul, norm_star]
            exact mul_le_mul_of_nonneg_left (hGB a j) (norm_nonneg _)
        _ = (∑ a : Fin J, ‖gsCoeff G τ t a‖) * B := (Finset.sum_mul _ _ _).symm
        _ ≤ Ak * B := mul_le_mul_of_nonneg_right (hA_lt t ht) (by linarith)
    have hin_diff : ∀ t < k, ∀ j : Fin J,
        ‖gsInner G' (gsCoeff G' τ t) j - gsInner G (gsCoeff G τ t) j‖ ≤ L_in * ε := by
      intro t ht j
      unfold gsInner
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ a : Fin J, (star (gsCoeff G' τ t a) * G' a j - star (gsCoeff G τ t a) * G a j)‖
          ≤ ∑ a : Fin J, ‖star (gsCoeff G' τ t a) * G' a j - star (gsCoeff G τ t a) * G a j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a : Fin J, (‖gsCoeff G τ t a‖ * ε + ‖gsCoeff G' τ t a - gsCoeff G τ t a‖ * (B + 1)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have htel : star (gsCoeff G' τ t a) * G' a j - star (gsCoeff G τ t a) * G a j =
                star (gsCoeff G τ t a) * (G' a j - G a j) +
                star (gsCoeff G' τ t a - gsCoeff G τ t a) * G' a j := by
              rw [star_sub]; ring
            rw [htel]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left (hGG' a j) (norm_nonneg _)
            · rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left (hG'B a j) (norm_nonneg _)
        _ = (∑ a : Fin J, ‖gsCoeff G τ t a‖) * ε +
            (∑ a : Fin J, ‖gsCoeff G' τ t a - gsCoeff G τ t a‖) * (B + 1) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ Ak * ε + (Ck * ε) * (B + 1) :=
            add_le_add (mul_le_mul_of_nonneg_right (hA_lt t ht) hε0)
              (mul_le_mul_of_nonneg_right (hC_lt t ht) (by linarith))
        _ = L_in * ε := by dsimp only [L_in]; ring
    -- Bound residual perturbation at step `k`.
    have hres_diff : ∀ j : Fin J, |gsResid G' τ k j - gsResid G τ k j| ≤ D_res * ε := by
      intro j
      rw [gsResid_eq_gsResidVal_gsCoeff, gsResid_eq_gsResidVal_gsCoeff]
      unfold gsResidVal
      have hre : |(G' j j).re - (G j j).re| ≤ ε := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (hGG' j j)
      have hsum_diff : |∑ t ∈ Finset.range k, ‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 -
          ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j‖ ^ 2| ≤
          (k : ℝ) * (2 * Ak * B + L_in) * L_in * ε := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ t ∈ Finset.range k, (‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 - ‖gsInner G (gsCoeff G τ t) j‖ ^ 2)|
            ≤ ∑ t ∈ Finset.range k, |‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 - ‖gsInner G (gsCoeff G τ t) j‖ ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ Finset.range k, (2 * Ak * B + L_in) * (L_in * ε) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have htlt : t < k := Finset.mem_range.mp ht
              have ha := hin_bound t htlt j
              have hd := hin_diff t htlt j
              have hab : |‖gsInner G' (gsCoeff G' τ t) j‖ - ‖gsInner G (gsCoeff G τ t) j‖| ≤ L_in * ε :=
                (abs_norm_sub_norm_le _ _).trans hd
              have hsum_n : ‖gsInner G' (gsCoeff G' τ t) j‖ + ‖gsInner G (gsCoeff G τ t) j‖ ≤
                  2 * Ak * B + L_in := by
                have h1 : ‖gsInner G' (gsCoeff G' τ t) j‖ ≤ ‖gsInner G (gsCoeff G τ t) j‖ + L_in * ε := by
                  linarith [(abs_le.mp hab).2]
                have h2 : L_in * ε ≤ L_in := by nlinarith
                linarith
              have hfac : |‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 - ‖gsInner G (gsCoeff G τ t) j‖ ^ 2| =
                  (‖gsInner G' (gsCoeff G' τ t) j‖ + ‖gsInner G (gsCoeff G τ t) j‖) *
                  |‖gsInner G' (gsCoeff G' τ t) j‖ - ‖gsInner G (gsCoeff G τ t) j‖| := by
                rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
              rw [hfac]
              exact mul_le_mul hsum_n hab (abs_nonneg _) (by positivity)
          _ = (k : ℝ) * (2 * Ak * B + L_in) * L_in * ε := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hsplit : (G' j j).re - ∑ t ∈ Finset.range k, ‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 -
          ((G j j).re - ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j‖ ^ 2) =
          ((G' j j).re - (G j j).re) -
          (∑ t ∈ Finset.range k, ‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 -
            ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j‖ ^ 2) := by ring
      rw [hsplit]
      calc |((G' j j).re - (G j j).re) - (∑ t ∈ Finset.range k, ‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 -
              ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j‖ ^ 2)|
          ≤ |(G' j j).re - (G j j).re| + |∑ t ∈ Finset.range k, ‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 -
              ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j‖ ^ 2| := abs_sub _ _
        _ ≤ ε + (k : ℝ) * (2 * Ak * B + L_in) * L_in * ε := add_le_add hre hsum_diff
        _ = D_res * ε := by dsimp only [D_res]; ring
    -- Identical pivot selection at step `k`.
    have hpiv_k : gsPivot G' τ k = gsPivot G τ k := by
      apply gsPivot_congr
      intro j
      have hdiff_lt : |gsResid G' τ k j - gsResid G τ k j| < η := by
        have h2 : 2 * D_res * ε < η :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hε0) hDε
        linarith [hres_diff j, mul_nonneg hDres.le hε0]
      have hgj := hgap k (Nat.lt_succ_self k) j
      have hbd := abs_lt.mp hdiff_lt
      constructor
      · intro h'
        by_contra hle; push Not at hle
        rw [abs_of_nonpos (by linarith)] at hgj
        linarith
      · intro h
        rw [abs_of_pos (by linarith)] at hgj
        linarith
    -- Bound `∑ j, ‖gsCoeff G τ k j‖` and `∑ j, ‖gsCoeff G' τ k j - gsCoeff G τ k j‖`.
    have hAk_and_Ck : (∑ m : Fin J, ‖gsCoeff G τ k m‖ ≤ A_next) ∧
        (∑ m : Fin J, ‖gsCoeff G' τ k m - gsCoeff G τ k m‖ ≤ C_next * ε) := by
      cases hp : gsPivot G τ k with
      | none =>
        have hp' : gsPivot G' τ k = none := by rw [hpiv_k, hp]
        rw [gsCoeff_eq_none G τ hp, gsCoeff_eq_none G' τ hp']
        simp only [Pi.zero_apply, sub_self, norm_zero, Finset.sum_const_zero]
        exact ⟨le_trans hAk.le (le_max_left _ _), mul_nonneg (le_trans hCk.le (le_max_left _ _)) hε0⟩
      | some j0 =>
        have hp' : gsPivot G' τ k = some j0 := by rw [hpiv_k, hp]
        have hres_lo : 1 / 8 ≤ gsResid G τ k j0 := le_trans (hτ k (Nat.lt_succ_self k))
          (gsPivot_eq_some_gt G τ hp).le
        have hres'_lo : 1 / 8 ≤ gsResid G' τ k j0 := le_trans (hτ k (Nat.lt_succ_self k))
          (gsPivot_eq_some_gt G' τ hp').le
        have hinv_le : (Real.sqrt (gsResid G τ k j0))⁻¹ ≤ 4 := by
          have hs : (1 / 4 : ℝ) ≤ Real.sqrt (gsResid G τ k j0) := by
            rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
            exact Real.sqrt_le_sqrt (by linarith)
          exact (inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) (by norm_num)).mpr (by linarith)
        have hinv'_le : (Real.sqrt (gsResid G' τ k j0))⁻¹ ≤ 4 := by
          have hs : (1 / 4 : ℝ) ≤ Real.sqrt (gsResid G' τ k j0) := by
            rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
            exact Real.sqrt_le_sqrt (by linarith)
          exact (inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) (by norm_num)).mpr (by linarith)
        let β : Fin J → ℂ := fun m =>
          (if m = j0 then (1 : ℂ) else 0) -
          ∑ t ∈ Finset.range k, gsInner G (gsCoeff G τ t) j0 * gsCoeff G τ t m
        let β' : Fin J → ℂ := fun m =>
          (if m = j0 then (1 : ℂ) else 0) -
          ∑ t ∈ Finset.range k, gsInner G' (gsCoeff G' τ t) j0 * gsCoeff G' τ t m
        have hβ_sum : ∑ m : Fin J, ‖β m‖ ≤ M_β := by
          calc ∑ m : Fin J, ‖β m‖
              ≤ ∑ m : Fin J, (‖if m = j0 then (1 : ℂ) else 0‖ +
                  ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j0‖ * ‖gsCoeff G τ t m‖) := by
                refine Finset.sum_le_sum fun m _ => ?_
                exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
                  (Finset.sum_le_sum fun t _ => by rw [norm_mul])))
            _ = (∑ m : Fin J, ‖if m = j0 then (1 : ℂ) else 0‖) +
                ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j0‖ * (∑ m : Fin J, ‖gsCoeff G τ t m‖) := by
                rw [Finset.sum_add_distrib, Finset.sum_comm]
                congr 1; refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
            _ ≤ 1 + ∑ _t ∈ Finset.range k, (Ak * B) * Ak := by
                have h1 : ∑ m : Fin J, ‖if m = j0 then (1 : ℂ) else 0‖ = 1 := by
                  rw [Finset.sum_eq_single j0]
                  · simp
                  · intro m _ hm; simp [hm]
                  · intro h; exact absurd (Finset.mem_univ j0) h
                rw [h1]
                refine add_le_add le_rfl (Finset.sum_le_sum fun t ht => ?_)
                exact mul_le_mul (hin_bound t (Finset.mem_range.mp ht) j0)
                  (hA_lt t (Finset.mem_range.mp ht)) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
            _ = M_β := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [M_β]; ring
        have hβ_diff : ∑ m : Fin J, ‖β' m - β m‖ ≤ L_β * ε := by
          calc ∑ m : Fin J, ‖β' m - β m‖
              ≤ ∑ m : Fin J, ∑ t ∈ Finset.range k,
                  (‖gsInner G' (gsCoeff G' τ t) j0 - gsInner G (gsCoeff G τ t) j0‖ * ‖gsCoeff G τ t m‖ +
                    ‖gsInner G' (gsCoeff G' τ t) j0‖ * ‖gsCoeff G' τ t m - gsCoeff G τ t m‖) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have hsub : β' m - β m = -∑ t ∈ Finset.range k,
                    (gsInner G' (gsCoeff G' τ t) j0 * gsCoeff G' τ t m -
                      gsInner G (gsCoeff G τ t) j0 * gsCoeff G τ t m) := by
                  dsimp only [β, β']; rw [Finset.sum_sub_distrib]; ring
                rw [hsub, norm_neg]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
                have htel : gsInner G' (gsCoeff G' τ t) j0 * gsCoeff G' τ t m -
                    gsInner G (gsCoeff G τ t) j0 * gsCoeff G τ t m =
                    (gsInner G' (gsCoeff G' τ t) j0 - gsInner G (gsCoeff G τ t) j0) * gsCoeff G τ t m +
                    gsInner G' (gsCoeff G' τ t) j0 * (gsCoeff G' τ t m - gsCoeff G τ t m) := by ring
                rw [htel]
                exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
            _ = ∑ t ∈ Finset.range k,
                  (‖gsInner G' (gsCoeff G' τ t) j0 - gsInner G (gsCoeff G τ t) j0‖ * (∑ m : Fin J, ‖gsCoeff G τ t m‖) +
                    ‖gsInner G' (gsCoeff G' τ t) j0‖ * (∑ m : Fin J, ‖gsCoeff G' τ t m - gsCoeff G τ t m‖)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ ∑ _t ∈ Finset.range k, ((L_in * ε) * Ak + (Ak * B + L_in) * (Ck * ε)) := by
                refine Finset.sum_le_sum fun t ht => ?_
                have htlt : t < k := Finset.mem_range.mp ht
                have hin' : ‖gsInner G' (gsCoeff G' τ t) j0‖ ≤ Ak * B + L_in := by
                  have h1 : gsInner G' (gsCoeff G' τ t) j0 = gsInner G (gsCoeff G τ t) j0 +
                      (gsInner G' (gsCoeff G' τ t) j0 - gsInner G (gsCoeff G τ t) j0) := by ring
                  rw [h1]
                  have hle1 : L_in * ε ≤ L_in := by nlinarith
                  exact (norm_add_le _ _).trans (by linarith [hin_bound t htlt j0, hin_diff t htlt j0])
                exact add_le_add
                  (mul_le_mul (hin_diff t htlt j0) (hA_lt t htlt) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
                  (mul_le_mul hin' (hC_lt t htlt) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
            _ = L_β * ε := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [L_β]; ring
        constructor
        · rw [gsCoeff_eq_some G τ hp]
          calc ∑ m : Fin J, ‖(((Real.sqrt (gsResid G τ k j0))⁻¹ : ℝ) : ℂ) * β m‖
              = (Real.sqrt (gsResid G τ k j0))⁻¹ * ∑ m : Fin J, ‖β m‖ := by
                simp_rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← Finset.mul_sum]
            _ ≤ 4 * M_β := mul_le_mul hinv_le hβ_sum (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
            _ ≤ A_next := le_max_right _ _
        · rw [gsCoeff_eq_some G τ hp, gsCoeff_eq_some G' τ hp']
          have hinv_diff : |(Real.sqrt (gsResid G' τ k j0))⁻¹ - (Real.sqrt (gsResid G τ k j0))⁻¹| ≤
              16 * D_res * ε :=
            (abs_inv_sqrt_sub_le hres'_lo hres_lo).trans (by linarith [hres_diff j0])
          calc ∑ m : Fin J, ‖(((Real.sqrt (gsResid G' τ k j0))⁻¹ : ℝ) : ℂ) * β' m -
                  (((Real.sqrt (gsResid G τ k j0))⁻¹ : ℝ) : ℂ) * β m‖
              ≤ ∑ m : Fin J, (4 * ‖β' m - β m‖ + (16 * D_res * ε) * ‖β m‖) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have htel : (((Real.sqrt (gsResid G' τ k j0))⁻¹ : ℝ) : ℂ) * β' m -
                    (((Real.sqrt (gsResid G τ k j0))⁻¹ : ℝ) : ℂ) * β m =
                    (((Real.sqrt (gsResid G' τ k j0))⁻¹ : ℝ) : ℂ) * (β' m - β m) +
                    ((((Real.sqrt (gsResid G' τ k j0))⁻¹ - (Real.sqrt (gsResid G τ k j0))⁻¹ : ℝ) : ℂ)) * β m := by
                  push_cast; ring
                rw [htel]
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
                  exact mul_le_mul_of_nonneg_right hinv'_le (norm_nonneg _)
                · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_right hinv_diff (norm_nonneg _)
            _ = 4 * (∑ m : Fin J, ‖β' m - β m‖) + (16 * D_res * ε) * (∑ m : Fin J, ‖β m‖) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ 4 * (L_β * ε) + (16 * D_res * ε) * M_β :=
                add_le_add (mul_le_mul_of_nonneg_left hβ_diff (by norm_num))
                  (mul_le_mul_of_nonneg_left hβ_sum (by positivity))
            _ = C_step * ε := by dsimp only [C_step]; ring
            _ ≤ C_next * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε0
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · exact (hA_lt s hlt).trans (le_max_left _ _)
      · subst heq; exact hAk_and_Ck.1
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · exact hpiv_lt s hlt
      · subst heq; exact hpiv_k
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · exact (hC_lt s hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0)
      · subst heq; exact hAk_and_Ck.2

/-! #### 4.6 `DiagonalData` Package and Active Nondegeneracy (Lemma 3.2) -/

/-- Spectral coordinate package on diagonal orbits (Lemma 3.1 + Equations (14)–(15)). -/
private structure DiagonalData {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (δ : ℝ) (r L : ℕ) (ζ : ℝ) where
  lam : ℝ
  hlam_lo : δ / 8 ≤ lam
  hlam_hi : lam ≤ δ / 4
  m_rank : G → ℕ
  hm_rank_le : ∀ d, m_rank d ≤ r
  U : G × G → Matrix G (Fin r) ℂ
  hU_proj : ∀ z, U z * (U z)ᴴ = P_mat f lam z
  hU_act : ∀ z, (U z)ᴴ * U z =
    Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0)
  u : G × G → Fin r → ℂ
  hu_def : ∀ z, u z = (U z)ᴴ *ᵥ vVec f z
  ℓ : G × G → Fin r → ℂ
  hℓ_def : ∀ z k, ℓ z k = (Real.sqrt (Fintype.card G : ℝ) : ℂ) * U z 0 k
  σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ
  hσ_def : ∀ h z, (σ h z : Matrix (Fin r) (Fin r) ℂ) =
    (U (z + (h, h)))ᴴ * shiftMat h * U z +
      (1 - Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0))
  Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ
  hΦ_def : ∀ z, Φ z = σ z.2 (z.1 - z.2, 0)
  u0 : G → Fin r → ℂ
  hu0_def : ∀ d, u0 d = u (d, 0)
  ℓ_tilde : G × G → Fin r → ℂ
  hℓ_tilde_step : IsStep L ℓ_tilde
  hℓ_tilde_norm : ∀ z, ∑ k : Fin r, ‖ℓ_tilde z k‖ ^ 2 ≤ (lam⁻¹) ^ 2
  hℓ_tilde_err : ravg (fun z : G × G => ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2) ≤ ζ ^ 2
  σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ
  hσ_tilde_step : ∀ h, IsStep L (σ_tilde h)
  hσ_tilde_err : ∀ h, ravg (fun z : G × G =>
    frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2

/-- Active-coordinate projection `P_act(d) = diag(1_{k < m_rank d})`. -/
private def DiagonalData.P_act {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (d : G) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun k : Fin r => if k.val < D.m_rank d then (1 : ℂ) else 0)

@[category API, AMS 5 11]
private lemma DiagonalData.P_act_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (d : G) :
    (D.P_act d).IsHermitian := by
  ext i j
  simp only [DiagonalData.P_act, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp
  · simp [hij, Ne.symm hij]

@[category API, AMS 5 11]
private lemma DiagonalData.P_act_mul_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (d : G) :
    D.P_act d * D.P_act d = D.P_act d := by
  unfold DiagonalData.P_act
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext k; split_ifs <;> simp

@[category API, AMS 5 11]
private lemma DiagonalData.U_mul_P_act {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    D.U z * D.P_act (z.1 - z.2) = D.U z := by
  have h0 : frobSq (D.U z - D.U z * D.P_act (z.1 - z.2)) = 0 := by
    rw [frobSq_eq_trace_re, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      (D.P_act_isHermitian _).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : (D.U z)ᴴ * D.U z = D.P_act (z.1 - z.2) := D.hU_act z
    have h2 : (D.U z)ᴴ * (D.U z * D.P_act (z.1 - z.2)) = D.P_act (z.1 - z.2) := by
      rw [← Matrix.mul_assoc, h1, D.P_act_mul_self]
    have h3 : D.P_act (z.1 - z.2) * (D.U z)ᴴ * D.U z = D.P_act (z.1 - z.2) := by
      rw [Matrix.mul_assoc, h1, D.P_act_mul_self]
    have h4 : D.P_act (z.1 - z.2) * (D.U z)ᴴ * (D.U z * D.P_act (z.1 - z.2)) = D.P_act (z.1 - z.2) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D.U z)ᴴ, h1, D.P_act_mul_self, D.P_act_mul_self]
    rw [h1, h2, h3, h4]; simp
  exact (sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp h0)).symm

@[category API, AMS 5 11]
private lemma DiagonalData.P_mat_mul_U {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    P_mat f D.lam z * D.U z = D.U z := by
  rw [← D.hU_proj z, Matrix.mul_assoc, D.hU_act z]
  exact D.U_mul_P_act z

@[category API, AMS 5 11]
private lemma DiagonalData.U_mul_σ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    D.U (z + (h, h)) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ) = shiftMat h * D.U z := by
  have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
  rw [D.hσ_def h z, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
  have hinact : D.U (z + (h, h)) - D.U (z + (h, h)) * D.P_act (z.1 - z.2) = 0 := by
    rw [← hd, D.U_mul_P_act (z + (h, h)), sub_self]
  change D.U (z + (h, h)) * ((D.U (z + (h, h)))ᴴ * shiftMat h * D.U z) +
    (D.U (z + (h, h)) - D.U (z + (h, h)) * D.P_act (z.1 - z.2)) = shiftMat h * D.U z
  rw [hinact, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.hU_proj (z + (h, h)),
    P_mat_translate, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (shiftMat h)ᴴ, show (shiftMat h)ᴴ * shiftMat h = 1 from Unitary.coe_star_mul_self (shiftU h),
    Matrix.one_mul, Matrix.mul_assoc (shiftMat h), D.P_mat_mul_U z]

@[category API, AMS 5 11]
private lemma DiagonalData.σ_comm_P_act {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * D.P_act (z.1 - z.2) =
      D.P_act (z.1 - z.2) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ) := by
  have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
  have hPU : D.P_act (z.1 - z.2) * (D.U (z + (h, h)))ᴴ = (D.U (z + (h, h)))ᴴ := by
    have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act (z + (h, h)))
    rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq, hd] at h1
    exact h1
  rw [D.hσ_def h z]
  change ((D.U (z + (h, h)))ᴴ * shiftMat h * D.U z + (1 - D.P_act (z.1 - z.2))) * D.P_act (z.1 - z.2) =
    D.P_act (z.1 - z.2) * ((D.U (z + (h, h)))ᴴ * shiftMat h * D.U z + (1 - D.P_act (z.1 - z.2)))
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    D.P_act_mul_self, sub_self, add_zero, add_zero,
    Matrix.mul_assoc, Matrix.mul_assoc, D.U_mul_P_act z,
    ← Matrix.mul_assoc (D.P_act _), ← Matrix.mul_assoc (D.P_act _), hPU, Matrix.mul_assoc]

@[category API, AMS 5 11]
private lemma DiagonalData.σ_cocycle {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h k : G) (z : G × G) :
    D.σ h (z + (k, k)) * D.σ k z = D.σ (h + k) z := by
  apply Subtype.ext
  have hd : (z + (k, k)).1 - (z + (k, k)).2 = z.1 - z.2 := by simp
  have hz : z + (k, k) + (h, h) = z + (h + k, h + k) := by ext <;> dsimp <;> abel
  have hPU_hk : D.P_act (z.1 - z.2) * (D.U (z + (h + k, h + k)))ᴴ = (D.U (z + (h + k, h + k)))ᴴ := by
    have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act (z + (h + k, h + k)))
    have hd2 : (z + (h + k, h + k)).1 - (z + (h + k, h + k)).2 = z.1 - z.2 := by simp
    rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq, hd2] at h1
    exact h1
  have hU_k_P : (D.U (z + (k, k)))ᴴ * shiftMat k * D.U z * (1 - D.P_act (z.1 - z.2)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc ((D.U (z + (k, k)))ᴴ * shiftMat k),
      D.U_mul_P_act z, sub_self]
  change (D.σ h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) * (D.σ k z : Matrix (Fin r) (Fin r) ℂ) =
    (D.σ (h + k) z : Matrix (Fin r) (Fin r) ℂ)
  rw [D.hσ_def h (z + (k, k)), D.hσ_def k z, D.hσ_def (h + k) z, hz]
  change ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k)) + (1 - D.P_act ((z + (k, k)).1 - (z + (k, k)).2))) *
      ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z + (1 - D.P_act (z.1 - z.2))) =
    (D.U (z + (h + k, h + k)))ᴴ * shiftMat (h + k) * D.U z + (1 - D.P_act (z.1 - z.2))
  rw [hd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h11 : ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k))) *
      ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z) =
      (D.U (z + (h + k, h + k)))ᴴ * shiftMat (h + k) * D.U z := by
    calc ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k))) *
          ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z)
        = (D.U (z + (h + k, h + k)))ᴴ * shiftMat h * (D.U (z + (k, k)) * (D.U (z + (k, k)))ᴴ) *
            shiftMat k * D.U z := by simp only [Matrix.mul_assoc]
      _ = (D.U (z + (h + k, h + k)))ᴴ * shiftMat h * P_mat f D.lam (z + (k, k)) * shiftMat k * D.U z := by
          rw [D.hU_proj]
      _ = (D.U (z + (h + k, h + k)))ᴴ * (shiftMat h * shiftMat k) * (P_mat f D.lam z * D.U z) := by
          rw [P_mat_translate]
          have hss : (shiftMat k)ᴴ * shiftMat k = 1 := Unitary.coe_star_mul_self (shiftU k)
          calc (D.U (z + (h + k, h + k)))ᴴ * shiftMat h *
                (shiftMat k * P_mat f D.lam z * (shiftMat k)ᴴ) * shiftMat k * D.U z
              = (D.U (z + (h + k, h + k)))ᴴ * (shiftMat h * shiftMat k) * P_mat f D.lam z *
                  ((shiftMat k)ᴴ * shiftMat k) * D.U z := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hss, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (D.U (z + (h + k, h + k)))ᴴ * shiftMat (h + k) * D.U z := by
          rw [D.P_mat_mul_U z, ← shiftMat_add h k]
  have h12 : ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k))) * (1 - D.P_act (z.1 - z.2)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h), ← hd, D.U_mul_P_act, sub_self]
  have h21 : (1 - D.P_act (z.1 - z.2)) * ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z) = 0 := by
    have hPU_k : D.P_act (z.1 - z.2) * (D.U (z + (k, k)))ᴴ = (D.U (z + (k, k)))ᴴ := by
      have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act (z + (k, k)))
      rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq, hd] at h1
      exact h1
    calc (1 - D.P_act (z.1 - z.2)) * ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z)
        = (D.U (z + (k, k)))ᴴ * shiftMat k * D.U z -
            D.P_act (z.1 - z.2) * (D.U (z + (k, k)))ᴴ * shiftMat k * D.U z := by
          rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPU_k, sub_self]
  have h22 : (1 - D.P_act (z.1 - z.2)) * (1 - D.P_act (z.1 - z.2)) = 1 - D.P_act (z.1 - z.2) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, D.P_act_mul_self]
    simp only [Matrix.one_mul, Matrix.mul_one]; abel
  rw [h11, h12, h21, h22, add_zero, zero_add]

@[category API, AMS 5 11]
private lemma DiagonalData.Φ_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    D.Φ (z + (h, h)) = D.σ h z * D.Φ z := by
  rw [D.hΦ_def (z + (h, h)), D.hΦ_def z]
  have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
  have hz : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
  have hadd : (z + (h, h)).2 = h + z.2 := by simp [add_comm]
  rw [hd, hadd, ← D.σ_cocycle h z.2 (z.1 - z.2, 0), hz]

@[category API, AMS 5 11]
private lemma DiagonalData.u_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    D.u (z + (h, h)) = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u z := by
  rw [D.hu_def (z + (h, h)), D.hu_def z, vVec_translate, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  have hsig : (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * (D.U z)ᴴ = (D.U (z + (h, h)))ᴴ * shiftMat h := by
    have h2 : D.U (z + (h, h)) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ) = shiftMat h * D.U z := D.U_mul_σ h z
    have h3 : (D.σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ * (D.U (z + (h, h)))ᴴ = (D.U z)ᴴ * (shiftMat h)ᴴ := by
      rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_mul]
    have h4 := congr_arg (fun M => (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * M * shiftMat h) h3
    rw [← Matrix.mul_assoc (D.σ h z : Matrix (Fin r) (Fin r) ℂ),
      show (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 from
        Unitary.coe_mul_star_self (D.σ h z),
      Matrix.one_mul,
      Matrix.mul_assoc (D.σ h z : Matrix (Fin r) (Fin r) ℂ), Matrix.mul_assoc (D.U z)ᴴ,
      show (shiftMat h)ᴴ * shiftMat h = 1 from Unitary.coe_star_mul_self (shiftU h),
      Matrix.mul_one] at h4
    exact h4.symm
  exact hsig.symm

@[category API, AMS 5 11]
private lemma DiagonalData.u_eq_Φ_mulVec_u0 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    D.u z = (D.Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2) := by
  have hz : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
  rw [D.hΦ_def z, D.hu0_def, ← D.u_translate z.2 (z.1 - z.2, 0), hz]

@[category API, AMS 5 11]
private lemma DiagonalData.u_active {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    D.P_act (z.1 - z.2) *ᵥ D.u z = D.u z := by
  rw [D.hu_def z, Matrix.mulVec_mulVec]
  congr 1
  have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act z)
  rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq] at h1
  exact h1

@[category API, AMS 5 11]
private lemma DiagonalData.u_norm_sq_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {δ : ℝ} {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) :
    ∑ k : Fin r, ‖D.u z k‖ ^ 2 ≤ 1 := by
  have h1 : (∑ k : Fin r, ‖D.u z k‖ ^ 2 : ℝ) = ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 := by
    have hl : (∑ k : Fin r, ‖D.u z k‖ ^ 2 : ℝ) = (star (D.u z) ⬝ᵥ D.u z).re := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    have hr : (∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 : ℝ) =
        (star (P_mat f D.lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z)).re := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hl, hr]; congr 1
    rw [D.hu_def z, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, D.hU_proj z,
      Matrix.star_mulVec, (P_mat_isHermitian f D.lam z).eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, P_mat_mul_self]
  rw [h1]
  have hP_le : ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 ≤ ∑ i : G, ‖vVec f z i‖ ^ 2 := by
    have hpsd : ((A_mat_isHermitian f z).cfc (fun s => 1 - if D.lam < s then (1 : ℝ) else 0)).PosSemidef := by
      apply cfc_posSemidef; intro k; split_ifs <;> norm_num
    have hmat : (A_mat_isHermitian f z).cfc (fun s => 1 - if D.lam < s then (1 : ℝ) else 0) =
        1 - P_mat f D.lam z := by
      have hadd : (A_mat_isHermitian f z).cfc (fun s => 1 - if D.lam < s then (1 : ℝ) else 0) +
          P_mat f D.lam z = 1 := by
        unfold P_mat; rw [cfc_add_cfc]
        have : (fun s => 1 - (if D.lam < s then (1 : ℝ) else 0) + (if D.lam < s then (1 : ℝ) else 0)) =
            fun _ => (1 : ℝ) := by ext s; ring
        rw [this, cfc_const_one]
      exact eq_sub_of_add_eq hadd
    have hre := hpsd.re_dotProduct_nonneg (vVec f z)
    rw [hmat, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hre
    simp only [RCLike.re_to_complex, Complex.sub_re] at hre
    have hv : (star (vVec f z) ⬝ᵥ vVec f z).re = ∑ i : G, ‖vVec f z i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    have hPv : (star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z)).re =
        ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 := by
      have : star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) =
          star (P_mat f D.lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) := by
        rw [Matrix.star_mulVec, (P_mat_isHermitian f D.lam z).eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, P_mat_mul_self]
      rw [this, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    linarith
  exact hP_le.trans (vVec_norm_sq_le_one hf z)

@[category API, AMS 5 11]
private lemma DiagonalData.ℓ_norm_sq_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) :
    ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 ≤ D.lam⁻¹ := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  have h1 : ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 = (Fintype.card G : ℝ) * (P_mat f D.lam z 0 0).re := by
    have hP00 : P_mat f D.lam z 0 0 = ∑ k : Fin r, D.U z 0 k * star (D.U z 0 k) := by
      rw [← D.hU_proj z, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.conjTranspose_apply]
    rw [hP00, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.hℓ_def z k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hNpos.le, mul_star_self_eq_norm_sq, Complex.ofReal_re]
  rw [h1]
  exact P_mat_diag_le hf hlam z 0

@[category API, AMS 5 11]
private lemma DiagonalData.corr_f_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) :
    cubeAvg f - D.lam ≤ ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re) := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam0 : 0 ≤ D.lam := le_trans (by positivity) D.hlam_lo
  have hpt : ∀ z : G × G, ∑ k : Fin r, D.ℓ z k * D.u z k =
      (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (P_mat f D.lam z *ᵥ vVec f z) 0 := by
    intro z
    rw [← D.hU_proj z, ← Matrix.mulVec_mulVec, ← D.hu_def z, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.hℓ_def z k]; ring
  have havg_eq : ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re) =
      ravg (fun z : G × G => ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2) := by
    have hshift : ∀ i : G,
        ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re) =
        ravg (fun z : G × G => ((Fintype.card G : ℝ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re)) := by
      intro i
      rw [← ravg_add_right (i, i) (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re)]
      refine ravg_congr fun z => ?_
      rw [hpt (z + (i, i)), P_mat_translate, vVec_translate, Matrix.mulVec_mulVec,
        Matrix.mul_assoc _ (shiftMat i)ᴴ,
        show (shiftMat i)ᴴ * shiftMat i = 1 from Unitary.coe_star_mul_self (shiftU i),
        Matrix.mul_one, ← Matrix.mulVec_mulVec, shiftMat_mulVec, zero_add]
      have hfz : f (z + (i, i)) = (Real.sqrt (Fintype.card G : ℝ) : ℂ) * star (vVec f z i) := by
        simp only [vVec, star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        have hsc : (Real.sqrt (Fintype.card G : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hNpos).ne'
        rw [← mul_assoc, hsc, one_mul]
      rw [hfz]
      have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
          (Fintype.card G : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hNpos.le
      have hmul : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * star (vVec f z i) *
          ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (P_mat f D.lam z *ᵥ vVec f z) i) =
          ((Fintype.card G : ℝ) : ℂ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i) := by
        calc _ = ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
              (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i) := by ring
          _ = _ := by rw [hsqC]; push_cast; rfl
      rw [hmul, Complex.re_ofReal_mul]
    calc ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re)
        = ravg (fun _i : G => ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re)) :=
          (ravg_const _).symm
      _ = ravg (fun i : G => ravg (fun z : G × G =>
            (Fintype.card G : ℝ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re)) :=
          ravg_congr hshift
      _ = ravg (fun z : G × G => ravg (fun i : G =>
            (Fintype.card G : ℝ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re)) :=
          ravg_comm _
      _ = ravg (fun z : G × G => ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2) := by
          refine ravg_congr fun z => ?_
          unfold ravg
          rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
          have h1 : (∑ i : G, (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re) =
              (star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z)).re := by
            rw [dotProduct, Complex.re_sum]; rfl
          have h2 : star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) =
              star (P_mat f D.lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) := by
            rw [Matrix.star_mulVec, (P_mat_isHermitian f D.lam z).eq, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec, P_mat_mul_self]
          rw [h1, h2, dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
  rw [havg_eq]
  exact ravg_P_mat_vVec_ge hf hlam0

/-- Cross-version of `ravg_vVec_A_mat`: `E_z Re ⟨v_g(z), A_f(z) v_g(z)⟩ = E_t Re E_z Δ_t g(z) w_f(t, z)`. -/
@[category API, AMS 5 11]
private lemma ravg_vVec_A_mat_cross {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f g : G × G → ℂ) :
    ravg (fun z : G × G => (star (vVec g z) ⬝ᵥ (A_mat f z *ᵥ vVec g z)).re) =
      ravg (fun t : G => (avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g z * wKer f t z)).re) := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ z : G × G,
      star (vVec g z) ⬝ᵥ (A_mat f z *ᵥ vVec g z) =
      avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) g (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) := by
    intro z
    rw [dotProduct]
    unfold avg A_mat vVec Matrix.mulVec dotProduct
    simp only [Pi.star_apply, star_mul', Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) = ((Fintype.card G : ℝ)⁻¹ : ℂ) := by
      have : (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Real.sqrt (Fintype.card G : ℝ))⁻¹ =
          (Fintype.card G : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
      exact_mod_cast this
    have hj : z + (i, i) + (j - i, j - i) = z + (j, j) := by ext <;> simp
    simp only [multiplicativeDerivative, hj, Complex.star_def]
    calc (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * g (z + (i, i)) *
          (((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (j - i) (z + (i, i)) *
            ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (g (z + (j, j)))))
        = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((Fintype.card G : ℝ)⁻¹ : ℂ) *
          (g (z + (i, i)) * (starRingEnd ℂ) (g (z + (j, j))) * wKer f (j - i) (z + (i, i))) := by ring
      _ = _ := by rw [hsq]; push_cast; ring
  have h1 : ravg (fun z : G × G => (star (vVec g z) ⬝ᵥ (A_mat f z *ᵥ vVec g z)).re) =
      (avg (fun z : G × G => avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) g (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))))).re := by
    rw [← avg_re]; congr 1; exact avg_congr hpt
  rw [h1, avg_comm]
  have hshift : ∀ i : G,
      avg (fun z : G × G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) g (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) =
      avg (fun t : G => avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g z * wKer f t z)) := by
    intro i
    rw [avg_add_right (i, i) (fun z : G × G => avg (fun j : G =>
      multiplicativeDerivative (j - i, j - i) g z * wKer f (j - i) z))]
    rw [avg_comm]
    let e : G ≃ G := Equiv.subRight i
    rw [← avg_equiv e.symm]
    refine avg_congr fun t => ?_
    simp [e]
  simp_rw [hshift, avg_const]
  rw [avg_re]

@[category API, AMS 5 11]
private lemma boxNorm4'_star {G : Type*} [Fintype G] [Nonempty G] (h : G × G → ℂ) :
    boxNorm4' (fun z => star (h z)) = boxNorm4' h := by
  unfold boxNorm4'
  have hconj : avg (fun w : G × G × G × G =>
        star (h (w.1, w.2.2.1)) * star (star (h (w.1, w.2.2.2))) *
        star (star (h (w.2.1, w.2.2.1))) * star (h (w.2.1, w.2.2.2))) =
      star (avg (fun w : G × G × G × G =>
        h (w.1, w.2.2.1) * star (h (w.1, w.2.2.2)) *
        star (h (w.2.1, w.2.2.1)) * h (w.2.1, w.2.2.2))) := by
    unfold avg
    simp only [star_mul', Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum]
  rw [hconj, Complex.star_def, Complex.conj_re]

/-- Lemma 3.2 (Nondegeneracy of the active space): every active equivariant 1-bounded vector field
`F` produces a 1-bounded scalar function `g(z) = λ ℓ(z) F(z)` with `cubeAvg g ≥ λ^{12} ‖F‖₂⁸`. -/
@[category API, AMS 5 11]
private lemma DiagonalData.active_nondegeneracy {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (F : G × G → Fin r → ℂ)
    (hF_norm : ∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1)
    (hF_act : ∀ z, D.P_act (z.1 - z.2) *ᵥ F z = F z)
    (hF_equiv : ∀ h z, F (z + (h, h)) = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) :
    let g : G × G → ℂ := fun z => (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * F z k
    (∀ z, ‖g z‖ ≤ 1) ∧
    D.lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 ≤ cubeAvg g := by
  intro g
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  have hlam1 : D.lam ≤ 1 := le_trans D.hlam_hi (by linarith)
  have hg_bound : ∀ z, ‖g z‖ ≤ 1 := by
    intro z
    have hcs : ‖∑ k : Fin r, D.ℓ z k * F z k‖ ^ 2 ≤
        (∑ k : Fin r, ‖D.ℓ z k‖ ^ 2) * (∑ k : Fin r, ‖F z k‖ ^ 2) := by
      have h1 : ‖∑ k : Fin r, D.ℓ z k * F z k‖ ≤ ∑ k : Fin r, ‖D.ℓ z k‖ * ‖F z k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin r => ‖D.ℓ z k‖)
        (fun k : Fin r => ‖F z k‖)
      nlinarith [norm_nonneg (∑ k : Fin r, D.ℓ z k * F z k)]
    have hℓ := D.ℓ_norm_sq_le hf hδ z
    have hF := hF_norm z
    have hsq : ‖g z‖ ^ 2 ≤ 1 := by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, mul_pow]
      have hprod : (∑ k : Fin r, ‖D.ℓ z k‖ ^ 2) * (∑ k : Fin r, ‖F z k‖ ^ 2) ≤ D.lam⁻¹ * 1 :=
        mul_le_mul hℓ hF (Finset.sum_nonneg fun _ _ => sq_nonneg _) (inv_nonneg.mpr hlam.le)
      have hle : D.lam ^ 2 * ‖∑ k : Fin r, D.ℓ z k * F z k‖ ^ 2 ≤ D.lam ^ 2 * D.lam⁻¹ :=
        mul_le_mul_of_nonneg_left (hcs.trans (by linarith)) (sq_nonneg _)
      have hsimp : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hlam.ne']
      linarith
    nlinarith [norm_nonneg (g z)]
  refine ⟨hg_bound, ?_⟩
  -- Let `g' = star ∘ g`, so `vVec g' z = D.lam • (D.U z *ᵥ F z)`.
  let g' : G × G → ℂ := fun z => star (g z)
  have hvg' : ∀ z : G × G, vVec g' z = (D.lam : ℂ) • (D.U z *ᵥ F z) := by
    intro z; ext h
    simp only [vVec, g', g, star_star, Pi.smul_apply, smul_eq_mul]
    rw [hF_equiv h z]
    have hsum : ∑ k : Fin r, D.ℓ (z + (h, h)) k * ((D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) k =
        (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (D.U z *ᵥ F z) h := by
      have h1 : ∑ k : Fin r, D.ℓ (z + (h, h)) k * ((D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) k =
          (Real.sqrt (Fintype.card G : ℝ) : ℂ) *
            ((D.U (z + (h, h)) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ)) *ᵥ F z) 0 := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [D.hℓ_def (z + (h, h)) k]; ring
      rw [h1, D.U_mul_σ h z, ← Matrix.mulVec_mulVec, shiftMat_mulVec, zero_add]
    rw [hsum]
    have hsc : (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr hNpos).ne'
    calc (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
          ((D.lam : ℂ) * ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (D.U z *ᵥ F z) h))
        = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
          ((D.lam : ℂ) * (D.U z *ᵥ F z) h) := by ring
      _ = (D.lam : ℂ) * (D.U z *ᵥ F z) h := by rw [hsc, one_mul]
  -- Lower bound: `D.lam ^ 3 * ∑ k, ‖F z k‖^2 ≤ Re ⟨vVec g' z, A_mat f z *ᵥ vVec g' z⟩`.
  have hlower : ∀ z : G × G,
      D.lam ^ 3 * (∑ k : Fin r, ‖F z k‖ ^ 2) ≤ (star (vVec g' z) ⬝ᵥ (A_mat f z *ᵥ vVec g' z)).re := by
    intro z
    have hpsd : ((A_mat_isHermitian f z).cfc (fun s => s - D.lam * if D.lam < s then (1 : ℝ) else 0)).PosSemidef := by
      apply cfc_posSemidef; intro k
      have hk := A_mat_eigenvalues_nonneg f z k
      split_ifs with hlt <;> linarith
    have hmat : (A_mat_isHermitian f z).cfc (fun s => s - D.lam * if D.lam < s then (1 : ℝ) else 0) =
        A_mat f z - (D.lam : ℂ) • P_mat f D.lam z := by
      have hadd : (A_mat_isHermitian f z).cfc (fun s => s - D.lam * if D.lam < s then (1 : ℝ) else 0) +
          (D.lam : ℂ) • P_mat f D.lam z = A_mat f z := by
        have hc : (D.lam : ℂ) • P_mat f D.lam z =
            (A_mat_isHermitian f z).cfc (fun s => D.lam * if D.lam < s then (1 : ℝ) else 0) := by
          unfold P_mat
          have h1 : (A_mat_isHermitian f z).cfc (fun s => D.lam * if D.lam < s then (1 : ℝ) else 0) =
              (A_mat_isHermitian f z).cfc (fun _ => D.lam) *
                (A_mat_isHermitian f z).cfc (fun s => if D.lam < s then (1 : ℝ) else 0) := by
            rw [cfc_mul_cfc]
          rw [h1]
          have h2 : (A_mat_isHermitian f z).cfc (fun _ => D.lam) = (D.lam : ℂ) • (1 : Matrix G G ℂ) := by
            unfold Matrix.IsHermitian.cfc
            have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => D.lam) ∘ (A_mat_isHermitian f z).eigenvalues) =
                (D.lam : ℂ) • (1 : Matrix G G ℂ) := by
              ext a b; by_cases h : a = b <;> simp [h]
            rw [this, map_smul, map_one]
          rw [h2, Matrix.smul_mul, Matrix.one_mul]
        rw [hc, cfc_add_cfc]
        have : (fun s => s - D.lam * (if D.lam < s then (1 : ℝ) else 0) +
            D.lam * (if D.lam < s then (1 : ℝ) else 0)) = id := by ext s; simp
        rw [this, cfc_id]
      exact eq_sub_of_add_eq hadd
    have hre := hpsd.re_dotProduct_nonneg (vVec g' z)
    rw [hmat, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul] at hre
    simp only [RCLike.re_to_complex, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hre
    have hPv : P_mat f D.lam z *ᵥ vVec g' z = vVec g' z := by
      rw [hvg' z, Matrix.mulVec_smul, Matrix.mulVec_mulVec, D.P_mat_mul_U z]
    have hv_norm : (star (vVec g' z) ⬝ᵥ vVec g' z).re = D.lam ^ 2 * ∑ k : Fin r, ‖F z k‖ ^ 2 := by
      rw [hvg' z, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      have hUF : star (D.U z *ᵥ F z) ⬝ᵥ (D.U z *ᵥ F z) = star (F z) ⬝ᵥ F z := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, D.hU_act z]
        change star (F z) ⬝ᵥ (D.P_act (z.1 - z.2) *ᵥ F z) = star (F z) ⬝ᵥ F z
        rw [hF_act z]
      rw [hUF, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← sq]
      congr 1
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hPv, hv_norm] at hre
    linarith
  have hstep1 : D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) ≤
      ravg (fun t : G => (avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g' z * wKer f t z)).re) := by
    rw [← ravg_vVec_A_mat_cross, ← ravg_const_mul]
    exact ravg_mono hlower
  -- Upper bound for each `t`: `‖avg_z Δ_t g'(z) wKer f t z‖^4 ≤ boxNorm4' (Δ_t g)`.
  have hupper : ∀ t : G,
      ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4 ≤
        boxNorm4' (multiplicativeDerivative (t, t) g) := by
    intro t
    have hmd_f : ∀ w : G × G, ‖multiplicativeDerivative (t, t) f w‖ ≤ 1 := fun w => by
      simp only [multiplicativeDerivative, norm_mul, norm_star]
      exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
    have hsplit : avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z) =
        avg (fun p : G × G => multiplicativeDerivative (t, t) f p *
          avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
              star (multiplicativeDerivative (t, t) f (p.1, z.2))))) := by
      unfold wKer
      conv_lhs =>
        arg 1; intro z; rw [← avg_const_mul]
      rw [avg_comm]
      refine avg_congr fun p => ?_
      rw [← avg_const_mul]
      refine avg_congr fun z => ?_; ring
    have h1 : ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ≤
        ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
          (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖) := by
      rw [hsplit]
      exact (norm_avg_le _).trans (ravg_mono fun p => by
        rw [norm_mul]
        calc ‖multiplicativeDerivative (t, t) f p‖ * _
            ≤ 1 * _ := mul_le_mul_of_nonneg_right (hmd_f p) (norm_nonneg _)
          _ = _ := one_mul _)
    have hpt4 : ∀ p : G × G,
        ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
          (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖ ^ 4 ≤
        boxNorm4' (multiplicativeDerivative (t, t) g) := by
      intro p
      have hbox_eq : boxNorm4' (multiplicativeDerivative (t, t) g') =
          boxNorm4' (multiplicativeDerivative (t, t) g) := by
        have hfn : multiplicativeDerivative (t, t) g' = fun z => star (multiplicativeDerivative (t, t) g z) := by
          ext z; simp [multiplicativeDerivative, g', star_mul']
        rw [hfn, boxNorm4'_star]
      rw [← hbox_eq]
      have hassoc : avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
          (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2)))) =
          avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2))) :=
        avg_congr fun z => by ring
      rw [hassoc]
      exact norm_avg_mul_prod_pow_four_le_boxNorm4'
        (multiplicativeDerivative (t, t) g')
        (u := fun a => star (multiplicativeDerivative (t, t) f (a, p.2)))
        (v := fun b => star (multiplicativeDerivative (t, t) f (p.1, b)))
        (fun a => by rw [norm_star]; exact hmd_f _)
        (fun b => by rw [norm_star]; exact hmd_f _)
    have havg_pow4 : ∀ (Y : G × G → ℝ), (∀ p, 0 ≤ Y p) → (ravg Y) ^ 4 ≤ ravg (fun p => (Y p) ^ 4) := by
      intro Y hY
      have h1' := ravg_sq_le_ravg_sq Y
      have h2' := ravg_sq_le_ravg_sq (fun p => (Y p) ^ 2)
      have hnn : 0 ≤ (ravg Y) ^ 2 := sq_nonneg _
      calc (ravg Y) ^ 4 = ((ravg Y) ^ 2) ^ 2 := by ring
        _ ≤ (ravg (fun p => (Y p) ^ 2)) ^ 2 := by nlinarith
        _ ≤ ravg (fun p => ((Y p) ^ 2) ^ 2) := h2'
        _ = ravg (fun p => (Y p) ^ 4) := ravg_congr fun p => by ring
    have hnn1 : 0 ≤ ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
        (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
          star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖) :=
      ravg_nonneg fun _ => norm_nonneg _
    calc ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4
        ≤ (ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
              star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖)) ^ 4 :=
          pow_le_pow_left₀ hnn1 h1 4
      _ ≤ ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
              star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖ ^ 4) :=
          havg_pow4 _ (fun _ => norm_nonneg _)
      _ ≤ ravg (fun _ : G × G => boxNorm4' (multiplicativeDerivative (t, t) g)) := ravg_mono hpt4
      _ = boxNorm4' (multiplicativeDerivative (t, t) g) := ravg_const _
  -- Combine `hstep1` and `hupper` using Jensen for `x^4` over `t : G`.
  have hlhs_nn : 0 ≤ D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) :=
    mul_nonneg (pow_nonneg hlam.le 3) (ravg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle_norm : D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) ≤
      ravg (fun t : G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖) :=
    hstep1.trans (ravg_mono fun t => Complex.re_le_norm _)
  have hpow4_t : (ravg (fun t : G => ‖avg (fun z : G × G =>
      multiplicativeDerivative (t, t) g' z * wKer f t z)‖)) ^ 4 ≤
      ravg (fun t : G => ‖avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4) := by
    have h1' := ravg_sq_le_ravg_sq (fun t : G => ‖avg (fun z : G × G =>
      multiplicativeDerivative (t, t) g' z * wKer f t z)‖)
    have h2' := ravg_sq_le_ravg_sq (fun t : G => ‖avg (fun z : G × G =>
      multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 2)
    calc (ravg _) ^ 4 = ((ravg _) ^ 2) ^ 2 := by ring
      _ ≤ (ravg (fun t => _ ^ 2)) ^ 2 := by nlinarith [sq_nonneg (ravg (fun t : G =>
          ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖))]
      _ ≤ ravg (fun t => (_ ^ 2) ^ 2) := h2'
      _ = ravg (fun t => _ ^ 4) := ravg_congr fun _ => by ring
  calc D.lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4
      = (D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 := by ring
    _ ≤ (ravg (fun t : G => ‖avg (fun z : G × G =>
          multiplicativeDerivative (t, t) g' z * wKer f t z)‖)) ^ 4 :=
        pow_le_pow_left₀ hlhs_nn hle_norm 4
    _ ≤ ravg (fun t : G => ‖avg (fun z : G × G =>
          multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4) := hpow4_t
    _ ≤ ravg (fun t : G => boxNorm4' (multiplicativeDerivative (t, t) g)) := ravg_mono hupper
    _ = cubeAvg g := by unfold cubeAvg; exact ravg_congr fun t => (boxNorm4_eq_boxNorm4' _).symm

/-! #### 4.7 Existence of Spectral Coordinates (Lemma 3.1 + Appendix B) -/

/-- Exact rank of `P_mat f lam z` depends only on the diagonal `d = z.1 - z.2`. -/
@[category API, AMS 5 11]
private lemma P_mat_card_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] (f : G × G → ℂ) (lam : ℝ) (z : G × G) (h : G) :
    (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f (z + (h, h))).eigenvalues i)).card =
    (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card := by
  have htr : (P_mat f lam (z + (h, h))).trace = (P_mat f lam z).trace := by
    rw [P_mat_translate, Matrix.trace_mul_cycle,
      show (shiftMat h)ᴴ * shiftMat h = 1 from Unitary.coe_star_mul_self (shiftU h), Matrix.one_mul]
  rw [P_mat_trace_eq_card, P_mat_trace_eq_card] at htr
  exact Nat.cast_injective htr

/-- Fallback orthonormal frame `U_fallback` for `P_mat f lam z` built directly from its eigenbasis. -/
@[category API, AMS 5 11]
private lemma exists_orthonormal_U_of_P_mat {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] (f : G × G → ℂ) (lam : ℝ) (z : G × G) {r : ℕ}
    (hm : (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card ≤ r) :
    let m := (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card
    ∃ U : Matrix G (Fin r) ℂ,
      U * Uᴴ = P_mat f lam z ∧
      Uᴴ * U = Matrix.diagonal (fun k : Fin r => if k.val < m then (1 : ℂ) else 0) := by
  classical
  intro m
  let hA := A_mat_isHermitian f z
  let S : Finset G := Finset.univ.filter (fun i : G => lam < hA.eigenvalues i)
  let eS : Fin m ≃ {x : G // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let U : Matrix G (Fin r) ℂ := fun i k =>
    if hk : k.val < m then (hA.eigenvectorBasis (eS ⟨k.val, hk⟩).1).ofLp i else 0
  refine ⟨U, ?_, ?_⟩
  · apply matrix_eq_of_mulVec_eigenvectorBasis hA
    intro j
    have hP_j : P_mat f lam z *ᵥ (hA.eigenvectorBasis j).ofLp =
        ((if lam < hA.eigenvalues j then (1 : ℝ) else 0 : ℝ) : ℂ) • (hA.eigenvectorBasis j).ofLp := by
      unfold P_mat
      exact cfc_mulVec_of_mulVec_eq hA _ (by
        have := hA.mulVec_eigenvectorBasis j
        ext i; simpa [Complex.real_smul] using congr_fun this i)
    rw [hP_j, ← Matrix.mulVec_mulVec]
    have hUh_j : Uᴴ *ᵥ (hA.eigenvectorBasis j).ofLp = fun k : Fin r =>
        if hk : k.val < m then
          if (eS ⟨k.val, hk⟩).1 = j then (1 : ℂ) else 0
        else 0 := by
      ext k
      rw [Matrix.mulVec, dotProduct]
      by_cases hk : k.val < m
      · rw [dif_pos hk]
        have hsum : ∑ i : G, Uᴴ k i * (hA.eigenvectorBasis j).ofLp i =
            inner ℂ (hA.eigenvectorBasis (eS ⟨k.val, hk⟩).1) (hA.eigenvectorBasis j) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_apply]; dsimp only [U]
          rw [dif_pos hk, mul_comm]; rfl
        rw [hsum, orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
      · rw [dif_neg hk]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Matrix.conjTranspose_apply]; dsimp only [U]
        rw [dif_neg hk, star_zero, zero_mul]
    rw [hUh_j]
    by_cases hj : lam < hA.eigenvalues j
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      let idx : Fin m := eS.symm ⟨j, hjS⟩
      let k0 : Fin r := ⟨idx.val, lt_of_lt_of_le idx.isLt hm⟩
      ext i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k0]
      · have hk0 : k0.val < m := idx.isLt
        have heq : (eS ⟨k0.val, hk0⟩).1 = j := by
          have : (⟨k0.val, hk0⟩ : Fin m) = idx := Fin.ext rfl
          rw [this, Equiv.apply_symm_apply]
        simp [U, dif_pos hk0, heq, hj]
      · intro k _ hne
        by_cases hk : k.val < m
        · have hneq : (eS ⟨k.val, hk⟩).1 ≠ j := by
            intro h
            apply hne
            have h1 : eS ⟨k.val, hk⟩ = ⟨j, hjS⟩ := Subtype.ext h
            have h2 : (⟨k.val, hk⟩ : Fin m) = idx := by
              dsimp only [idx]; rw [← h1, Equiv.symm_apply_apply]
            exact Fin.ext (congr_arg (Fin.val : Fin m → ℕ) h2)
          simp [dif_pos hk, hneq]
        · simp [dif_neg hk]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · ext i
      rw [if_neg hj, Complex.ofReal_zero, zero_smul, Pi.zero_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < m
      · have hneq : (eS ⟨k.val, hk⟩).1 ≠ j := by
          intro h
          have hmem := (eS ⟨k.val, hk⟩).2
          rw [h] at hmem
          exact hj (Finset.mem_filter.mp hmem).2
        simp [dif_pos hk, hneq]
      · simp [dif_neg hk]
  · ext k l
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hk : k.val < m
    · by_cases hl : l.val < m
      · have hsum : ∑ i : G, Uᴴ k i * U i l =
            inner ℂ (hA.eigenvectorBasis (eS ⟨k.val, hk⟩).1) (hA.eigenvectorBasis (eS ⟨l.val, hl⟩).1) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_apply]; dsimp only [U]
          rw [dif_pos hk, dif_pos hl, mul_comm]; rfl
        rw [hsum, orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
        by_cases hkl : k = l
        · subst hkl; simp [hk]
        · have hne : (eS ⟨k.val, hk⟩).1 ≠ (eS ⟨l.val, hl⟩).1 := fun h =>
            hkl (Fin.ext (congr_arg (Fin.val : Fin m → ℕ) (eS.injective (Subtype.ext h))))
          simp [hkl, hne]
      · have hkl : k ≠ l := fun h => hl (h ▸ hk)
        rw [if_neg hkl]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [U, dif_neg hl]
    · have hzero : ∑ i : G, Uᴴ k i * U i l = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [Matrix.conjTranspose_apply]; dsimp only [U]
          rw [dif_neg hk, star_zero, zero_mul]
      rw [hzero]
      split_ifs <;> simp_all

/-- Off-diagonal entry bound `|G| * ‖P_mat f lam z i j‖ ≤ lam⁻¹`. -/
@[category API, AMS 5 11]
private lemma P_mat_entry_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (z : G × G) (i j : G) :
    (Fintype.card G : ℝ) * ‖P_mat f lam z i j‖ ≤ lam⁻¹ := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hid : P_mat f lam z i j = star (fun x => P_mat f lam z x i) ⬝ᵥ (fun x => P_mat f lam z x j) := by
    have h1 := congr_fun (congr_fun (P_mat_mul_self f lam z) i) j
    rw [← h1, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsym : P_mat f lam z i x = star (P_mat f lam z x i) := by
      have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq i) x
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hsym]; rfl
  have hcs : ‖P_mat f lam z i j‖ ^ 2 ≤
      (∑ x : G, ‖P_mat f lam z x i‖ ^ 2) * (∑ x : G, ‖P_mat f lam z x j‖ ^ 2) := by
    rw [hid, dotProduct]
    have h1 : ‖∑ x : G, star (P_mat f lam z x i) * P_mat f lam z x j‖ ≤
        ∑ x : G, ‖P_mat f lam z x i‖ * ‖P_mat f lam z x j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by rw [norm_mul, norm_star])
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : G => ‖P_mat f lam z x i‖)
      (fun x : G => ‖P_mat f lam z x j‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hcol_sq : ∀ k : G, ∑ x : G, ‖P_mat f lam z x k‖ ^ 2 = (P_mat f lam z k k).re := by
    intro k
    have h1 := congr_fun (congr_fun (P_mat_mul_self f lam z) k) k
    rw [← h1, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsym : P_mat f lam z k x = star (P_mat f lam z x k) := by
      have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq k) x
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hsym, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
  rw [hcol_sq i, hcol_sq j] at hcs
  have hi := P_mat_diag_le hf hlam z i
  have hj := P_mat_diag_le hf hlam z j
  have hi0 : 0 ≤ (P_mat f lam z i i).re := by rw [← hcol_sq i]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj0 : 0 ≤ (P_mat f lam z j j).re := by rw [← hcol_sq j]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : ((Fintype.card G : ℝ) * ‖P_mat f lam z i j‖) ^ 2 ≤ (lam⁻¹) ^ 2 := by
    calc ((Fintype.card G : ℝ) * ‖P_mat f lam z i j‖) ^ 2
        = (Fintype.card G : ℝ) ^ 2 * ‖P_mat f lam z i j‖ ^ 2 := by ring
      _ ≤ (Fintype.card G : ℝ) ^ 2 * ((P_mat f lam z i i).re * (P_mat f lam z j j).re) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((Fintype.card G : ℝ) * (P_mat f lam z i i).re) *
          ((Fintype.card G : ℝ) * (P_mat f lam z j j).re) := by ring
      _ ≤ lam⁻¹ * lam⁻¹ := mul_le_mul hi hj (mul_nonneg hNpos.le hj0) (inv_nonneg.mpr hlam.le)
      _ = (lam⁻¹) ^ 2 := by ring
  nlinarith [mul_nonneg hNpos.le (norm_nonneg (P_mat f lam z i j)), inv_nonneg.mpr hlam.le]

/-- Approximating any shifted kernel function `z ↦ wKer f t (z + (s, s))` by an `IsStep L0`
function with `L0` depending ONLY on `e`. -/
@[category API, AMS 5 11]
private lemma wKer_isStep_approx {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (t s : G) {e : ℝ} (he : 0 < e) :
    let q := Nat.ceil (4 / e ^ 2)
    let M := Nat.ceil (32 / e)
    let L0 := ((2 * M + 1) * (2 * M + 1)) ^ q
    ∃ w' : G × G → ℂ, (∀ z, ‖w' z‖ ≤ 1) ∧ IsStep L0 w' ∧
      ravg (fun z : G × G => ‖wKer f t (z + (s, s)) - w' z‖ ^ 2) ≤ e ^ 2 := by
  intro q M L0
  let u : (G × G) → G → ℂ := fun p a =>
    star (multiplicativeDerivative (t, t) f (a + s, p.2)) * multiplicativeDerivative (t, t) f (p.1, p.2)
  let v : (G × G) → G → ℂ := fun p b =>
    star (multiplicativeDerivative (t, t) f (p.1, b + s))
  have hmd : ∀ w, ‖multiplicativeDerivative (t, t) f w‖ ≤ 1 := fun w => by
    simp only [multiplicativeDerivative, norm_mul, norm_star]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
  have hu : ∀ p a, ‖u p a‖ ≤ 1 := fun p a => by
    simp only [u, norm_mul, norm_star]
    exact mul_le_one₀ (hmd _) (norm_nonneg _) (hmd _)
  have hv : ∀ p b, ‖v p b‖ ≤ 1 := fun p b => by
    simp only [v, norm_star]; exact hmd _
  obtain ⟨w', hw'_b, hw'_step, hw'_err⟩ := approx_prod_avg u v hu hv he
  refine ⟨w', hw'_b, hw'_step, ?_⟩
  have heq : ∀ z : G × G, wKer f t (z + (s, s)) = avg (fun p : G × G => u p z.1 * v p z.2) := by
    intro z; unfold wKer
    refine avg_congr fun p => ?_
    simp only [u, v, Prod.fst_add, Prod.snd_add]; ring
  simp_rw [heq]
  exact hw'_err

/-- Helper: Markov inequality on `ravg` for nonnegative real functions. -/
@[category API, AMS 5 11]
private lemma ravg_indicator_le_of_ravg_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) {c : ℝ} (hc : 0 < c) :
    ravg (fun ω => if c < X ω then (1 : ℝ) else 0) ≤ ravg X / c := by
  classical
  have hpt : ∀ ω, (if c < X ω then (1 : ℝ) else 0) ≤ X ω / c := by
    intro ω
    split_ifs with h
    · exact (one_le_div hc).mpr h.le
    · exact div_nonneg (hX ω) hc.le
  calc ravg (fun ω => if c < X ω then (1 : ℝ) else 0)
      ≤ ravg (fun ω => X ω / c) := ravg_mono hpt
    _ = ravg (fun ω => c⁻¹ * X ω) := ravg_congr fun ω => by ring
    _ = c⁻¹ * ravg X := ravg_const_mul _ _
    _ = ravg X / c := by ring

/-- Helper 1 for `spectral_coordinates`: sample `J` columns of `√|G| P_mat` so their average
rank-1 sum approximates `P_mat` in Frobenius norm with high probability. -/
@[category API, AMS 5 11]
private lemma spectral_sample_frame {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam B err : ℝ}
    (hlam : 0 < lam) (hlamB : lam⁻¹ ≤ B) (hB : 0 < B) (herr : 0 < err)
    {J : ℕ} (hJ : 0 < J) (hJ_ge : 4 * B ^ 2 / err ≤ (J : ℝ)) :
    ∃ ks : Fin J → G,
      ravg (fun z : G × G =>
        if frobNorm (((J : ℝ)⁻¹ : ℂ) • (∑ a : Fin J,
            Matrix.vecMulVec (fun i => (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i (ks a))
              (star (fun i => (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i (ks a)))) -
            P_mat f lam z) ≤ 1 / 2
        then (0 : ℝ) else 1) ≤ err := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let colVec : G × G → G → G → ℂ := fun z k i =>
    (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i k
  let rank1Col : G → (G × G) → Matrix G G ℂ := fun k z =>
    Matrix.vecMulVec (colVec z k) (star (colVec z k))
  have hrank1_frob : ∀ k z, frobSq (rank1Col k z) ≤ B ^ 2 := by
    intro k z
    have hnorm : ∑ i : G, ‖colVec z k i‖ ^ 2 ≤ B := by
      have h1 : ∑ i : G, ‖colVec z k i‖ ^ 2 = (Fintype.card G : ℝ) * (P_mat f lam z k k).re := by
        have hkk := congr_fun (congr_fun (P_mat_mul_self f lam z) k) k
        rw [← hkk, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym : P_mat f lam z k i = star (P_mat f lam z i k) := by
          have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq k) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        simp only [colVec, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hNpos.le, hsym]
        rw [mul_comm (star (P_mat f lam z i k)), mul_star_self_eq_norm_sq, Complex.ofReal_re]
      rw [h1]; exact (P_mat_diag_le hf hlam z k).trans hlamB
    have hfr : frobSq (rank1Col k z) = (∑ i : G, ‖colVec z k i‖ ^ 2) ^ 2 := by
      unfold frobSq rank1Col
      have h1 : ∀ i j : G, ‖Matrix.vecMulVec (colVec z k) (star (colVec z k)) i j‖ ^ 2 =
          ‖colVec z k i‖ ^ 2 * ‖colVec z k j‖ ^ 2 := fun i j => by
        rw [Matrix.vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow]
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfr]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hnorm 2
  have hrank1_avg : ravg (fun k : G => ravg (fun z : G × G => frobSq (rank1Col k z))) ≤ B ^ 2 :=
    (ravg_mono fun k => (ravg_mono fun z => hrank1_frob k z).trans (ravg_const _).le).trans
      (ravg_const _).le
  obtain ⟨ks, hks⟩ := hilbert_sample_matrix rank1Col hB hrank1_avg hJ
  have havg_rank1 : ∀ z, Matrix.of (fun i j => avg (fun k => rank1Col k z i j)) = P_mat f lam z := by
    intro z; ext i j
    simp only [Matrix.of_apply, avg, rank1Col, Matrix.vecMulVec_apply, Pi.star_apply, colVec,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
        (Fintype.card G : ℂ) := by exact_mod_cast Real.mul_self_sqrt hNpos.le
    have hfac : ∀ k : G, (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i k *
        ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (starRingEnd ℂ) (P_mat f lam z j k)) =
        (Fintype.card G : ℂ) * (P_mat f lam z i k * P_mat f lam z k j) := by
      intro k
      have hsym : (starRingEnd ℂ) (P_mat f lam z j k) = P_mat f lam z k j := by
        have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq k) j
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
      rw [hsym]
      calc _ = ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
            (P_mat f lam z i k * P_mat f lam z k j) := by ring
        _ = _ := by rw [hsqC]
    simp_rw [hfac, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
    have := congr_fun (congr_fun (P_mat_mul_self f lam z) i) j
    simpa [Matrix.mul_apply] using this
  let S_frame : G × G → Matrix G G ℂ := fun z =>
    ((J : ℝ)⁻¹ : ℂ) • ∑ a : Fin J, rank1Col (ks a) z
  have hS_frame_err : ravg (fun z : G × G => frobSq (S_frame z - P_mat f lam z)) ≤ B ^ 2 / (J : ℝ) := by
    have heq : ∀ z, S_frame z - P_mat f lam z =
        (J : ℂ)⁻¹ • (∑ a : Fin J, rank1Col (ks a) z) -
          Matrix.of (fun i j => avg (fun k => rank1Col k z i j)) := by
      intro z; rw [havg_rank1 z]; dsimp only [S_frame]; push_cast; rfl
    simp_rw [heq]; exact hks
  refine ⟨ks, ?_⟩
  have hle : ∀ z : G × G, (if frobNorm (S_frame z - P_mat f lam z) ≤ 1 / 2 then (0 : ℝ) else 1) ≤
      if (1 / 4 : ℝ) < frobSq (S_frame z - P_mat f lam z) then (1 : ℝ) else 0 := by
    intro z; by_cases hg : frobNorm (S_frame z - P_mat f lam z) ≤ 1 / 2
    · rw [if_pos hg]; split_ifs <;> norm_num
    · rw [if_neg hg]; unfold frobNorm at hg; push Not at hg
      have hgt : (1 / 4 : ℝ) < frobSq (S_frame z - P_mat f lam z) := by
        have h1 : (1 / 2 : ℝ) ^ 2 < (Real.sqrt (frobSq (S_frame z - P_mat f lam z))) ^ 2 := by nlinarith
        rw [Real.sq_sqrt (frobSq_nonneg _)] at h1; linarith
      rw [if_pos hgt]
  calc ravg (fun z : G × G => if frobNorm (S_frame z - P_mat f lam z) ≤ 1 / 2 then (0 : ℝ) else 1)
      ≤ ravg (fun z : G × G => if (1 / 4 : ℝ) < frobSq (S_frame z - P_mat f lam z) then (1 : ℝ) else 0) :=
        ravg_mono hle
    _ ≤ ravg (fun z : G × G => frobSq (S_frame z - P_mat f lam z)) / (1 / 4) :=
        ravg_indicator_le_of_ravg_le _ (fun _ => frobSq_nonneg _) (by norm_num)
    _ ≤ (B ^ 2 / (J : ℝ)) / (1 / 4) := div_le_div_of_nonneg_right hS_frame_err (by norm_num)
    _ = 4 * B ^ 2 / (J : ℝ) := by ring
    _ ≤ err := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hJ)]
        have h1 := (div_le_iff₀ herr).mp hJ_ge
        linarith

/-- Helper 2 for `spectral_coordinates`: sequentially choose `r` pivoted-GS thresholds in `[1/8, 1/4]`
avoiding all `gsResid` values within `(32 * Q_gs)⁻¹`. -/
@[category API, AMS 5 11]
private lemma spectral_choose_thresholds {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {J Q_gs : ℕ} (hQgs : 0 < Q_gs) (G_mat : Ω → Matrix (Fin J) (Fin J) ℂ) (r : ℕ) :
    ∃ τ : ℕ → ℝ,
      (∀ s < r, 1 / 8 ≤ τ s ∧ τ s ≤ 1 / 4) ∧
      ravg (fun z : Ω =>
        if ∀ s < r, ∀ j : Fin J, (32 * (Q_gs : ℝ))⁻¹ ≤ |gsResid (G_mat z) τ s j - τ s|
        then (0 : ℝ) else 1) ≤ (r : ℝ) * ((J : ℝ) / (Q_gs : ℝ)) := by
  classical
  let η_gs : ℝ := (32 * (Q_gs : ℝ))⁻¹
  have hexists_τ : ∀ k : ℕ, ∃ τ : ℕ → ℝ,
      (∀ s < k, 1 / 8 ≤ τ s ∧ τ s ≤ 1 / 4) ∧
      ravg (fun z : Ω =>
        if ∃ s < k, ∃ j : Fin J, |gsResid (G_mat z) τ s j - τ s| < η_gs then (1 : ℝ) else 0) ≤
        (k : ℝ) * ((J : ℝ) / (Q_gs : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 1 / 8, fun _ h => by omega, ?_⟩
      simp [ravg_const]
    | succ k ih =>
      obtain ⟨τ_prev, hτ_prev, hbad_prev⟩ := ih
      have hab : (1 / 8 : ℝ) < 1 / 4 := by norm_num
      obtain ⟨idx, ht_lo, ht_hi, ht_bad⟩ :=
        exists_grid_avoiding hab Q_gs hQgs J (fun z j => gsResid (G_mat z) τ_prev k j)
      let t_new : ℝ := 1 / 8 + (2 * (idx.val : ℝ) + 1) * ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ)))
      let τ_new : ℕ → ℝ := fun s => if s = k then t_new else τ_prev s
      have hrun_eq : ∀ (GM : Matrix (Fin J) (Fin J) ℂ) (s : ℕ), s ≤ k →
          gsRun GM τ_new s = gsRun GM τ_prev s := by
        intro GM s hs
        induction s with
        | zero => rfl
        | succ s ihs =>
          simp only [gsRun]
          rw [ihs (by omega)]
          have hτs : τ_new s = τ_prev s := if_neg (by omega)
          have hpiv : gsPickPivot GM (gsRun GM τ_prev s) τ_new s =
              gsPickPivot GM (gsRun GM τ_prev s) τ_prev s := by
            unfold gsPickPivot; simp [hτs]
          rw [hpiv]
      have hres_eq : ∀ (GM : Matrix (Fin J) (Fin J) ℂ) (s : ℕ), s ≤ k → ∀ j : Fin J,
          gsResid GM τ_new s j = gsResid GM τ_prev s j := by
        intro GM s hs j; unfold gsResid; rw [hrun_eq GM s hs]
      refine ⟨τ_new, ?_, ?_⟩
      · intro s hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
        · simp only [τ_new, if_neg (Nat.ne_of_lt hlt)]; exact hτ_prev s hlt
        · subst heq; simp only [τ_new, ↓reduceIte]; exact ⟨ht_lo, ht_hi⟩
      · have hη_eq : η_gs = ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ))) / 2 := by
          dsimp only [η_gs]; field_simp [(Nat.cast_pos.mpr hQgs).ne']; ring
        have hsub : ∀ z : Ω,
            (if ∃ s < k + 1, ∃ j : Fin J, |gsResid (G_mat z) τ_new s j - τ_new s| < η_gs then (1 : ℝ) else 0) ≤
            (if ∃ s < k, ∃ j : Fin J, |gsResid (G_mat z) τ_prev s j - τ_prev s| < η_gs then (1 : ℝ) else 0) +
            (if ∃ j : Fin J, |gsResid (G_mat z) τ_prev k j - t_new| ≤ ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ))) / 2
              then (1 : ℝ) else 0) := by
          intro z
          by_cases h1 : ∃ s < k + 1, ∃ j : Fin J, |gsResid (G_mat z) τ_new s j - τ_new s| < η_gs
          · rw [if_pos h1]
            obtain ⟨s, hs, j, hj⟩ := h1
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
            · have hp : ∃ s < k, ∃ j : Fin J, |gsResid (G_mat z) τ_prev s j - τ_prev s| < η_gs := by
                refine ⟨s, hlt, j, ?_⟩
                rw [hres_eq _ s (by omega) j, show τ_new s = τ_prev s from if_neg (by omega)] at hj
                exact hj
              rw [if_pos hp]; split_ifs <;> norm_num
            · subst s
              have hnow : ∃ j : Fin J, |gsResid (G_mat z) τ_prev k j - t_new| ≤
                  ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ))) / 2 := by
                refine ⟨j, ?_⟩
                rw [hres_eq _ k le_rfl j, show τ_new k = t_new from if_pos rfl, hη_eq] at hj
                exact hj.le
              rw [if_pos hnow]; split_ifs <;> norm_num
          · rw [if_neg h1]; split_ifs <;> norm_num
        calc ravg (fun z : Ω =>
              if ∃ s < k + 1, ∃ j : Fin J, |gsResid (G_mat z) τ_new s j - τ_new s| < η_gs then (1 : ℝ) else 0)
            ≤ ravg (fun z : Ω =>
                (if ∃ s < k, ∃ j : Fin J, |gsResid (G_mat z) τ_prev s j - τ_prev s| < η_gs then (1 : ℝ) else 0) +
                (if ∃ j : Fin J, |gsResid (G_mat z) τ_prev k j - t_new| ≤ ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ))) / 2
                  then (1 : ℝ) else 0)) := ravg_mono hsub
          _ = ravg (fun z : Ω =>
                if ∃ s < k, ∃ j : Fin J, |gsResid (G_mat z) τ_prev s j - τ_prev s| < η_gs then (1 : ℝ) else 0) +
              ravg (fun z : Ω =>
                if ∃ j : Fin J, |gsResid (G_mat z) τ_prev k j - t_new| ≤ ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ))) / 2
                  then (1 : ℝ) else 0) := ravg_add _ _
          _ ≤ (k : ℝ) * ((J : ℝ) / (Q_gs : ℝ)) + (J : ℝ) / (Q_gs : ℝ) := add_le_add hbad_prev ht_bad
          _ = ((k + 1 : ℕ) : ℝ) * ((J : ℝ) / (Q_gs : ℝ)) := by push_cast; ring
  obtain ⟨τ, hτ_b, hτ_bad⟩ := hexists_τ r
  refine ⟨τ, hτ_b, ?_⟩
  have heq : ∀ z : Ω,
      (if ∀ s < r, ∀ j : Fin J, η_gs ≤ |gsResid (G_mat z) τ s j - τ s| then (0 : ℝ) else 1) =
      if ∃ s < r, ∃ j : Fin J, |gsResid (G_mat z) τ s j - τ s| < η_gs then (1 : ℝ) else 0 := by
    intro z
    by_cases hg : ∀ s < r, ∀ j : Fin J, η_gs ≤ |gsResid (G_mat z) τ s j - τ s|
    · have hno : ¬ ∃ s < r, ∃ j : Fin J, |gsResid (G_mat z) τ s j - τ s| < η_gs := by
        push Not; exact hg
      rw [if_pos hg, if_neg hno]
    · have hex : ∃ s < r, ∃ j : Fin J, |gsResid (G_mat z) τ s j - τ s| < η_gs := by
        push Not at hg; exact hg
      rw [if_neg hg, if_pos hex]
  change ravg (fun z : Ω =>
    if ∀ s < r, ∀ j : Fin J, η_gs ≤ |gsResid (G_mat z) τ s j - τ s| then (0 : ℝ) else 1) ≤ _
  simp_rw [heq]; exact hτ_bad

@[category API, AMS 5 11]
private lemma ravg_sum {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] (s : Finset ι) (g : ι → Ω → ℝ) :
    ravg (fun z => ∑ i ∈ s, g i z) = ∑ i ∈ s, ravg (fun z => g i z) := by
  unfold ravg; rw [Finset.sum_comm, Finset.mul_sum]

open Classical in
/-- Helper 3 for `spectral_coordinates`: approximate a `(2 * J + 1) × (2 * J + 1)` table of
rescaled spectral-projection entries `|G| * P_mat f lam z (idx p) (idx q)` by an `IsStep L` table
within `ε_P` outside a bad set of measure `≤ p_spec + p_kern + p_w`. -/
@[category API, AMS 5 11]
private lemma spectral_approx_P_table {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam r0 ε_P ε_w ε_step p_spec p_kern p_w : ℝ}
    (hr0 : 0 < r0) (hlam_r0 : 0 < lam - r0)
    (hεP : 0 < ε_P) (hεw : 0 < ε_w) (hεw1 : ε_w ≤ 1) (hεstep : 0 < ε_step)
    {J M : ℕ} (hM : 0 < M)
    (ns : Fin M → G)
    (hns_frob : ravg (fun z : G × G =>
      frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ)) ≤ (M : ℝ)⁻¹)
    (hns_entry : ∀ z : G × G, (∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0) →
      ∀ i j : G,
        ‖(Fintype.card G : ℂ) * P_mat f lam z i j - approxPEntry hM f ns lam r0 z i j‖ ≤
          ((2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹) *
            frobNorm (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ))
    {Lψ_max Lϕ_max Mϕ_max : ℝ}
    (hLψ_pos : 0 < Lψ_max)
    (hLψ_le : (2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹ ≤ Lψ_max)
    (hLϕ_le : (2 * r0 * (lam - r0) ^ 2)⁻¹ + 2 * ((lam - r0) ^ 3)⁻¹ ≤ Lϕ_max)
    (hMϕ_le : ((lam - r0) ^ 2)⁻¹ ≤ Mϕ_max)
    (hεw_le : (Lϕ_max + 3 * Mϕ_max + 1) * ε_w ≤ ε_P / 2)
    (hspec_bad : ravg (fun z : G × G =>
      if ∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0 then (0 : ℝ) else 1) ≤ p_spec)
    (hM_ge : (2 * Lψ_max / ε_P) ^ 2 / (M : ℝ) ≤ p_kern)
    (hNw_ge : ((M * M + (2 * J + 1) * M : ℕ) : ℝ) * (ε_step ^ 2 / ε_w ^ 2) ≤ p_w)
    (idx : Fin (2 * J + 1) → G) :
    let q_st := Nat.ceil (4 / ε_step ^ 2)
    let M_st := Nat.ceil (32 / ε_step)
    let L0 := ((2 * M_st + 1) * (2 * M_st + 1)) ^ q_st
    let L := L0 ^ (M * M + (2 * J + 1) * M)
    ∃ (P' : G × G → Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ) (E_good : G × G → Prop),
      IsStep L P' ∧
      ravg (fun z : G × G => if E_good z then (0 : ℝ) else 1) ≤ p_spec + p_kern + p_w ∧
      ∀ z : G × G, E_good z → ∀ p q : Fin (2 * J + 1),
        ‖P' z p q - (Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q)‖ ≤ ε_P := by
  classical
  intro q_st M_st L0 L
  let N_w : ℕ := M * M + (2 * J + 1) * M
  let eNw : (Fin M × Fin M ⊕ Fin (2 * J + 1) × Fin M) ≃ Fin N_w :=
    (Fintype.equivFin _).trans (finCongr (by simp [N_w, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]))
  let tsOf : Fin N_w → G × G := fun w =>
    match eNw.symm w with
    | Sum.inl (a, b) => (ns b - ns a, ns a)
    | Sum.inr (p, a) => (idx p - ns a, ns a)
  have hstep_each : ∀ w : Fin N_w,
      ∃ fw : G × G → ℂ, (∀ z, ‖fw z‖ ≤ 1) ∧ IsStep L0 fw ∧
        ravg (fun z : G × G => ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw z‖ ^ 2) ≤ ε_step ^ 2 :=
    fun w => wKer_isStep_approx hf (tsOf w).1 (tsOf w).2 hεstep
  choose fw hfw_b hfw_step hfw_err using hstep_each
  let D' : G × G → Matrix (Fin M) (Fin M) ℂ := fun z a b =>
    ((M : ℝ)⁻¹ : ℂ) * fw (eNw (Sum.inl (a, b))) z
  let a' : G × G → Fin (2 * J + 1) → Fin M → ℂ := fun z p a =>
    (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * fw (eNw (Sum.inr (p, a))) z
  let P' : G × G → Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ := fun z p q =>
    approxPEntryRaw (D' z) (a' z p) (a' z q) lam r0
  have hP'_step : IsStep L P' := by
    have htuple : IsStep (L0 ^ Fintype.card (Fin N_w)) (fun z w => fw w z) := isStep_pi hfw_step
    have htuple' : IsStep L (fun z w => fw w z) := by simpa [L, N_w, Fintype.card_fin] using htuple
    refine isStep_map htuple' (fun vals p q =>
      approxPEntryRaw
        (fun a b => ((M : ℝ)⁻¹ : ℂ) * vals (eNw (Sum.inl (a, b))))
        (fun a => (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * vals (eNw (Sum.inr (p, a))))
        (fun a => (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * vals (eNw (Sum.inr (q, a))))
        lam r0)
  let E_spec : G × G → Prop := fun z => ∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0
  let E_kern : G × G → Prop := fun z =>
    frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ) ≤ (ε_P / (2 * Lψ_max)) ^ 2
  let E_w : G × G → Prop := fun z =>
    ∀ w : Fin N_w, ‖fw w z - wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2))‖ ≤ ε_w
  let E_good : G × G → Prop := fun z => E_spec z ∧ E_kern z ∧ E_w z
  have hprob_kern : ravg (fun z : G × G => if E_kern z then (0 : ℝ) else 1) ≤ p_kern := by
    have heq : ∀ z : G × G, (if E_kern z then (0 : ℝ) else 1) =
        if (ε_P / (2 * Lψ_max)) ^ 2 < frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ)
          then (1 : ℝ) else 0 := by
      intro z; by_cases h : E_kern z
      · rw [if_pos h, if_neg (not_lt.mpr h)]
      · rw [if_neg h, if_pos (not_le.mp h)]
    simp_rw [heq]
    calc ravg _ ≤ ravg (fun z : G × G => frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ)) /
          (ε_P / (2 * Lψ_max)) ^ 2 :=
          ravg_indicator_le_of_ravg_le _ (fun _ => frobSq_nonneg _) (by positivity)
      _ ≤ (M : ℝ)⁻¹ / (ε_P / (2 * Lψ_max)) ^ 2 := div_le_div_of_nonneg_right hns_frob (by positivity)
      _ = (2 * Lψ_max / ε_P) ^ 2 / (M : ℝ) := by field_simp [hεP.ne', hLψ_pos.ne', (Nat.cast_pos.mpr hM).ne']
      _ ≤ p_kern := hM_ge
  have hprob_w : ravg (fun z : G × G => if E_w z then (0 : ℝ) else 1) ≤ p_w := by
    have hpt : ∀ z : G × G, (if E_w z then (0 : ℝ) else 1) ≤
        ∑ w : Fin N_w, if ε_w ^ 2 < ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw w z‖ ^ 2
          then (1 : ℝ) else 0 := by
      intro z; by_cases h : E_w z
      · rw [if_pos h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · rw [if_neg h]; dsimp only [E_w] at h; push Not at h
        obtain ⟨w0, hw0⟩ := h
        have hgt : ε_w ^ 2 < ‖wKer f (tsOf w0).1 (z + ((tsOf w0).2, (tsOf w0).2)) - fw w0 z‖ ^ 2 := by
          rw [norm_sub_rev]; nlinarith [norm_nonneg (fw w0 z - wKer f (tsOf w0).1 (z + ((tsOf w0).2, (tsOf w0).2)))]
        calc (1 : ℝ) = if ε_w ^ 2 < ‖wKer f (tsOf w0).1 (z + ((tsOf w0).2, (tsOf w0).2)) - fw w0 z‖ ^ 2
              then 1 else 0 := (if_pos hgt).symm
          _ ≤ ∑ w : Fin N_w, if ε_w ^ 2 < ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw w z‖ ^ 2
              then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun w : Fin N_w => if ε_w ^ 2 < ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw w z‖ ^ 2
                  then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ w0)
    calc ravg (fun z : G × G => if E_w z then (0 : ℝ) else 1)
        ≤ ravg (fun z : G × G => ∑ w : Fin N_w,
            if ε_w ^ 2 < ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw w z‖ ^ 2
              then (1 : ℝ) else 0) := ravg_mono hpt
      _ = ∑ w : Fin N_w, ravg (fun z : G × G =>
            if ε_w ^ 2 < ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw w z‖ ^ 2
              then (1 : ℝ) else 0) := ravg_sum _ _
      _ ≤ ∑ _w : Fin N_w, (ε_step ^ 2 / ε_w ^ 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          exact (ravg_indicator_le_of_ravg_le _ (fun _ => sq_nonneg _) (sq_pos_of_pos hεw)).trans
            (div_le_div_of_nonneg_right (hfw_err w) (sq_nonneg _))
      _ = (N_w : ℝ) * (ε_step ^ 2 / ε_w ^ 2) := by simp
      _ ≤ p_w := hNw_ge
  refine ⟨P', E_good, hP'_step, ?_, ?_⟩
  · have hunion : ∀ z : G × G, (if E_good z then (0 : ℝ) else 1) ≤
        (if E_spec z then (0 : ℝ) else 1) + (if E_kern z then (0 : ℝ) else 1) +
        (if E_w z then (0 : ℝ) else 1) := by
      intro z; by_cases h1 : E_spec z <;> by_cases h2 : E_kern z <;> by_cases h3 : E_w z <;>
        simp [E_good, h1, h2, h3]
    have hdec : ravg (fun z : G × G => @ite ℝ (E_good z) (Classical.propDecidable _) 0 1) =
        ravg (fun z : G × G => if E_good z then (0 : ℝ) else 1) :=
      ravg_congr fun z => by split_ifs <;> rfl
    rw [hdec]
    calc ravg (fun z : G × G => if E_good z then (0 : ℝ) else 1)
        ≤ ravg (fun z : G × G => (if E_spec z then (0 : ℝ) else 1) +
            (if E_kern z then (0 : ℝ) else 1) + (if E_w z then (0 : ℝ) else 1)) := ravg_mono hunion
      _ = ravg (fun z : G × G => if E_spec z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if E_kern z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if E_w z then (0 : ℝ) else 1) := by rw [ravg_add, ravg_add]
      _ ≤ p_spec + p_kern + p_w := add_le_add (add_le_add hspec_bad hprob_kern) hprob_w
  · intro z ⟨hz_spec, hz_kern, hz_w⟩ p q
    have h1 : ‖(Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q) -
        approxPEntry hM f ns lam r0 z (idx p) (idx q)‖ ≤ ε_P / 2 := by
      have hke := hns_entry z hz_spec (idx p) (idx q)
      have hfn : frobNorm (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ) ≤
          ε_P / (2 * Lψ_max) := by
        rw [frobNorm, ← Real.sqrt_sq (by positivity : 0 ≤ ε_P / (2 * Lψ_max))]
        exact Real.sqrt_le_sqrt hz_kern
      calc ‖(Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q) -
            approxPEntry hM f ns lam r0 z (idx p) (idx q)‖
          ≤ ((2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹) *
              frobNorm (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ) := hke
        _ ≤ Lψ_max * (ε_P / (2 * Lψ_max)) := mul_le_mul hLψ_le hfn (frobNorm_nonneg _) hLψ_pos.le
        _ = ε_P / 2 := by field_simp [hLψ_pos.ne']
    have h2 : ‖P' z p q - approxPEntry hM f ns lam r0 z (idx p) (idx q)‖ ≤ ε_P / 2 := by
      rw [← approxPEntryRaw_eq_approxPEntry hM f ns lam r0 z (idx p) (idx q)]
      have hai : ∀ k : Fin M, ‖a_samp f ns z (idx p) k‖ ≤ (Real.sqrt (M : ℝ))⁻¹ := fun k => by
        simp only [a_samp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_wKer_le_one hf _ _)
      have haj : ∀ k : Fin M, ‖a_samp f ns z (idx q) k‖ ≤ (Real.sqrt (M : ℝ))⁻¹ := fun k => by
        simp only [a_samp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_wKer_le_one hf _ _)
      have hDD' : ∀ a b : Fin M, ‖D' z a b - D_samp f ns z a b‖ ≤ (M : ℝ)⁻¹ * ε_w := fun a b => by
        have hsub : D' z a b - D_samp f ns z a b =
            ((M : ℝ)⁻¹ : ℂ) * (fw (eNw (Sum.inl (a, b))) z -
              wKer f (ns b - ns a) (z + (ns a, ns a))) := by
          dsimp only [D', D_samp]; ring
        rw [hsub, norm_mul, show ((M : ℝ)⁻¹ : ℂ) = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hw := hz_w (eNw (Sum.inl (a, b)))
        simp only [tsOf, Equiv.symm_apply_apply] at hw
        exact mul_le_mul_of_nonneg_left hw (by positivity)
      have hai' : ∀ a : Fin M, ‖a' z p a - a_samp f ns z (idx p) a‖ ≤ (Real.sqrt (M : ℝ))⁻¹ * ε_w := fun a => by
        have hsub : a' z p a - a_samp f ns z (idx p) a =
            (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * (fw (eNw (Sum.inr (p, a))) z -
              wKer f (idx p - ns a) (z + (ns a, ns a))) := by
          dsimp only [a', a_samp]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have hw := hz_w (eNw (Sum.inr (p, a)))
        simp only [tsOf, Equiv.symm_apply_apply] at hw
        exact mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have haj' : ∀ a : Fin M, ‖a' z q a - a_samp f ns z (idx q) a‖ ≤ (Real.sqrt (M : ℝ))⁻¹ * ε_w := fun a => by
        have hsub : a' z q a - a_samp f ns z (idx q) a =
            (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * (fw (eNw (Sum.inr (q, a))) z -
              wKer f (idx q - ns a) (z + (ns a, ns a))) := by
          dsimp only [a', a_samp]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have hw := hz_w (eNw (Sum.inr (q, a)))
        simp only [tsOf, Equiv.symm_apply_apply] at hw
        exact mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hraw := norm_approxPEntryRaw_sub_le hM hr0 hlam_r0
        (D_samp f ns z) (D' z) (D_samp_isHermitian hM f ns z)
        (a_samp f ns z (idx p)) (a' z p) (a_samp f ns z (idx q)) (a' z q)
        hεw.le hai haj hDD' hai' haj'
      have hMϕ_nn : 0 ≤ ((lam - r0) ^ 2)⁻¹ := by positivity
      calc ‖P' z p q - approxPEntryRaw (D_samp f ns z) (a_samp f ns z (idx p)) (a_samp f ns z (idx q)) lam r0‖
          ≤ (((2 * r0 * (lam - r0) ^ 2)⁻¹ + 2 * ((lam - r0) ^ 3)⁻¹) +
              ((lam - r0) ^ 2)⁻¹ * (2 + ε_w)) * ε_w := hraw
        _ ≤ (Lϕ_max + 3 * Mϕ_max + 1) * ε_w :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hLϕ_le, hMϕ_le, hεw1, hMϕ_nn]) hεw.le
        _ ≤ ε_P / 2 := hεw_le
    have htri : P' z p q - (Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q) =
        (P' z p q - approxPEntry hM f ns lam r0 z (idx p) (idx q)) -
        ((Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q) -
          approxPEntry hM f ns lam r0 z (idx p) (idx q)) := by ring
    rw [htri]; exact (norm_sub_le _ _).trans (by linarith only [h1, h2])

open Classical in
/-- Helper 4 for `spectral_coordinates`: given a `(2 * J + 1) × (2 * J + 1)` step-approximated
kernel table `P'_h` for `{ks a} ∪ {ks a + h}`, construct the unitary step approximant `σ_h`
of `σ h` with `L²` Frobenius error `≤ ζ²`. -/
@[category API, AMS 5 11]
private lemma spectral_build_σ_tilde {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam B ζ ζ' M_bad A_gs C_gs D_gs η_gs ε_P K_sig : ℝ}
    {r J L : ℕ}
    (hlam : 0 < lam) (hlamB : lam⁻¹ ≤ B) (hB : 0 < B)
    (hζ'_pos : 0 < ζ') (hζ'_le : ζ' ≤ ζ)
    (hMbad_pos : 0 < M_bad) (hMbad_r : 4 * (r : ℝ) ≤ M_bad)
    (hA_gs : 0 < A_gs) (hC_gs : 0 < C_gs) (hη_gs : 0 < η_gs)
    (hεP_pos : 0 < ε_P) (hεP_le1 : ε_P ≤ 1) (hεP_gs : D_gs * ε_P < η_gs)
    (hKsig_def : C_gs * A_gs * B + (A_gs + C_gs) * C_gs * B + (A_gs + C_gs) ^ 2 ≤ K_sig)
    (hε_sig : (r : ℝ) * K_sig * ε_P ≤ ζ' / 6)
    (ks : Fin J → G) (τ : ℕ → ℝ) (hτ_lo : ∀ s < r, 1 / 8 ≤ τ s)
    (m_rank : G → ℕ)
    (U : G × G → Matrix G (Fin r) ℂ)
    (σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (hσ_def : ∀ h z, (σ h z : Matrix (Fin r) (Fin r) ℂ) =
      (U (z + (h, h)))ᴴ * shiftMat h * U z +
        (1 - Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0)))
    (goodFrame : G × G → Prop)
    (hbadFrame : ravg (fun z : G × G => if goodFrame z then (0 : ℝ) else 1) ≤ ζ' ^ 2 / (10 * M_bad))
    (hU_good : ∀ z, goodFrame z →
      (∀ i s, U z i s = ∑ a : Fin J,
        gsCoeff (fun a b => (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)) τ s.val a *
          ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i (ks a))) ∧
      (∀ s < r, (gsPivot (fun a b => (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)) τ s).isSome ↔
        s < m_rank (z.1 - z.2)))
    (goodGS : G × G → Prop)
    (hgoodGS_def : ∀ z, goodGS z → ∀ s < r, ∀ j : Fin J,
      η_gs ≤ |gsResid (fun a b => (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)) τ s j - τ s|)
    (hbadGS : ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) ≤ ζ' ^ 2 / (10 * M_bad))
    (hgs_lip : ∀ (G0 G' : Matrix (Fin J) (Fin J) ℂ) (τ' : ℕ → ℝ) (η ε : ℝ),
      (∀ s < r, 1 / 8 ≤ τ' s) → (∀ i j, ‖G0 i j‖ ≤ B) → 0 ≤ ε → ε ≤ 1 →
      (∀ i j, ‖G' i j - G0 i j‖ ≤ ε) → 0 < η → D_gs * ε < η →
      (∀ s < r, ∀ j : Fin J, η ≤ |gsResid G0 τ' s j - τ' s|) →
      (∀ s < r, ∑ j : Fin J, ‖gsCoeff G0 τ' s j‖ ≤ A_gs) ∧
      (∀ s < r, gsPivot G' τ' s = gsPivot G0 τ' s) ∧
      (∀ s < r, ∑ j : Fin J, ‖gsCoeff G' τ' s j - gsCoeff G0 τ' s j‖ ≤ C_gs * ε))
    (h : G)
    (P'_h : G × G → Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ)
    (E_h : G × G → Prop)
    (hP'_h_step : IsStep L P'_h)
    (hE_h_prob : ravg (fun z : G × G => if E_h z then (0 : ℝ) else 1) ≤ 2 * ζ' ^ 2 / (5 * M_bad))
    (hP'_h_acc : ∀ z, E_h z → ∀ p q : Fin (2 * J + 1),
      let idx_h : Fin (2 * J + 1) → G := fun u =>
        if hu : u.val < J then ks ⟨u.val, hu⟩
        else if hu2 : u.val < 2 * J then ks ⟨u.val - J, by omega⟩ + h
        else 0
      ‖P'_h z p q - (Fintype.card G : ℂ) * P_mat f lam z (idx_h p) (idx_h q)‖ ≤ ε_P) :
    ∃ σ_h : G × G → Matrix.unitaryGroup (Fin r) ℂ,
      IsStep L σ_h ∧
      ravg (fun z : G × G =>
        frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let G_mat : G × G → Matrix (Fin J) (Fin J) ℂ := fun z a b =>
    (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)
  let colVec : G × G → G → G → ℂ := fun z k i =>
    (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i k
  have hG_mat_bound : ∀ z a b, ‖G_mat z a b‖ ≤ B := fun z a b => by
    dsimp only [G_mat]; rw [norm_mul, Complex.norm_natCast]
    exact (P_mat_entry_le hf hlam z (ks a) (ks b)).trans hlamB
  let buildRaw : (Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ) → Matrix (Fin r) (Fin r) ℂ := fun tbl =>
    let G0 : Matrix (Fin J) (Fin J) ℂ := fun a b => tbl ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    let G1 : Matrix (Fin J) (Fin J) ℂ := fun a b => tbl ⟨J + a.val, by omega⟩ ⟨J + b.val, by omega⟩
    fun s t =>
      if (gsPivot G0 τ s.val).isSome ∧ (gsPivot G0 τ t.val).isSome then
        ∑ a : Fin J, ∑ b : Fin J,
          star (gsCoeff G1 τ s.val a) * gsCoeff G0 τ t.val b *
            tbl ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩
      else if s = t then 1 else 0
  let σ_h : G × G → Matrix.unitaryGroup (Fin r) ℂ := fun z => nearestUnitary (buildRaw (P'_h z))
  refine ⟨σ_h, isStep_map hP'_h_step (fun tbl => nearestUnitary (buildRaw tbl)), ?_⟩
  have hP_shift_entry : ∀ z (i j : G),
      P_mat f lam (z + (h, h)) i j = P_mat f lam z (i + h) (j + h) := by
    intro z i j
    rw [P_mat_translate, Matrix.mul_apply, Finset.sum_eq_single (j + h)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (i + h)]
      · simp [shiftMat, Matrix.conjTranspose_apply]
      · intro k _ hk; simp [shiftMat, hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk; simp [shiftMat, Matrix.conjTranspose_apply, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hσ_exact : ∀ z : G × G, goodFrame z → goodFrame (z + (h, h)) →
      ∀ s t : Fin r,
        (σ h z : Matrix (Fin r) (Fin r) ℂ) s t =
        if (gsPivot (G_mat z) τ s.val).isSome ∧ (gsPivot (G_mat z) τ t.val).isSome then
          ∑ a : Fin J, ∑ b : Fin J,
            star (gsCoeff (G_mat (z + (h, h))) τ s.val a) * gsCoeff (G_mat z) τ t.val b *
              ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b))
        else if s = t then 1 else 0 := by
    intro z hgf hgf_h s t
    have hact_s : (gsPivot (G_mat z) τ s.val).isSome ↔ s.val < m_rank (z.1 - z.2) :=
      (hU_good z hgf).2 s.val s.isLt
    have hact_t : (gsPivot (G_mat z) τ t.val).isSome ↔ t.val < m_rank (z.1 - z.2) :=
      (hU_good z hgf).2 t.val t.isLt
    have hcoeff_none : ∀ (w : G × G) (k : Fin r), goodFrame w → ¬ (k.val < m_rank (w.1 - w.2)) →
        gsCoeff (G_mat w) τ k.val = 0 := by
      intro w k hgw hnk
      have hnot : ¬ (gsPivot (G_mat w) τ k.val).isSome := by
        rw [(hU_good w hgw).2 k.val k.isLt]; exact hnk
      exact gsCoeff_eq_none _ _ (Option.not_isSome_iff_eq_none.mp hnot)
    have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
    have hV_entry : ((U (z + (h, h)))ᴴ * shiftMat h * U z) s t =
        ∑ a : Fin J, ∑ b : Fin J,
          star (gsCoeff (G_mat (z + (h, h))) τ s.val a) * gsCoeff (G_mat z) τ t.val b *
            ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)) := by
      have hcol_ip : ∀ a b : Fin J,
          star (colVec (z + (h, h)) (ks a)) ⬝ᵥ (shiftMat h *ᵥ colVec z (ks b)) =
          (Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b) := by
        intro a b
        rw [dotProduct]
        have h1 := congr_fun (congr_fun (P_mat_mul_self f lam z) (ks a + h)) (ks b)
        rw [← h1, Matrix.mul_apply, Finset.mul_sum]
        let e : G ≃ G := Equiv.addRight h
        conv_rhs => rw [← Fintype.sum_equiv e _ _ (fun i => rfl)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [shiftMat_mulVec]
        simp only [e, Equiv.coe_addRight, colVec, Pi.star_apply, star_mul', Complex.star_def,
          Complex.conj_ofReal, hP_shift_entry]
        have hsym : (starRingEnd ℂ) (P_mat f lam z (i + h) (ks a + h)) =
            P_mat f lam z (ks a + h) (i + h) := by
          have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq (ks a + h)) (i + h)
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
        have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
            (Fintype.card G : ℂ) := by exact_mod_cast Real.mul_self_sqrt hNpos.le
        rw [hsym]
        calc (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z (ks a + h) (i + h) *
              ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z (i + h) (ks b))
            = ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
              (P_mat f lam z (ks a + h) (i + h) * P_mat f lam z (i + h) (ks b)) := by ring
          _ = _ := by rw [hsqC]
      have hU1 := (hU_good (z + (h, h)) hgf_h).1
      have hU0 := (hU_good z hgf).1
      calc ((U (z + (h, h)))ᴴ * shiftMat h * U z) s t
          = ∑ i : G, (U (z + (h, h)))ᴴ s i * (shiftMat h *ᵥ (fun x => U z x t)) i := by
            rw [Matrix.mul_assoc, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
        _ = ∑ a : Fin J, ∑ b : Fin J,
              star (gsCoeff (G_mat (z + (h, h))) τ s.val a) * gsCoeff (G_mat z) τ t.val b *
                (star (colVec (z + (h, h)) (ks a)) ⬝ᵥ (shiftMat h *ᵥ colVec z (ks b))) := by
            have hshift_U : ∀ i : G, (shiftMat h *ᵥ (fun x => U z x t)) i =
                ∑ b : Fin J, gsCoeff (G_mat z) τ t.val b * (shiftMat h *ᵥ colVec z (ks b)) i := by
              intro i; simp only [shiftMat_mulVec, hU0, G_mat, colVec]
            have hstar_U : ∀ i : G, (U (z + (h, h)))ᴴ s i =
                ∑ a : Fin J, star (gsCoeff (G_mat (z + (h, h))) τ s.val a) *
                  star (colVec (z + (h, h)) (ks a) i) := by
              intro i
              rw [Matrix.conjTranspose_apply, hU1, star_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [star_mul', mul_comm]
            simp_rw [hshift_U, hstar_U, Finset.sum_mul, Finset.mul_sum, dotProduct, Pi.star_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ = _ := by simp_rw [hcol_ip]
    rw [hσ_def h z, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, hV_entry]
    by_cases hs : s.val < m_rank (z.1 - z.2)
    · by_cases ht : t.val < m_rank (z.1 - z.2)
      · conv_rhs => rw [if_pos ⟨hact_s.mpr hs, hact_t.mpr ht⟩]
        by_cases hst : s = t
        · subst hst; simp [hs]
        · simp [hst]
      · conv_rhs => rw [if_neg (fun h' => ht (hact_t.mp h'.2))]
        have hst : s ≠ t := fun h' => ht (h' ▸ hs)
        rw [if_neg hst, if_neg hst, sub_self, add_zero, hcoeff_none z t hgf ht]
        simp
    · conv_rhs => rw [if_neg (fun h' => hs (hact_s.mp h'.1))]
      have hzero : gsCoeff (G_mat (z + (h, h))) τ s.val = 0 :=
        hcoeff_none (z + (h, h)) s hgf_h (by rw [hd]; exact hs)
      rw [hzero]; simp only [Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
      by_cases hst : s = t
      · subst hst; simp [hs]
      · simp [hst]
  have hpt : ∀ z : G × G,
      frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤
      ζ' ^ 2 / 5 + M_bad * ((if goodFrame z then (0 : ℝ) else 1) +
        (if goodFrame (z + (h, h)) then (0 : ℝ) else 1) +
        (if goodGS z then (0 : ℝ) else 1) +
        (if goodGS (z + (h, h)) then (0 : ℝ) else 1) +
        (if E_h z then (0 : ℝ) else 1)) := by
    intro z
    by_cases hall : goodFrame z ∧ goodFrame (z + (h, h)) ∧ goodGS z ∧ goodGS (z + (h, h)) ∧ E_h z
    · obtain ⟨hgf, hgf_h, hggs, hggs_h, heh⟩ := hall
      let G0' : Matrix (Fin J) (Fin J) ℂ := fun a b => P'_h z ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      let G1' : Matrix (Fin J) (Fin J) ℂ := fun a b => P'_h z ⟨J + a.val, by omega⟩ ⟨J + b.val, by omega⟩
      have hG0_acc : ∀ a b : Fin J, ‖G0' a b - G_mat z a b‖ ≤ ε_P := fun a b => by
        have := hP'_h_acc z heh ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        dsimp only at this
        simpa [G0', G_mat, a.isLt, b.isLt] using this
      have hG1_acc : ∀ a b : Fin J, ‖G1' a b - G_mat (z + (h, h)) a b‖ ≤ ε_P := fun a b => by
        have ha1 : ¬ (J + a.val < J) := by omega
        have ha2 : J + a.val < 2 * J := by omega
        have hb1 : ¬ (J + b.val < J) := by omega
        have hb2 : J + b.val < 2 * J := by omega
        have := hP'_h_acc z heh ⟨J + a.val, by omega⟩ ⟨J + b.val, by omega⟩
        dsimp only at this
        simpa [G1', G_mat, ha1, ha2, hb1, hb2, hP_shift_entry] using this
      obtain ⟨hA0, hpiv0, hC0⟩ := hgs_lip (G_mat z) G0' τ η_gs ε_P
        hτ_lo (hG_mat_bound z) hεP_pos.le hεP_le1 hG0_acc hη_gs hεP_gs (hgoodGS_def z hggs)
      obtain ⟨hA1, _, hC1⟩ := hgs_lip (G_mat (z + (h, h))) G1' τ η_gs ε_P
        hτ_lo (hG_mat_bound (z + (h, h))) hεP_pos.le hεP_le1 hG1_acc hη_gs hεP_gs (hgoodGS_def _ hggs_h)
      have hA1' : ∀ s < r, ∑ a : Fin J, ‖gsCoeff G1' τ s a‖ ≤ A_gs + C_gs := fun s hs => by
        calc ∑ a : Fin J, ‖gsCoeff G1' τ s a‖
            ≤ ∑ a : Fin J, (‖gsCoeff (G_mat (z + (h, h))) τ s a‖ +
                ‖gsCoeff G1' τ s a - gsCoeff (G_mat (z + (h, h))) τ s a‖) :=
              Finset.sum_le_sum fun a _ => by
                have : gsCoeff G1' τ s a = gsCoeff (G_mat (z + (h, h))) τ s a +
                    (gsCoeff G1' τ s a - gsCoeff (G_mat (z + (h, h))) τ s a) := by ring
                conv_lhs => rw [this]
                exact norm_add_le _ _
          _ = (∑ a : Fin J, ‖gsCoeff (G_mat (z + (h, h))) τ s a‖) +
              (∑ a : Fin J, ‖gsCoeff G1' τ s a - gsCoeff (G_mat (z + (h, h))) τ s a‖) :=
              Finset.sum_add_distrib
          _ ≤ A_gs + C_gs * ε_P := add_le_add (hA1 s hs) (hC1 s hs)
          _ ≤ A_gs + C_gs := by nlinarith only [hC_gs, hεP_le1]
      have hA0' : ∀ s < r, ∑ b : Fin J, ‖gsCoeff G0' τ s b‖ ≤ A_gs + C_gs := fun s hs => by
        calc ∑ b : Fin J, ‖gsCoeff G0' τ s b‖
            ≤ ∑ b : Fin J, (‖gsCoeff (G_mat z) τ s b‖ +
                ‖gsCoeff G0' τ s b - gsCoeff (G_mat z) τ s b‖) :=
              Finset.sum_le_sum fun b _ => by
                have : gsCoeff G0' τ s b = gsCoeff (G_mat z) τ s b +
                    (gsCoeff G0' τ s b - gsCoeff (G_mat z) τ s b) := by ring
                conv_lhs => rw [this]
                exact norm_add_le _ _
          _ = (∑ b : Fin J, ‖gsCoeff (G_mat z) τ s b‖) +
              (∑ b : Fin J, ‖gsCoeff G0' τ s b - gsCoeff (G_mat z) τ s b‖) :=
              Finset.sum_add_distrib
          _ ≤ A_gs + C_gs * ε_P := add_le_add (hA0 s hs) (hC0 s hs)
          _ ≤ A_gs + C_gs := by nlinarith only [hC_gs, hεP_le1]
      have hent_err : ∀ s t : Fin r,
          ‖buildRaw (P'_h z) s t - (σ h z : Matrix (Fin r) (Fin r) ℂ) s t‖ ≤ K_sig * ε_P := by
        intro s t
        rw [hσ_exact z hgf hgf_h s t]
        dsimp only [buildRaw]
        rw [hpiv0 s.val s.isLt, hpiv0 t.val t.isLt]
        split_ifs with hact
        · rw [← Finset.sum_sub_distrib]
          have hcross_acc : ∀ a b : Fin J,
              ‖P'_h z ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩ -
                (Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)‖ ≤ ε_P := by
            intro a b
            have ha1 : ¬ (J + a.val < J) := by omega
            have ha2 : J + a.val < 2 * J := by omega
            have := hP'_h_acc z heh ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩
            dsimp only at this
            simpa [ha1, ha2, b.isLt] using this
          have hcross_bd : ∀ a b : Fin J,
              ‖(Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)‖ ≤ B := fun a b => by
            rw [norm_mul, Complex.norm_natCast]
            exact (P_mat_entry_le hf hlam z (ks a + h) (ks b)).trans hlamB
          calc ‖∑ a : Fin J, (∑ b : Fin J, star (gsCoeff G1' τ s.val a) * gsCoeff G0' τ t.val b *
                  P'_h z ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩ -
                ∑ b : Fin J, star (gsCoeff (G_mat (z + (h, h))) τ s.val a) * gsCoeff (G_mat z) τ t.val b *
                  ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)))‖
              ≤ ∑ a : Fin J, ∑ b : Fin J,
                  (‖gsCoeff G1' τ s.val a - gsCoeff (G_mat (z + (h, h))) τ s.val a‖ *
                    ‖gsCoeff (G_mat z) τ t.val b‖ * B +
                  ‖gsCoeff G1' τ s.val a‖ *
                    ‖gsCoeff G0' τ t.val b - gsCoeff (G_mat z) τ t.val b‖ * B +
                  ‖gsCoeff G1' τ s.val a‖ * ‖gsCoeff G0' τ t.val b‖ * ε_P) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
                rw [← Finset.sum_sub_distrib]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
                have htel : star (gsCoeff G1' τ s.val a) * gsCoeff G0' τ t.val b *
                      P'_h z ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩ -
                    star (gsCoeff (G_mat (z + (h, h))) τ s.val a) * gsCoeff (G_mat z) τ t.val b *
                      ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)) =
                    star (gsCoeff G1' τ s.val a - gsCoeff (G_mat (z + (h, h))) τ s.val a) *
                      gsCoeff (G_mat z) τ t.val b *
                      ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)) +
                    star (gsCoeff G1' τ s.val a) *
                      (gsCoeff G0' τ t.val b - gsCoeff (G_mat z) τ t.val b) *
                      ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)) +
                    star (gsCoeff G1' τ s.val a) * gsCoeff G0' τ t.val b *
                      (P'_h z ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩ -
                        (Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)) := by
                  rw [star_sub]; ring
                rw [htel]
                refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
                · rw [norm_mul, norm_mul, norm_star]
                  exact mul_le_mul_of_nonneg_left (hcross_bd a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                · rw [norm_mul, norm_mul, norm_star]
                  exact mul_le_mul_of_nonneg_left (hcross_bd a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                · rw [norm_mul, norm_mul, norm_star]
                  exact mul_le_mul_of_nonneg_left (hcross_acc a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = (∑ a : Fin J, ‖gsCoeff G1' τ s.val a - gsCoeff (G_mat (z + (h, h))) τ s.val a‖) *
                  (∑ b : Fin J, ‖gsCoeff (G_mat z) τ t.val b‖) * B +
                (∑ a : Fin J, ‖gsCoeff G1' τ s.val a‖) *
                  (∑ b : Fin J, ‖gsCoeff G0' τ t.val b - gsCoeff (G_mat z) τ t.val b‖) * B +
                (∑ a : Fin J, ‖gsCoeff G1' τ s.val a‖) *
                  (∑ b : Fin J, ‖gsCoeff G0' τ t.val b‖) * ε_P := by
                simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            _ ≤ (C_gs * ε_P) * A_gs * B + (A_gs + C_gs) * (C_gs * ε_P) * B +
                (A_gs + C_gs) * (A_gs + C_gs) * ε_P := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hC1 s.val s.isLt) (hA0 t.val t.isLt)
                      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) hB.le
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hA1' s.val s.isLt) (hC0 t.val t.isLt)
                      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) hB.le
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hA1' s.val s.isLt) (hA0' t.val t.isLt)
                      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) hεP_pos.le
            _ ≤ K_sig * ε_P := by nlinarith only [hKsig_def, hεP_pos]
        all_goals
          simp only [sub_self, norm_zero]
          have hK0 : 0 ≤ K_sig := le_trans (by positivity) hKsig_def
          exact mul_nonneg hK0 hεP_pos.le
      have hnear := frobNorm_nearestUnitary_sub_le (buildRaw (P'_h z)) (σ h z)
      have hraw_sq : frobSq (buildRaw (P'_h z) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤
          ((r : ℝ) * K_sig * ε_P) ^ 2 := by
        unfold frobSq
        calc ∑ s : Fin r, ∑ t : Fin r, ‖buildRaw (P'_h z) s t - (σ h z : Matrix (Fin r) (Fin r) ℂ) s t‖ ^ 2
            ≤ ∑ _s : Fin r, ∑ _t : Fin r, (K_sig * ε_P) ^ 2 :=
              Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
                pow_le_pow_left₀ (norm_nonneg _) (hent_err s t) 2
          _ = ((r : ℝ) * K_sig * ε_P) ^ 2 := by simp; ring
      have hsq_le : frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤
          ζ' ^ 2 / 5 := by
        have h1 : frobNorm ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ^ 2 ≤
            4 * frobNorm (buildRaw (P'_h z) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ^ 2 := by
          have hnn1 := frobNorm_nonneg ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))
          have hnn2 := frobNorm_nonneg (buildRaw (P'_h z) - (σ h z : Matrix (Fin r) (Fin r) ℂ))
          nlinarith only [hnear, hnn1, hnn2]
        rw [frobNorm, frobNorm, Real.sq_sqrt (frobSq_nonneg _), Real.sq_sqrt (frobSq_nonneg _)] at h1
        have hK0 : 0 ≤ K_sig := le_trans (by positivity) hKsig_def
        have h2 : ((r : ℝ) * K_sig * ε_P) ^ 2 ≤ (ζ' / 6) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hε_sig 2
        nlinarith only [h1, hraw_sq, h2, sq_nonneg ζ']
      exact hsq_le.trans (by simp [hgf, hgf_h, hggs, hggs_h, heh])
    · have hworst : frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤ M_bad := by
        have hu_sq : ∀ W : Matrix.unitaryGroup (Fin r) ℂ, frobSq (W : Matrix (Fin r) (Fin r) ℂ) = (r : ℝ) := by
          intro W
          rw [frobSq_eq_trace_re,
            show (W : Matrix (Fin r) (Fin r) ℂ)ᴴ * (W : Matrix (Fin r) (Fin r) ℂ) = 1 from
              Unitary.coe_star_mul_self W]
          simp [Matrix.trace]
        have htri : frobNorm ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤
            frobNorm (σ_h z : Matrix (Fin r) (Fin r) ℂ) + frobNorm (σ h z : Matrix (Fin r) (Fin r) ℂ) := by
          have : (σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ) =
              (σ_h z : Matrix (Fin r) (Fin r) ℂ) + (-(σ h z : Matrix (Fin r) (Fin r) ℂ)) := by abel
          rw [this]
          refine (frobNorm_add_le _ _).trans (add_le_add le_rfl ?_)
          unfold frobNorm frobSq; simp only [Matrix.neg_apply, norm_neg, le_rfl]
        have hsq : frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤ 4 * (r : ℝ) := by
          have hf1 : frobNorm (σ_h z : Matrix (Fin r) (Fin r) ℂ) = Real.sqrt (r : ℝ) := by
            rw [frobNorm, hu_sq]
          have hf2 : frobNorm (σ h z : Matrix (Fin r) (Fin r) ℂ) = Real.sqrt (r : ℝ) := by
            rw [frobNorm, hu_sq]
          rw [hf1, hf2] at htri
          have h1 : frobNorm ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ^ 2 ≤
              (Real.sqrt (r : ℝ) + Real.sqrt (r : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
          rw [frobNorm, Real.sq_sqrt (frobSq_nonneg _)] at h1
          have h2 : (Real.sqrt (r : ℝ) + Real.sqrt (r : ℝ)) ^ 2 = 4 * (r : ℝ) := by
            have := Real.sq_sqrt (Nat.cast_nonneg r)
            nlinarith only [this]
          linarith only [h1, h2]
        exact hsq.trans hMbad_r
      have hind_ge1 : (1 : ℝ) ≤ (if goodFrame z then (0 : ℝ) else 1) +
          (if goodFrame (z + (h, h)) then (0 : ℝ) else 1) +
          (if goodGS z then (0 : ℝ) else 1) +
          (if goodGS (z + (h, h)) then (0 : ℝ) else 1) +
          (if E_h z then (0 : ℝ) else 1) := by
        by_cases h1 : goodFrame z <;> by_cases h2 : goodFrame (z + (h, h)) <;>
          by_cases h3 : goodGS z <;> by_cases h4 : goodGS (z + (h, h)) <;> by_cases h5 : E_h z
        · exact absurd ⟨h1, h2, h3, h4, h5⟩ hall
        all_goals (simp [h1, h2, h3, h4, h5]; try norm_num)
      nlinarith only [hworst, hind_ge1, hMbad_pos, sq_nonneg ζ']
  have hshift_frame : ravg (fun z : G × G => if goodFrame (z + (h, h)) then (0 : ℝ) else 1) =
      ravg (fun z : G × G => if goodFrame z then (0 : ℝ) else 1) :=
    ravg_add_right (h, h) (fun z : G × G => if goodFrame z then (0 : ℝ) else 1)
  have hshift_gs : ravg (fun z : G × G => if goodGS (z + (h, h)) then (0 : ℝ) else 1) =
      ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) :=
    ravg_add_right (h, h) (fun z : G × G => if goodGS z then (0 : ℝ) else 1)
  calc ravg (fun z : G × G => frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)))
      ≤ ravg (fun z : G × G => ζ' ^ 2 / 5 + M_bad * ((if goodFrame z then (0 : ℝ) else 1) +
          (if goodFrame (z + (h, h)) then (0 : ℝ) else 1) +
          (if goodGS z then (0 : ℝ) else 1) +
          (if goodGS (z + (h, h)) then (0 : ℝ) else 1) +
          (if E_h z then (0 : ℝ) else 1))) := ravg_mono hpt
    _ = ζ' ^ 2 / 5 + M_bad * (ravg (fun z : G × G => if goodFrame z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if goodFrame (z + (h, h)) then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if goodGS (z + (h, h)) then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if E_h z then (0 : ℝ) else 1)) := by
        rw [ravg_add, ravg_const, ravg_const_mul, ravg_add, ravg_add, ravg_add, ravg_add]
    _ ≤ ζ' ^ 2 / 5 + M_bad * (ζ' ^ 2 / (10 * M_bad) + ζ' ^ 2 / (10 * M_bad) +
          ζ' ^ 2 / (10 * M_bad) + ζ' ^ 2 / (10 * M_bad) + 2 * ζ' ^ 2 / (5 * M_bad)) := by
        rw [hshift_frame, hshift_gs]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (add_le_add (add_le_add hbadFrame hbadFrame) hbadGS) hbadGS)
            hE_h_prob) hMbad_pos.le)
    _ = ζ' ^ 2 := by field_simp [hMbad_pos.ne']; ring
    _ ≤ ζ ^ 2 := pow_le_pow_left₀ hζ'_pos.le hζ'_le 2

open Classical in
/-- Helper 5 for `spectral_coordinates`: given a `(2 * J + 1) × (2 * J + 1)` step-approximated
kernel table `P'_ell` for `{ks a} ∪ {0}`, construct the bounded step approximant `ℓ_tilde`
of `ℓ` with `L²` error `≤ ζ²`. -/
@[category API, AMS 5 11]
private lemma spectral_build_ℓ_tilde {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam B ζ ζ' M_bad A_gs C_gs D_gs η_gs ε_P K_ell : ℝ}
    {r J L : ℕ}
    (hr_pos : 0 < r) (hlam : 0 < lam) (hlam_le1 : lam ≤ 1) (hlamB : lam⁻¹ ≤ B) (hB : 0 < B)
    (hζ'_pos : 0 < ζ') (hζ'_le : ζ' ≤ ζ)
    (hMbad_pos : 0 < M_bad) (hMbad_B : 4 * B ^ 2 ≤ M_bad)
    (hC_gs : 0 < C_gs) (hη_gs : 0 < η_gs)
    (hεP_pos : 0 < ε_P) (hεP_le1 : ε_P ≤ 1) (hεP_gs : D_gs * ε_P < η_gs)
    (hKell_pos : 0 < K_ell) (hKell_def : C_gs * B + A_gs + C_gs ≤ K_ell)
    (hε_ell : K_ell * ε_P ≤ ζ' / (3 * Real.sqrt (r : ℝ)))
    (ks : Fin J → G) (τ : ℕ → ℝ) (hτ_lo : ∀ s < r, 1 / 8 ≤ τ s)
    (U : G × G → Matrix G (Fin r) ℂ)
    (hU_proj : ∀ z, U z * (U z)ᴴ = P_mat f lam z)
    (ℓ : G × G → Fin r → ℂ)
    (hℓ_def : ∀ z k, ℓ z k = (Real.sqrt (Fintype.card G : ℝ) : ℂ) * U z 0 k)
    (goodFrame : G × G → Prop)
    (hbadFrame : ravg (fun z : G × G => if goodFrame z then (0 : ℝ) else 1) ≤ ζ' ^ 2 / (10 * M_bad))
    (hU_good : ∀ z, goodFrame z →
      ∀ i s, U z i s = ∑ a : Fin J,
        gsCoeff (fun a b => (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)) τ s.val a *
          ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i (ks a)))
    (goodGS : G × G → Prop)
    (hgoodGS_def : ∀ z, goodGS z → ∀ s < r, ∀ j : Fin J,
      η_gs ≤ |gsResid (fun a b => (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)) τ s j - τ s|)
    (hbadGS : ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) ≤ ζ' ^ 2 / (10 * M_bad))
    (hgs_lip : ∀ (G0 G' : Matrix (Fin J) (Fin J) ℂ) (τ' : ℕ → ℝ) (η ε : ℝ),
      (∀ s < r, 1 / 8 ≤ τ' s) → (∀ i j, ‖G0 i j‖ ≤ B) → 0 ≤ ε → ε ≤ 1 →
      (∀ i j, ‖G' i j - G0 i j‖ ≤ ε) → 0 < η → D_gs * ε < η →
      (∀ s < r, ∀ j : Fin J, η ≤ |gsResid G0 τ' s j - τ' s|) →
      (∀ s < r, ∑ j : Fin J, ‖gsCoeff G0 τ' s j‖ ≤ A_gs) ∧
      (∀ s < r, gsPivot G' τ' s = gsPivot G0 τ' s) ∧
      (∀ s < r, ∑ j : Fin J, ‖gsCoeff G' τ' s j - gsCoeff G0 τ' s j‖ ≤ C_gs * ε))
    (P'_ell : G × G → Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ)
    (E_ell : G × G → Prop)
    (hP'_ell_step : IsStep L P'_ell)
    (hE_ell_prob : ravg (fun z : G × G => if E_ell z then (0 : ℝ) else 1) ≤ 2 * ζ' ^ 2 / (5 * M_bad))
    (hP'_ell_acc : ∀ z, E_ell z → ∀ p q : Fin (2 * J + 1),
      let idx_ell : Fin (2 * J + 1) → G := fun u =>
        if hu : u.val < J then ks ⟨u.val, hu⟩ else 0
      ‖P'_ell z p q - (Fintype.card G : ℂ) * P_mat f lam z (idx_ell p) (idx_ell q)‖ ≤ ε_P) :
    ∃ ℓ_tilde : G × G → Fin r → ℂ,
      IsStep L ℓ_tilde ∧
      (∀ z, ∑ k : Fin r, ‖ℓ_tilde z k‖ ^ 2 ≤ (lam⁻¹) ^ 2) ∧
      ravg (fun z : G × G => ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2) ≤ ζ ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let G_mat : G × G → Matrix (Fin J) (Fin J) ℂ := fun z a b =>
    (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)
  have hG_mat_bound : ∀ z a b, ‖G_mat z a b‖ ≤ B := fun z a b => by
    dsimp only [G_mat]; rw [norm_mul, Complex.norm_natCast]
    exact (P_mat_entry_le hf hlam z (ks a) (ks b)).trans hlamB
  let ℓ_raw : G × G → Fin r → ℂ := fun z s =>
    let G' : Matrix (Fin J) (Fin J) ℂ := fun a b =>
      P'_ell z ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    ∑ a : Fin J, gsCoeff G' τ s.val a * P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩
  let ℓ_tilde : G × G → Fin r → ℂ := fun z => projBall lam⁻¹ (ℓ_raw z)
  have hℓ_tilde_step : IsStep L ℓ_tilde :=
    isStep_map hP'_ell_step (fun tbl =>
      projBall lam⁻¹ (fun s : Fin r =>
        let G' : Matrix (Fin J) (Fin J) ℂ := fun a b => tbl ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        ∑ a : Fin J, gsCoeff G' τ s.val a * tbl ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩))
  have hℓ_tilde_norm : ∀ z, ∑ k : Fin r, ‖ℓ_tilde z k‖ ^ 2 ≤ (lam⁻¹) ^ 2 := fun z =>
    projBall_norm_sq_le (inv_nonneg.mpr hlam.le) _
  have hℓ_norm_le : ∀ z, ∑ k : Fin r, ‖ℓ z k‖ ^ 2 ≤ (lam⁻¹) ^ 2 := by
    intro z
    have h1 : ∑ k : Fin r, ‖ℓ z k‖ ^ 2 = (Fintype.card G : ℝ) * (P_mat f lam z 0 0).re := by
      have hP00 : P_mat f lam z 0 0 = ∑ k : Fin r, U z 0 k * star (U z 0 k) := by
        rw [← hU_proj z, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => by simp [Matrix.conjTranspose_apply]
      rw [hP00, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hℓ_def z k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hNpos.le, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [h1]
    have hlam1 : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam).mpr hlam_le1
    have hsq : lam⁻¹ ≤ (lam⁻¹) ^ 2 := by
      calc lam⁻¹ = 1 * lam⁻¹ := (one_mul _).symm
        _ ≤ lam⁻¹ * lam⁻¹ := mul_le_mul_of_nonneg_right hlam1 (inv_nonneg.mpr hlam.le)
        _ = (lam⁻¹) ^ 2 := (sq _).symm
    exact (P_mat_diag_le hf hlam z 0).trans hsq
  refine ⟨ℓ_tilde, hℓ_tilde_step, hℓ_tilde_norm, ?_⟩
  have hpt : ∀ z : G × G, ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2 ≤
      ζ' ^ 2 / 5 + M_bad * ((if goodFrame z then (0 : ℝ) else 1) +
        (if goodGS z then (0 : ℝ) else 1) + (if E_ell z then (0 : ℝ) else 1)) := by
    intro z
    by_cases hall : goodFrame z ∧ goodGS z ∧ E_ell z
    · obtain ⟨hgf, hggs, hell⟩ := hall
      have hproj := projBall_sub_sq_le (inv_nonneg.mpr hlam.le) (ℓ_raw z) (ℓ z) (hℓ_norm_le z)
      let G' : Matrix (Fin J) (Fin J) ℂ := fun a b => P'_ell z ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      have hGG' : ∀ a b : Fin J, ‖G' a b - G_mat z a b‖ ≤ ε_P := fun a b => by
        have := hP'_ell_acc z hell ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        dsimp only at this
        simpa [G', G_mat, a.isLt, b.isLt] using this
      obtain ⟨hA_z, _, hC_z⟩ := hgs_lip (G_mat z) G' τ η_gs ε_P
        hτ_lo (hG_mat_bound z) hεP_pos.le hεP_le1 hGG' hη_gs hεP_gs (hgoodGS_def z hggs)
      have hℓ_eq : ∀ s : Fin r, ℓ z s =
          ∑ a : Fin J, gsCoeff (G_mat z) τ s.val a * ((Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)) := by
        intro s
        rw [hℓ_def z s, hU_good z hgf 0 s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
            (Fintype.card G : ℂ) := by exact_mod_cast Real.mul_self_sqrt hNpos.le
        calc (Real.sqrt (Fintype.card G : ℝ) : ℂ) *
              (gsCoeff (G_mat z) τ s.val a * ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z 0 (ks a)))
            = gsCoeff (G_mat z) τ s.val a *
              (((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
                P_mat f lam z 0 (ks a)) := by ring
          _ = _ := by rw [hsqC]
      have hs_err : ∀ s : Fin r, ‖ℓ_raw z s - ℓ z s‖ ≤ K_ell * ε_P := by
        intro s
        rw [hℓ_eq s]
        dsimp only [ℓ_raw]
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ a : Fin J, (gsCoeff G' τ s.val a * P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩ -
                gsCoeff (G_mat z) τ s.val a * ((Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)))‖
            ≤ ∑ a : Fin J, ‖gsCoeff G' τ s.val a * P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩ -
                gsCoeff (G_mat z) τ s.val a * ((Fintype.card G : ℂ) * P_mat f lam z 0 (ks a))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ a : Fin J, (‖gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a‖ * B +
                ‖gsCoeff G' τ s.val a‖ * ε_P) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have h0a_acc : ‖P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩ -
                  (Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)‖ ≤ ε_P := by
                have hlt_not : ¬ (2 * J < J) := by omega
                have := hP'_ell_acc z hell ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩
                dsimp only at this
                simpa [hlt_not, a.isLt] using this
              have h0a_bd : ‖(Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)‖ ≤ B := by
                rw [norm_mul, Complex.norm_natCast]
                exact (P_mat_entry_le hf hlam z 0 (ks a)).trans hlamB
              have htel : gsCoeff G' τ s.val a * P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩ -
                  gsCoeff (G_mat z) τ s.val a * ((Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)) =
                  (gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a) *
                    ((Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)) +
                  gsCoeff G' τ s.val a *
                    (P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩ -
                      (Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)) := by ring
              rw [htel]
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul]; exact mul_le_mul_of_nonneg_left h0a_bd (norm_nonneg _)
              · rw [norm_mul]; exact mul_le_mul_of_nonneg_left h0a_acc (norm_nonneg _)
          _ = (∑ a : Fin J, ‖gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a‖) * B +
              (∑ a : Fin J, ‖gsCoeff G' τ s.val a‖) * ε_P := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          _ ≤ (C_gs * ε_P) * B + (A_gs + C_gs) * ε_P := by
              have hA' : ∑ a : Fin J, ‖gsCoeff G' τ s.val a‖ ≤ A_gs + C_gs := by
                calc ∑ a : Fin J, ‖gsCoeff G' τ s.val a‖
                    ≤ ∑ a : Fin J, (‖gsCoeff (G_mat z) τ s.val a‖ +
                        ‖gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a‖) :=
                      Finset.sum_le_sum fun a _ => by
                        have : gsCoeff G' τ s.val a = gsCoeff (G_mat z) τ s.val a +
                            (gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a) := by ring
                        conv_lhs => rw [this]
                        exact norm_add_le _ _
                  _ = (∑ a : Fin J, ‖gsCoeff (G_mat z) τ s.val a‖) +
                      (∑ a : Fin J, ‖gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a‖) :=
                      Finset.sum_add_distrib
                  _ ≤ A_gs + C_gs * ε_P := add_le_add (hA_z s.val s.isLt) (hC_z s.val s.isLt)
                  _ ≤ A_gs + C_gs := by nlinarith only [hC_gs, hεP_le1]
              exact add_le_add (mul_le_mul_of_nonneg_right (hC_z s.val s.isLt) hB.le)
                (mul_le_mul_of_nonneg_right hA' hεP_pos.le)
          _ ≤ K_ell * ε_P := by nlinarith only [hKell_def, hεP_pos]
      have hraw_sq : ∑ s : Fin r, ‖ℓ_raw z s - ℓ z s‖ ^ 2 ≤ ζ' ^ 2 / 5 := by
        calc ∑ s : Fin r, ‖ℓ_raw z s - ℓ z s‖ ^ 2
            ≤ ∑ _s : Fin r, (K_ell * ε_P) ^ 2 := Finset.sum_le_sum fun s _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hs_err s) 2
          _ = (r : ℝ) * (K_ell * ε_P) ^ 2 := by simp
          _ ≤ (r : ℝ) * (ζ' / (3 * Real.sqrt (r : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (mul_nonneg hKell_pos.le hεP_pos.le) hε_ell 2)
                (Nat.cast_nonneg r)
          _ = ζ' ^ 2 / 9 := by
              rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
              field_simp [(Nat.cast_pos.mpr hr_pos).ne']; ring
          _ ≤ ζ' ^ 2 / 5 := by nlinarith only [sq_nonneg ζ']
      calc ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2
          ≤ ∑ k : Fin r, ‖ℓ_raw z k - ℓ z k‖ ^ 2 := hproj
        _ ≤ ζ' ^ 2 / 5 := hraw_sq
        _ ≤ _ := by simp [hgf, hggs, hell]
    · have hworst : ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2 ≤ M_bad := by
        have h1 : ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2 ≤
            2 * (∑ k : Fin r, ‖ℓ_tilde z k‖ ^ 2) + 2 * (∑ k : Fin r, ‖ℓ z k‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ => ?_
          have htri := norm_sub_le (ℓ_tilde z k) (ℓ z k)
          have hsq1 : ‖ℓ_tilde z k - ℓ z k‖ ^ 2 ≤ (‖ℓ_tilde z k‖ + ‖ℓ z k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith only [hsq1, sq_nonneg (‖ℓ_tilde z k‖ - ‖ℓ z k‖)]
        have h2 : (lam⁻¹) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hlam.le) hlamB 2
        have h3 := hℓ_tilde_norm z
        have h4 := hℓ_norm_le z
        linarith only [h1, h2, h3, h4, hMbad_B]
      have hind_ge1 : (1 : ℝ) ≤ (if goodFrame z then (0 : ℝ) else 1) +
          (if goodGS z then (0 : ℝ) else 1) + (if E_ell z then (0 : ℝ) else 1) := by
        by_cases h1 : goodFrame z <;> by_cases h2 : goodGS z <;> by_cases h3 : E_ell z
        · exact absurd ⟨h1, h2, h3⟩ hall
        all_goals simp [h1, h2, h3]
      nlinarith only [hworst, hind_ge1, hMbad_pos, sq_nonneg ζ']
  calc ravg (fun z : G × G => ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2)
      ≤ ravg (fun z : G × G => ζ' ^ 2 / 5 + M_bad * ((if goodFrame z then (0 : ℝ) else 1) +
          (if goodGS z then (0 : ℝ) else 1) + (if E_ell z then (0 : ℝ) else 1))) := ravg_mono hpt
    _ = ζ' ^ 2 / 5 + M_bad * (ravg (fun z : G × G => if goodFrame z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if E_ell z then (0 : ℝ) else 1)) := by
        rw [ravg_add, ravg_const, ravg_const_mul, ravg_add, ravg_add]
    _ ≤ ζ' ^ 2 / 5 + M_bad * (ζ' ^ 2 / (10 * M_bad) + ζ' ^ 2 / (10 * M_bad) + 2 * ζ' ^ 2 / (5 * M_bad)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hbadFrame hbadGS) hE_ell_prob) hMbad_pos.le)
    _ = 4 * ζ' ^ 2 / 5 := by field_simp [hMbad_pos.ne']; ring
    _ ≤ ζ' ^ 2 := by nlinarith only [sq_nonneg ζ']
    _ ≤ ζ ^ 2 := pow_le_pow_left₀ hζ'_pos.le hζ'_le 2

/-- Lemma 3.1 + Appendix B (Spectral coordinates with step-function approximation):
for any `δ ∈ (0, 1]` and `ζ > 0`, there exists a step-class bound `L > 0` depending ONLY on `(δ, ζ)`
such that every 1-bounded `f : G × G → ℂ` with `cubeAvg f ≥ δ` admits a `DiagonalData` package
of dimension `r = ⌈8/δ⌉`, step complexity `L`, and `L²` accuracy `ζ`. -/
@[category API, AMS 5 11]
private lemma spectral_coordinates {δ ζ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 < ζ) :
    ∃ L : ℕ, 0 < L ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
        (f : G × G → ℂ), (∀ z, ‖f z‖ ≤ 1) → cubeAvg f ≥ δ →
        Nonempty (DiagonalData f δ (Nat.ceil (8 / δ)) L ζ) := by
  classical
  -- Step 1: Fix all quantitative parameters depending ONLY on `(δ, ζ)`.
  let r : ℕ := Nat.ceil (8 / δ)
  have hr_pos : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hr_ge : 8 / δ ≤ (r : ℝ) := Nat.le_ceil _
  let B : ℝ := 8 / δ
  have hB1 : 1 ≤ B := by
    dsimp only [B]; rw [one_le_div hδ]; linarith only [hδ1]
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let ζ' : ℝ := min ζ 1
  have hζ'_pos : 0 < ζ' := lt_min hζ zero_lt_one
  have hζ'_le : ζ' ≤ ζ := min_le_left _ _
  let M_bad : ℝ := max (4 * B ^ 2) (4 * (r : ℝ))
  have hMbad_pos : 0 < M_bad := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let J : ℕ := Nat.ceil (40 * B ^ 2 * M_bad / ζ' ^ 2) + 1
  have hJ_pos : 0 < J := Nat.succ_pos _
  have hJ_ge : 40 * B ^ 2 * M_bad / ζ' ^ 2 ≤ (J : ℝ) := by
    calc 40 * B ^ 2 * M_bad / ζ' ^ 2 ≤ (Nat.ceil (40 * B ^ 2 * M_bad / ζ' ^ 2) : ℝ) := Nat.le_ceil _
      _ ≤ (J : ℝ) := by dsimp only [J]; push_cast; linarith only []
  obtain ⟨A_gs, C_gs, D_gs, hA_gs, hC_gs, hD_gs, hgs_lip⟩ := pivotedGS_lipschitz hB1 J r
  let Q_gs : ℕ := Nat.ceil (10 * (r : ℝ) * (J : ℝ) * M_bad / ζ' ^ 2) + 1
  have hQgs_pos : 0 < Q_gs := Nat.succ_pos _
  have hQgs_ge : 10 * (r : ℝ) * (J : ℝ) * M_bad / ζ' ^ 2 ≤ (Q_gs : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [Q_gs]; push_cast; linarith only [])
  let η_gs : ℝ := (32 * (Q_gs : ℝ))⁻¹
  have hη_gs : 0 < η_gs := by dsimp only [η_gs]; positivity
  let Q_spec : ℕ := Nat.ceil (80 * M_bad / (δ * ζ' ^ 2)) + 1
  have hQspec_pos : 0 < Q_spec := Nat.succ_pos _
  have hQspec_ge : 80 * M_bad / (δ * ζ' ^ 2) ≤ (Q_spec : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [Q_spec]; push_cast; linarith only [])
  let r0 : ℝ := δ / (32 * (Q_spec : ℝ))
  have hr0_pos : 0 < r0 := by dsimp only [r0]; positivity
  have hr0_le : r0 ≤ δ / 32 := by
    dsimp only [r0]
    have hQ1 : (1 : ℝ) ≤ (Q_spec : ℝ) := by exact_mod_cast hQspec_pos
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith only [hQ1])
  let c_lo : ℝ := 3 * δ / 32
  have hclo_pos : 0 < c_lo := by dsimp only [c_lo]; positivity
  let Lψ_max : ℝ := (2 * r0 * c_lo)⁻¹ + (c_lo ^ 2)⁻¹
  let Lϕ_max : ℝ := (2 * r0 * c_lo ^ 2)⁻¹ + 2 * (c_lo ^ 3)⁻¹
  let Mϕ_max : ℝ := (c_lo ^ 2)⁻¹
  have hLψ_max : 0 < Lψ_max := by dsimp only [Lψ_max]; positivity
  have hLϕ_max : 0 < Lϕ_max := by dsimp only [Lϕ_max]; positivity
  have hMϕ_max : 0 < Mϕ_max := by dsimp only [Mϕ_max]; positivity
  let K_ell : ℝ := C_gs * B + A_gs + C_gs + 1
  let K_sig : ℝ := C_gs * A_gs * B + (A_gs + C_gs) * C_gs * B + (A_gs + C_gs) ^ 2 + 1
  have hKell_pos : 0 < K_ell := by dsimp only [K_ell]; positivity
  have hKsig_pos : 0 < K_sig := by dsimp only [K_sig]; positivity
  let ε_P : ℝ := min 1 (min (η_gs / (2 * D_gs))
    (min (ζ' / (3 * Real.sqrt (r : ℝ) * K_ell)) (ζ' / (6 * (r : ℝ) * K_sig))))
  have hεP_pos : 0 < ε_P := by
    dsimp only [ε_P]
    refine lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hεP_le1 : ε_P ≤ 1 := min_le_left _ _
  have hεP_gs : D_gs * ε_P < η_gs := by
    have h1 : ε_P ≤ η_gs / (2 * D_gs) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : D_gs * ε_P ≤ D_gs * (η_gs / (2 * D_gs)) := mul_le_mul_of_nonneg_left h1 hD_gs.le
    have h3 : D_gs * (η_gs / (2 * D_gs)) = η_gs / 2 := by field_simp [hD_gs.ne']
    linarith only [h2, h3, hη_gs]
  have hε_ell : K_ell * ε_P ≤ ζ' / (3 * Real.sqrt (r : ℝ)) := by
    have h1 : ε_P ≤ ζ' / (3 * Real.sqrt (r : ℝ) * K_ell) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc K_ell * ε_P ≤ K_ell * (ζ' / (3 * Real.sqrt (r : ℝ) * K_ell)) :=
          mul_le_mul_of_nonneg_left h1 hKell_pos.le
      _ = ζ' / (3 * Real.sqrt (r : ℝ)) := by
          field_simp [hKell_pos.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr_pos)).ne']
  have hε_sig : (r : ℝ) * K_sig * ε_P ≤ ζ' / 6 := by
    have h1 : ε_P ≤ ζ' / (6 * (r : ℝ) * K_sig) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc (r : ℝ) * K_sig * ε_P ≤ (r : ℝ) * K_sig * (ζ' / (6 * (r : ℝ) * K_sig)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ζ' / 6 := by field_simp [(Nat.cast_pos.mpr hr_pos).ne', hKsig_pos.ne']
  let M : ℕ := Nat.ceil (10 * M_bad * (2 * Lψ_max / ε_P) ^ 2 / ζ' ^ 2) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : 10 * M_bad * (2 * Lψ_max / ε_P) ^ 2 / ζ' ^ 2 ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [M]; push_cast; linarith only [])
  let ε_w : ℝ := min 1 (ε_P / (2 * (Lϕ_max + 3 * Mϕ_max + 1)))
  have hεw_pos : 0 < ε_w := lt_min zero_lt_one (by positivity)
  have hεw_le1 : ε_w ≤ 1 := min_le_left _ _
  have hεw_le : (Lϕ_max + 3 * Mϕ_max + 1) * ε_w ≤ ε_P / 2 := by
    have hpos : 0 < Lϕ_max + 3 * Mϕ_max + 1 := by positivity
    calc (Lϕ_max + 3 * Mϕ_max + 1) * ε_w
        ≤ (Lϕ_max + 3 * Mϕ_max + 1) * (ε_P / (2 * (Lϕ_max + 3 * Mϕ_max + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
      _ = ε_P / 2 := by field_simp [hpos.ne']
  let N_w : ℕ := M * M + (2 * J + 1) * M
  have hNw_pos : 0 < N_w := by dsimp only [N_w]; positivity
  let ε_step : ℝ := ε_w * Real.sqrt (ζ' ^ 2 / (10 * M_bad * (N_w : ℝ)))
  have hεstep_pos : 0 < ε_step := by dsimp only [ε_step]; positivity
  let q_st : ℕ := Nat.ceil (4 / ε_step ^ 2)
  let M_st : ℕ := Nat.ceil (32 / ε_step)
  let L0 : ℕ := ((2 * M_st + 1) * (2 * M_st + 1)) ^ q_st
  have hL0_pos : 0 < L0 := by dsimp only [L0]; positivity
  let L : ℕ := L0 ^ N_w
  have hL_pos : 0 < L := pow_pos hL0_pos N_w
  refine ⟨L, hL_pos, ?_⟩
  -- Step 2: Given any finite abelian group `G` and `f : G × G → ℂ`, construct `DiagonalData`.
  intro G _ _ _ _ f hf _hcube
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- 2a. Choose spectral cutoff `lam ∈ [δ/8, δ/4]` via `exists_spectral_cutoff`.
  obtain ⟨lam, hlam_lo, hlam_hi, hspec_bad⟩ := exists_spectral_cutoff hf hδ Q_spec hQspec_pos
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hlam_le1 : lam ≤ 1 := by linarith only [hlam_hi, hδ1]
  have hlam_inv_le_B : lam⁻¹ ≤ B := by
    dsimp only [B]; rw [inv_eq_one_div, div_le_div_iff₀ hlam_pos hδ]; linarith only [hlam_lo]
  have hlam_inv_le_r : lam⁻¹ ≤ (r : ℝ) := hlam_inv_le_B.trans hr_ge
  have hlam_r0_ge : c_lo ≤ lam - r0 := by dsimp only [c_lo]; linarith only [hlam_lo, hr0_le]
  have hlam_r0_pos : 0 < lam - r0 := lt_of_lt_of_le hclo_pos hlam_r0_ge
  let m_rank : G → ℕ := fun d =>
    (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f (d, 0)).eigenvalues i)).card
  have hm_rank_eq : ∀ z : G × G,
      (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card =
      m_rank (z.1 - z.2) := by
    intro z
    have hz : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
    conv_lhs => rw [← hz]
    exact P_mat_card_translate f lam (z.1 - z.2, 0) z.2
  have hm_rank_le : ∀ d : G, m_rank d ≤ r := by
    intro d; exact_mod_cast (P_mat_rank_le hf hlam_pos (d, 0)).trans hlam_inv_le_r
  -- 2b. Sample `J` columns `ks : Fin J → G` via `spectral_sample_frame`.
  have hJ_frame : 4 * B ^ 2 / (ζ' ^ 2 / (10 * M_bad)) ≤ (J : ℝ) := by
    have heq : 4 * B ^ 2 / (ζ' ^ 2 / (10 * M_bad)) = 40 * B ^ 2 * M_bad / ζ' ^ 2 := by
      field_simp [hMbad_pos.ne', hζ'_pos.ne']; ring
    rw [heq]; exact hJ_ge
  obtain ⟨ks, hbadFrame_prob⟩ := spectral_sample_frame hf hlam_pos hlam_inv_le_B hB_pos
    (by positivity : 0 < ζ' ^ 2 / (10 * M_bad)) hJ_pos hJ_frame
  let colVec : G × G → G → G → ℂ := fun z k i =>
    (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i k
  let goodFrame : G × G → Prop := fun z =>
    frobNorm (((J : ℝ)⁻¹ : ℂ) • (∑ a : Fin J,
      Matrix.vecMulVec (colVec z (ks a)) (star (colVec z (ks a)))) - P_mat f lam z) ≤ 1 / 2
  let G_mat : G × G → Matrix (Fin J) (Fin J) ℂ := fun z a b =>
    (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)
  have hG_mat_gram : ∀ z a b, G_mat z a b = star (colVec z (ks a)) ⬝ᵥ colVec z (ks b) := by
    intro z a b; dsimp only [G_mat, colVec]; rw [dotProduct]
    have h1 := congr_fun (congr_fun (P_mat_mul_self f lam z) (ks a)) (ks b)
    rw [← h1, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsym : P_mat f lam z (ks a) i = star (P_mat f lam z i (ks a)) := by
      have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq (ks a)) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
        (Fintype.card G : ℂ) := by exact_mod_cast Real.mul_self_sqrt hNpos.le
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal, hsym]
    calc (Fintype.card G : ℂ) * ((starRingEnd ℂ) (P_mat f lam z i (ks a)) * P_mat f lam z i (ks b))
        = ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
          ((starRingEnd ℂ) (P_mat f lam z i (ks a)) * P_mat f lam z i (ks b)) := by rw [hsqC]
      _ = _ := by ring
  -- 2c. Choose thresholds `τ : ℕ → ℝ` via `spectral_choose_thresholds`.
  obtain ⟨τ, hτ_bounds, hτ_bad⟩ := spectral_choose_thresholds hQgs_pos G_mat r
  let goodGS : G × G → Prop := fun z => ∀ s < r, ∀ j : Fin J, η_gs ≤ |gsResid (G_mat z) τ s j - τ s|
  have hbadGS_prob : ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) ≤ ζ' ^ 2 / (10 * M_bad) := by
    refine hτ_bad.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr hQgs_pos) (by positivity)]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hζ'_pos)).mp hQgs_ge
    linarith only [h1]
  -- 2d. Build exact orthonormal frames `U`, transport `σ`, and vector `ℓ`.
  let U_gs : G × G → Matrix G (Fin r) ℂ := fun z i s =>
    ∑ a : Fin J, gsCoeff (G_mat z) τ s.val a * colVec z (ks a) i
  have hU_gs_props : ∀ z : G × G, goodFrame z →
      (∀ s < r, (gsPivot (G_mat z) τ s).isSome ↔ s < m_rank (z.1 - z.2)) ∧
      U_gs z * (U_gs z)ᴴ = P_mat f lam z ∧
      (U_gs z)ᴴ * U_gs z =
        Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) := by
    intro z hgf
    have hc_ran : ∀ a : Fin J, P_mat f lam z *ᵥ colVec z (ks a) = colVec z (ks a) := by
      intro a; ext i; simp only [Matrix.mulVec, dotProduct, colVec]
      simp_rw [← mul_assoc, mul_comm (P_mat f lam z i _) (Real.sqrt (Fintype.card G : ℝ) : ℂ),
        mul_assoc, ← Finset.mul_sum]
      have h1 := congr_fun (congr_fun (P_mat_mul_self f lam z) i) (ks a)
      simp only [Matrix.mul_apply] at h1
      exact congr_arg ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * ·) h1
    have htr_P : (P_mat f lam z).trace = (m_rank (z.1 - z.2) : ℂ) := by
      rw [P_mat_trace_eq_card, hm_rank_eq z]
    have hPGS := pivotedGS_orthonormal hJ_pos (hm_rank_le (z.1 - z.2))
      (P_mat f lam z) (P_mat_isHermitian f lam z) (P_mat_mul_self f lam z) htr_P
      (fun a => colVec z (ks a)) hc_ran hgf τ
      (fun s hs => (hτ_bounds s hs).1) (fun s hs => (hτ_bounds s hs).2)
    have hG_eq : (fun a b : Fin J => star (colVec z (ks a)) ⬝ᵥ colVec z (ks b)) = G_mat z := by
      ext a b; exact (hG_mat_gram z a b).symm
    rw [hG_eq] at hPGS
    obtain ⟨hpiv, hnorm, hzero, horth, _, hsumP⟩ := hPGS
    dsimp only at hnorm hzero horth hsumP
    refine ⟨hpiv, ?_, ?_⟩
    · ext i j; rw [Matrix.mul_apply, ← hsumP, Matrix.sum_apply]
      have hfin : ∑ s : Fin r, U_gs z i s * (U_gs z)ᴴ s j =
          ∑ s ∈ Finset.range r, Matrix.vecMulVec (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))
            (star (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))) i j := by
        calc ∑ s : Fin r, U_gs z i s * (U_gs z)ᴴ s j
            = ∑ s : Fin r, Matrix.vecMulVec (∑ a : Fin J, gsCoeff (G_mat z) τ s.val a • colVec z (ks a))
                (star (∑ a : Fin J, gsCoeff (G_mat z) τ s.val a • colVec z (ks a))) i j :=
              Finset.sum_congr rfl fun s _ => by
                rw [Matrix.conjTranspose_apply]
                simp only [Matrix.vecMulVec_apply, Pi.star_apply, U_gs,
                  Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          _ = ∑ s ∈ Finset.range r, Matrix.vecMulVec (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))
                (star (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))) i j :=
              Fin.sum_univ_eq_sum_range (fun s =>
                Matrix.vecMulVec (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))
                  (star (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))) i j) r
      rw [hfin]
      have hsplit : Finset.range r = Finset.range (m_rank (z.1 - z.2)) ∪
          (Finset.range r \ Finset.range (m_rank (z.1 - z.2))) :=
        (Finset.union_sdiff_of_subset (Finset.range_mono (hm_rank_le (z.1 - z.2)))).symm
      rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have htail : ∑ s ∈ Finset.range r \ Finset.range (m_rank (z.1 - z.2)),
          Matrix.vecMulVec (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))
            (star (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))) i j = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hs
        rw [hzero s hs.1 (by omega)]; simp
      rw [htail, add_zero]
    · ext s t; rw [Matrix.mul_apply, Matrix.diagonal_apply]
      have hdot : ∑ i : G, (U_gs z)ᴴ s i * U_gs z i t =
          star (∑ a : Fin J, gsCoeff (G_mat z) τ s.val a • colVec z (ks a)) ⬝ᵥ
            (∑ a : Fin J, gsCoeff (G_mat z) τ t.val a • colVec z (ks a)) := by
        rw [dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_apply]
        simp only [U_gs, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hdot]
      by_cases hst : s = t
      · subst hst; rw [if_pos rfl]
        by_cases hsm : s.val < m_rank (z.1 - z.2)
        · rw [if_pos hsm]; exact hnorm s.val hsm
        · rw [if_neg hsm, hzero s.val s.isLt (by omega)]; simp
      · rw [if_neg hst]; exact horth s.val s.isLt t.val t.isLt (fun h => hst (Fin.ext h))
  let U : G × G → Matrix G (Fin r) ℂ := fun z =>
    if goodFrame z then U_gs z
    else Classical.choose (exists_orthonormal_U_of_P_mat f lam z (r := r) (by rw [hm_rank_eq z]; exact hm_rank_le _))
  have hU_proj : ∀ z, U z * (U z)ᴴ = P_mat f lam z := by
    intro z; dsimp only [U]; split_ifs with hgf
    · exact (hU_gs_props z hgf).2.1
    · exact (Classical.choose_spec (exists_orthonormal_U_of_P_mat f lam z (r := r)
        (by rw [hm_rank_eq z]; exact hm_rank_le _))).1
  have hU_act : ∀ z, (U z)ᴴ * U z =
      Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) := by
    intro z; dsimp only [U]; split_ifs with hgf
    · exact (hU_gs_props z hgf).2.2
    · have hspec := (Classical.choose_spec (exists_orthonormal_U_of_P_mat f lam z (r := r)
        (by rw [hm_rank_eq z]; exact hm_rank_le _))).2
      simpa [hm_rank_eq z] using hspec
  let P_act : G → Matrix (Fin r) (Fin r) ℂ := fun d =>
    Matrix.diagonal (fun k : Fin r => if k.val < m_rank d then (1 : ℂ) else 0)
  have hP_act_herm : ∀ d, (P_act d).IsHermitian := fun d => by
    ext i j; simp only [P_act, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij, Ne.symm hij]
  have hP_act_idem : ∀ d, P_act d * P_act d = P_act d := fun d => by
    unfold P_act; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; split_ifs <;> simp
  have hU_mul_P : ∀ z, U z * P_act (z.1 - z.2) = U z := fun z => by
    have h0 : frobSq (U z - U z * P_act (z.1 - z.2)) = 0 := by
      rw [frobSq_eq_trace_re, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        (hP_act_herm _).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      have h1 : (U z)ᴴ * U z = P_act (z.1 - z.2) := hU_act z
      have h2 : (U z)ᴴ * (U z * P_act (z.1 - z.2)) = P_act (z.1 - z.2) := by
        rw [← Matrix.mul_assoc, h1, hP_act_idem]
      have h3 : P_act (z.1 - z.2) * (U z)ᴴ * U z = P_act (z.1 - z.2) := by
        rw [Matrix.mul_assoc, h1, hP_act_idem]
      have h4 : P_act (z.1 - z.2) * (U z)ᴴ * (U z * P_act (z.1 - z.2)) = P_act (z.1 - z.2) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U z)ᴴ, h1, hP_act_idem, hP_act_idem]
      rw [h1, h2, h3, h4]; simp
    exact (sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp h0)).symm
  have hP_mat_U : ∀ z, P_mat f lam z * U z = U z := fun z => by
    rw [← hU_proj z, Matrix.mul_assoc, hU_act z]; exact hU_mul_P z
  let σ_mat : G → G × G → Matrix (Fin r) (Fin r) ℂ := fun h z =>
    (U (z + (h, h)))ᴴ * shiftMat h * U z + (1 - P_act (z.1 - z.2))
  have hσ_unitary : ∀ h z, σ_mat h z ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    intro h z; rw [Matrix.mem_unitaryGroup_iff']
    change (σ_mat h z)ᴴ * σ_mat h z = 1
    have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
    have hPU_h : P_act (z.1 - z.2) * (U (z + (h, h)))ᴴ = (U (z + (h, h)))ᴴ := by
      have h1 := congr_arg Matrix.conjTranspose (hU_mul_P (z + (h, h)))
      rw [Matrix.conjTranspose_mul, (hP_act_herm _).eq, hd] at h1; exact h1
    have h1mP_herm : (1 - P_act (z.1 - z.2))ᴴ = 1 - P_act (z.1 - z.2) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hP_act_herm _).eq]
    have hV_star : ((U (z + (h, h)))ᴴ * shiftMat h * U z)ᴴ = (U z)ᴴ * (shiftMat h)ᴴ * U (z + (h, h)) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    dsimp only [σ_mat]
    rw [Matrix.conjTranspose_add, hV_star, h1mP_herm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have h11 : ((U z)ᴴ * (shiftMat h)ᴴ * U (z + (h, h))) * ((U (z + (h, h)))ᴴ * shiftMat h * U z) =
        P_act (z.1 - z.2) := by
      calc ((U z)ᴴ * (shiftMat h)ᴴ * U (z + (h, h))) * ((U (z + (h, h)))ᴴ * shiftMat h * U z)
          = (U z)ᴴ * (shiftMat h)ᴴ * (U (z + (h, h)) * (U (z + (h, h)))ᴴ) * shiftMat h * U z := by
            simp only [Matrix.mul_assoc]
        _ = (U z)ᴴ * (shiftMat h)ᴴ * (shiftMat h * P_mat f lam z * (shiftMat h)ᴴ) * shiftMat h * U z := by
            rw [hU_proj, P_mat_translate]
        _ = (U z)ᴴ * ((shiftMat h)ᴴ * shiftMat h) * P_mat f lam z * ((shiftMat h)ᴴ * shiftMat h) * U z := by
            simp only [Matrix.mul_assoc]
        _ = (U z)ᴴ * (P_mat f lam z * U z) := by
            rw [show (shiftMat h)ᴴ * shiftMat h = 1 from Unitary.coe_star_mul_self (shiftU h),
              Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
        _ = P_act (z.1 - z.2) := by rw [hP_mat_U z, hU_act z]
    have h12 : ((U z)ᴴ * (shiftMat h)ᴴ * U (z + (h, h))) * (1 - P_act (z.1 - z.2)) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_assoc ((U z)ᴴ * (shiftMat h)ᴴ) (U (z + (h, h))) (P_act (z.1 - z.2)),
        ← hd, hU_mul_P, sub_self]
    have h21 : (1 - P_act (z.1 - z.2)) * ((U (z + (h, h)))ᴴ * shiftMat h * U z) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul,
        ← Matrix.mul_assoc (P_act (z.1 - z.2)) ((U (z + (h, h)))ᴴ * shiftMat h) (U z),
        ← Matrix.mul_assoc (P_act (z.1 - z.2)) (U (z + (h, h)))ᴴ (shiftMat h),
        hPU_h, sub_self]
    have h22 : (1 - P_act (z.1 - z.2)) * (1 - P_act (z.1 - z.2)) = 1 - P_act (z.1 - z.2) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP_act_idem]
      simp only [Matrix.one_mul, Matrix.mul_one]; abel
    rw [h11, h12, h21, h22]; abel
  let σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ := fun h z => ⟨σ_mat h z, hσ_unitary h z⟩
  let ℓ : G × G → Fin r → ℂ := fun z k => (Real.sqrt (Fintype.card G : ℝ) : ℂ) * U z 0 k
  -- 2e. Sample `M` kernel indices `ns` and wire `spectral_approx_P_table`.
  obtain ⟨ns, hns_frob, hns_entry⟩ := exists_kernel_sample_approx hf hr0_pos hlam_r0_pos hM_pos
  have hsq_le : c_lo ^ 2 ≤ (lam - r0) ^ 2 := pow_le_pow_left₀ hclo_pos.le hlam_r0_ge 2
  have hLψ_le : (2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹ ≤ Lψ_max :=
    add_le_add (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hlam_r0_ge (by positivity)))
      (inv_anti₀ (sq_pos_of_pos hclo_pos) hsq_le)
  have hLϕ_le : (2 * r0 * (lam - r0) ^ 2)⁻¹ + 2 * ((lam - r0) ^ 3)⁻¹ ≤ Lϕ_max :=
    add_le_add (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsq_le (by positivity)))
      (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hclo_pos 3)
        (pow_le_pow_left₀ hclo_pos.le hlam_r0_ge 3)) (by norm_num))
  have hMϕ_le : ((lam - r0) ^ 2)⁻¹ ≤ Mϕ_max := inv_anti₀ (sq_pos_of_pos hclo_pos) hsq_le
  have hspec_bad' : ravg (fun z : G × G =>
      if ∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0 then (0 : ℝ) else 1) ≤
      ζ' ^ 2 / (5 * M_bad) := by
    have heq : ∀ z : G × G,
        (if ∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0 then (0 : ℝ) else 1) =
        if ∃ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| ≤ (δ / (16 * (Q_spec : ℝ))) / 2
          then (1 : ℝ) else 0 := by
      intro z
      have hr0_eq : r0 = (δ / (16 * (Q_spec : ℝ))) / 2 := by dsimp only [r0]; ring
      by_cases h : ∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0
      · have hno : ¬ ∃ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| ≤ (δ / (16 * (Q_spec : ℝ))) / 2 := by
          push Not; intro k; rw [← hr0_eq]; exact h k
        rw [if_pos h, if_neg hno]
      · have hex : ∃ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| ≤ (δ / (16 * (Q_spec : ℝ))) / 2 := by
          push Not at h; rw [← hr0_eq]; exact h
        rw [if_neg h, if_pos hex]
    simp_rw [heq]
    refine hspec_bad.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : 0 < δ * ζ' ^ 2)).mp hQspec_ge
    nlinarith only [h1]
  have hM_ge' : (2 * Lψ_max / ε_P) ^ 2 / (M : ℝ) ≤ ζ' ^ 2 / (10 * M_bad) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hM_pos) (by positivity)]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hζ'_pos)).mp hM_ge
    linarith only [h1]
  have hNw_ge' : ((M * M + (2 * J + 1) * M : ℕ) : ℝ) * (ε_step ^ 2 / ε_w ^ 2) ≤ ζ' ^ 2 / (10 * M_bad) := by
    have heq : ((M * M + (2 * J + 1) * M : ℕ) : ℝ) * (ε_step ^ 2 / ε_w ^ 2) = ζ' ^ 2 / (10 * M_bad) := by
      change (N_w : ℝ) * (ε_step ^ 2 / ε_w ^ 2) = ζ' ^ 2 / (10 * M_bad)
      dsimp only [ε_step]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hεw_pos.ne', (Nat.cast_pos.mpr hNw_pos).ne', hMbad_pos.ne']
    exact heq.le
  have happrox_P_table : ∀ (idx : Fin (2 * J + 1) → G),
      ∃ (P' : G × G → Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ) (E_good : G × G → Prop),
        IsStep L P' ∧
        ravg (fun z : G × G => if E_good z then (0 : ℝ) else 1) ≤ 2 * ζ' ^ 2 / (5 * M_bad) ∧
        ∀ z : G × G, E_good z → ∀ p q : Fin (2 * J + 1),
          ‖P' z p q - (Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q)‖ ≤ ε_P := by
    intro idx
    obtain ⟨P', E_good, hstep, hprob, hacc⟩ :=
      spectral_approx_P_table hf hr0_pos hlam_r0_pos hεP_pos hεw_pos hεw_le1 hεstep_pos
        hM_pos ns hns_frob hns_entry hLψ_max hLψ_le hLϕ_le hMϕ_le hεw_le
        hspec_bad' hM_ge' hNw_ge' idx
    have hsum : ζ' ^ 2 / (5 * M_bad) + ζ' ^ 2 / (10 * M_bad) + ζ' ^ 2 / (10 * M_bad) =
        2 * ζ' ^ 2 / (5 * M_bad) := by ring
    exact ⟨P', E_good, hstep, hprob.trans hsum.le, hacc⟩
  have hU_good_both : ∀ z, goodFrame z →
      (∀ i s, U z i s = ∑ a : Fin J,
        gsCoeff (G_mat z) τ s.val a * ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i (ks a))) ∧
      (∀ s < r, (gsPivot (G_mat z) τ s).isSome ↔ s < m_rank (z.1 - z.2)) := fun z hgf =>
    ⟨fun i s => by dsimp only [U]; rw [if_pos hgf], (hU_gs_props z hgf).1⟩
  have hbadGS_prob' : ravg (fun z : G × G => @ite ℝ (goodGS z) (Classical.propDecidable _) 0 1) ≤
      ζ' ^ 2 / (10 * M_bad) := by
    have hdec : ravg (fun z : G × G => @ite ℝ (goodGS z) (Classical.propDecidable _) 0 1) =
        ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) :=
      ravg_congr fun z => by split_ifs <;> rfl
    rw [hdec]; exact hbadGS_prob
  -- 2f. Construct `ℓ_tilde` via `spectral_build_ℓ_tilde`.
  let idx_ell : Fin (2 * J + 1) → G := fun p => if hp : p.val < J then ks ⟨p.val, hp⟩ else 0
  obtain ⟨P'_ell, E_ell, hP'_ell_step, hE_ell_prob, hP'_ell_acc⟩ := happrox_P_table idx_ell
  obtain ⟨ℓ_tilde, hℓ_tilde_step, hℓ_tilde_norm, hℓ_tilde_err⟩ :=
    spectral_build_ℓ_tilde hf hr_pos hlam_pos hlam_le1 hlam_inv_le_B hB_pos hζ'_pos hζ'_le
      hMbad_pos (le_max_left _ _) hC_gs hη_gs hεP_pos hεP_le1 hεP_gs
      hKell_pos (by dsimp only [K_ell]; linarith only []) hε_ell
      ks τ (fun s hs => (hτ_bounds s hs).1) U hU_proj ℓ (fun _ _ => rfl)
      goodFrame hbadFrame_prob (fun z hgf => (hU_good_both z hgf).1)
      goodGS (fun _ h => h) hbadGS_prob' hgs_lip P'_ell E_ell hP'_ell_step hE_ell_prob hP'_ell_acc
  -- 2g. Construct `σ_tilde h` for each `h : G` via `spectral_build_σ_tilde`.
  have hbuild_σ_tilde : ∀ h : G, ∃ σ_h : G × G → Matrix.unitaryGroup (Fin r) ℂ,
      IsStep L σ_h ∧
      ravg (fun z : G × G =>
        frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2 := by
    intro h
    let idx_h : Fin (2 * J + 1) → G := fun p =>
      if hp : p.val < J then ks ⟨p.val, hp⟩
      else if hp2 : p.val < 2 * J then ks ⟨p.val - J, by omega⟩ + h
      else 0
    obtain ⟨P'_h, E_h, hP'_h_step, hE_h_prob, hP'_h_acc⟩ := happrox_P_table idx_h
    exact spectral_build_σ_tilde hf hlam_pos hlam_inv_le_B hB_pos hζ'_pos hζ'_le
      hMbad_pos (le_max_right _ _) hA_gs hC_gs hη_gs hεP_pos hεP_le1 hεP_gs
      (by dsimp only [K_sig]; linarith only []) hε_sig
      ks τ (fun s hs => (hτ_bounds s hs).1) m_rank U σ (fun _ _ => rfl)
      goodFrame hbadFrame_prob hU_good_both goodGS (fun _ h => h) hbadGS_prob' hgs_lip
      h P'_h E_h hP'_h_step hE_h_prob hP'_h_acc
  choose σ_tilde hσ_tilde_step hσ_tilde_err using hbuild_σ_tilde
  exact ⟨{
    lam := lam
    hlam_lo := hlam_lo
    hlam_hi := hlam_hi
    m_rank := m_rank
    hm_rank_le := hm_rank_le
    U := U
    hU_proj := hU_proj
    hU_act := hU_act
    u := fun z => (U z)ᴴ *ᵥ vVec f z
    hu_def := fun _ => rfl
    ℓ := ℓ
    hℓ_def := fun _ _ => rfl
    σ := σ
    hσ_def := fun _ _ => rfl
    Φ := fun z => σ z.2 (z.1 - z.2, 0)
    hΦ_def := fun _ => rfl
    u0 := fun d => (U (d, 0))ᴴ *ᵥ vVec f (d, 0)
    hu0_def := fun _ => rfl
    ℓ_tilde := ℓ_tilde
    hℓ_tilde_step := hℓ_tilde_step
    hℓ_tilde_norm := hℓ_tilde_norm
    hℓ_tilde_err := hℓ_tilde_err
    σ_tilde := σ_tilde
    hσ_tilde_step := hσ_tilde_step
    hσ_tilde_err := hσ_tilde_err
  }⟩

end SpectralSpaces




/--
The diagonal-direction inverse question [Gr24, Problem 55; Au14, §1.3].

Let $p$ be an odd prime and suppose that $f : \mathbb{F}_p^n \times \mathbb{F}_p^n \to \mathbb{C}$
is a function bounded pointwise by 1. Suppose that
$\mathbb{E}_h \lVert \Delta_{(h,h)} f \rVert_{\square}^4 \geq \delta$.

Does $f$ correlate with a function of the form
$a(x)b(y)c(x-y)e_p(B(x,y))$, where $B$ is bilinear and
$e_p(t) = \exp(2\pi i t/p)$?

NOTE: here "correlate" means that the inner product is at least $C(\delta) > 0$, see [GTZ12, Conjecture 1.2].
-/
@[category research open, question, AMS 5 11]
theorem green_55 :
    ∀ (p : ℕ) [Fact p.Prime] (hp : p ≠ 2), ∃ C : ℝ → ℝ, (∀ δ > 0, 0 < C δ) ∧
      ∀ (δ : ℝ) (hδ : 0 < δ) (n : ℕ)

      -- Edge case: avoid the trivial truth  $|f(0,0)| \leq 1$ if n = 0 (single point domain)
      (hn : 1 ≤ n)

      (f : 𝔽ₚⁿ × 𝔽ₚⁿ → ℂ)
      (hf : ∀ x, ‖f x‖ ≤ 1)

      -- Since f is 1-bounded, and since the box norm counts bounded configurations, the expectation
      -- of the box norm will never exceed 1. If $\delta > 1$, `h_bound` is vacuously false,
      -- rendering the entire implication trivially true.
      (hδ_le : δ ≤ 1)

      (h_bound : (1 / (p^n : ℝ)) * ∑ h : 𝔽ₚⁿ, boxNorm4 (multiplicativeDerivative (h, h) f) ≥ δ),
      ∃ (a b c : 𝔽ₚⁿ → ℂ) (B : 𝔽ₚⁿ →ₗ[ZMod p] 𝔽ₚⁿ →ₗ[ZMod p] ZMod p),

        -- Common assumption for inverse Gowers norm theorems, prevents trivial solutions by
        -- arbitrarily scaling one of the functions (and thus the correlation).
        (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖c x‖ ≤ 1) ∧

        ‖(1 / (p^(2*n) : ℝ)) * ∑ x : 𝔽ₚⁿ, ∑ y : 𝔽ₚⁿ,
          f (x, y) * star (a x * b y * c (x - y) * ZMod.stdAddChar (B x y))‖ ≥ C δ := by
  sorry

end Green55
