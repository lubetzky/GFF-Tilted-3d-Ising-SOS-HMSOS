-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeMixedRemainderSeries
public import TiltedIsing.Impl.RG.RenormalizedTreeMixedEndpointSeries
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexMajorant
public import TiltedIsing.Impl.RG.RenormalizedTreeWickRelative
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesCarriers
import Mathlib.Tactic

/-!
# Weighted vertex estimates and explicit joint spatial envelopes

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Spatial moments stay inside the absolute
joint sum. The product envelope below sums child-relative positions and
pinned anchors together, retaining shell rows, Gram costs and factorials.
The recursive distributional transport remains a separate obligation.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- The quadratic Fourier Taylor remainder grows at least linearly along
its phase direction, up to an absolute additive error. This is the actual
dual R, for either ordering of a same-flavor pair (§5.4.1 [`sec:infrared-scales`]).
-/
theorem renormalizedVertex_quadraticRemainder_lower
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (q : Fin 2 → ℝ × ℝ) (x : RenormalizedPositions 2) :
    |renormalizedFourierPhase q x| ≤
      ‖renormalizedTestRemainder 2 α (renormalizedFourierTest q) x‖ + 2 := by
  rw [renormalizedTestRemainder_quadratic α hα]
  let t := renormalizedFourierPhase q x
  have he : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  have hi : ‖Complex.I * (t : ℂ)‖ = |t| := by simp
  have h := norm_sub_le
    (Complex.exp (Complex.I * (t : ℂ)) - 1)
    (Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ))
  have hid : (Complex.exp (Complex.I * (t : ℂ)) - 1) -
      (Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)) =
      Complex.I * (t : ℂ) := by ring
  rw [hid, hi] at h
  have hh := norm_sub_le (Complex.exp (Complex.I * (t : ℂ))) (1 : ℂ)
  rw [he, norm_one] at hh
  change |t| ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ + 2
  linarith

/-- There is no finite zeroth mixed budget for the quadratic R of this
modulus-one Fourier test. Thus a putative uniform budget after recursive
Taylor insertion is a false intermediate inequality, not a source premise.
-/
theorem renormalizedVertex_quadraticRemainder_no_uniform_budget
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (s : ℝ) (hs : s ≠ 0) :
    ¬ ∃ B : ℝ, ∀ x : RenormalizedPositions 2,
      ‖renormalizedTestRemainder 2 α
        (renormalizedFourierTest (fun i => if i = 1 then (s, 0) else (0, 0))) x‖ ≤ B := by
  rintro ⟨B, hb⟩
  let x : RenormalizedPositions 2 := fun i =>
    if i = 1 then ((|B| + 3) / s, 0) else (0, 0)
  have hp : renormalizedFourierPhase
      (fun i : Fin 2 => if i = 1 then (s, 0) else (0, 0)) x = |B| + 3 := by
    simp [renormalizedFourierPhase, Fin.sum_univ_two, x, sourceMomentumDot]
    field_simp
  have hl := renormalizedVertex_quadraticRemainder_lower α hα
    (fun i : Fin 2 => if i = 1 then (s, 0) else (0, 0)) x
  rw [hp, abs_of_nonneg (by positivity : 0 ≤ |B| + 3)] at hl
  have hu := hb x
  have hB := le_abs_self B
  linarith

/-- No finite-order uniform mixed test budget survives this actual R
insertion, at any nonzero momentum, however small. Failure is already at
derivative order zero; it is not a missing higher-derivative estimate.
-/
theorem renormalizedVertex_quadraticRemainder_no_mixed_budget
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (s : ℝ) (hs : s ≠ 0) (r : ℕ) (b : ℕ → ℝ) :
    ¬ RenormalizedMixedTestBudget r b
      (renormalizedTestRemainder 2 α
        (renormalizedFourierTest (fun i => if i = 1 then (s, 0) else (0, 0)))) := by
  intro h
  apply renormalizedVertex_quadraticRemainder_no_uniform_budget α hα s hs
  refine ⟨b 0, fun x => ?_⟩
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0 (Nat.zero_le _) x

/-- A quadratic Taylor insertion has a summable weighted envelope when
the actual relative-position second moment is summable. The normalization
and branching factorial are retained exactly. This supplies a local step
for the vertex comparison; it does not assert that the remaining child
evaluations satisfy this moment hypothesis (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
-/
theorem renormalizedVertex_quadraticWeightedSeries {I : Type*}
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : RenormalizedTest 2) (b : ℕ → ℝ)
    (hF : RenormalizedMixedTestBudget 2 b F)
    (w : I → ℂ) (x : I → RenormalizedPositions 2)
    (hm : Summable (fun i => ‖w i‖ * ‖x i - renormalizedCollapsed (x i)‖ ^ 2))
    (z : ℂ) (branches : ℕ) :
    Summable (fun i => ‖w i * renormalizedTestRemainder 2 α F (x i)‖) ∧
      ‖z * (Nat.factorial branches : ℂ)⁻¹ *
        ∑' i, w i * renormalizedTestRemainder 2 α F (x i)‖ ≤
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (b 2 * ∑' i, ‖w i‖ * ‖x i - renormalizedCollapsed (x i)‖ ^ 2) := by
  have hb (i : I) : ‖w i * renormalizedTestRemainder 2 α F (x i)‖ ≤
      b 2 * (‖w i‖ * ‖x i - renormalizedCollapsed (x i)‖ ^ 2) := by
    rw [norm_mul]
    have hh := mul_le_mul_of_nonneg_left
      (renormalizedQuadraticRemainder_secondBudget α hα F b hF (x i)) (norm_nonneg (w i))
    nlinarith only [hh]
  have hs := (hm.mul_left (b 2)).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hs, ?_⟩
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hb (hm.mul_left (b 2))).trans_eq (tsum_mul_left))

/-- For the actual pinned quadratic initial child, summability of the
Taylor envelope follows from the initial kernel's second spatial moment.
There is no extra spatial-convergence or contracted-amplitude hypothesis.
The exact ordered 1/2! is retained (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
-/
theorem renormalizedVertex_initialQuadratic_bound
    (V₀ : RGTranslationInvariantOrderedKernel)
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : RenormalizedTest 2) (b : ℕ → ℝ)
    (hF : RenormalizedMixedTestBudget 2 b F) :
    Summable (fun x : RGAnchoredPositionTuple 1 =>
      ‖V₀.coefficient 2 α x.1 * renormalizedTestRemainder 2 α F
        (fun i => rgIntegerDisplacement (x.1 i))‖) ∧
    ‖renormalizedInitialEndpoint V₀ 0 α true F‖ ≤
      (Nat.factorial 2 : ℝ)⁻¹ * (b 2 *
        ∑' x : RGAnchoredPositionTuple 1, ‖V₀.coefficient 2 α x.1‖ *
          ‖(fun i => rgIntegerDisplacement (x.1 i)) -
            renormalizedCollapsed (fun i => rgIntegerDisplacement (x.1 i))‖ ^ 2) := by
  let X := fun x : RGAnchoredPositionTuple 1 =>
    (fun i => rgIntegerDisplacement (x.1 i))
  have hm : Summable (fun x : RGAnchoredPositionTuple 1 =>
      ‖V₀.coefficient 2 α x.1‖ * ‖X x - renormalizedCollapsed (X x)‖ ^ 2) := by
    apply (V₀.moment_summable 1 α 2).of_nonneg_of_le (fun _ => by positivity)
    intro x
    have hc : renormalizedCollapsed (X x) = 0 := by
      funext i
      simp [X, renormalizedCollapsed, x.property, rgIntegerDisplacement]
    have hx : ‖X x‖ ≤ rgAnchoredTupleLength x := by
      simpa [X, rgIntegerDisplacement] using renormalizedLatticeTuple_norm_le x (0, 0)
    rw [hc, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖X x‖ ≤ 1 + rgAnchoredTupleLength x)
  obtain ⟨ha, hb⟩ := renormalizedVertex_quadraticWeightedSeries α hα F b hF
    (fun x : RGAnchoredPositionTuple 1 => V₀.coefficient 2 α x.1) X hm 1 2
  refine ⟨ha, ?_⟩
  simpa [renormalizedInitialEndpoint, renormalizedAnchorSum, X,
    (show ((0, 0) : ℤ × ℤ) = 0 from rfl)] using hb

/-- Scale-dependent polynomial weight on a nonnegative spatial length.
The length is supplied by the connected spatial contraction, before
spatial summation (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] def renormalizedSpatialWeight (σ : ℝ) (k : ℕ) (l : ℝ) : ℝ :=
  (1 + σ * l) ^ k

theorem renormalizedSpatialWeight_nonneg (σ : ℝ) (hσ : 0 ≤ σ)
    (k : ℕ) (l : ℝ) (hl : 0 ≤ l) : 0 ≤ renormalizedSpatialWeight σ k l :=
  pow_nonneg (add_nonneg zero_le_one (mul_nonneg hσ hl)) k

/-- Polynomial spatial weights are submultiplicative along a tree edge.
This is a pointwise inequality before child evaluation. -/
theorem renormalizedSpatialWeight_add (σ : ℝ) (hσ : 0 ≤ σ)
    (k : ℕ) (l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    renormalizedSpatialWeight σ k (l + m) ≤
      renormalizedSpatialWeight σ k l * renormalizedSpatialWeight σ k m := by
  unfold renormalizedSpatialWeight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hσ hl) (mul_nonneg hσ hm)]

/-- The output tree length is paid by the product of weights on its
individual pieces. No cardinality factor is introduced at a vertex. -/
theorem renormalizedSpatialWeight_sum {I : Type*} (s : Finset I)
    (σ : ℝ) (hσ : 0 ≤ σ) (k : ℕ) (l : I → ℝ) (hl : ∀ i, 0 ≤ l i) :
    renormalizedSpatialWeight σ k (∑ i ∈ s, l i) ≤
      ∏ i ∈ s, renormalizedSpatialWeight σ k (l i) := by
  induction s using Finset.induction_on with
  | empty => simp [renormalizedSpatialWeight]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (renormalizedSpatialWeight_add σ hσ k _ _ (hl i)
        (Finset.sum_nonneg (fun j _ => hl j))).trans
        (mul_le_mul_of_nonneg_left ih (renormalizedSpatialWeight_nonneg σ hσ k _ (hl i)))

/-- The spatial weight pays exactly for a Taylor moment. The ratio of
parent and child momenta is retained, instead of a position-independent
bound on the Taylor remainder (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedSpatialWeight_moment (σ t : ℝ) (hσ : 0 < σ)
    (ht : 0 ≤ t) (k r : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    t ^ r * l ^ r * renormalizedSpatialWeight σ k l ≤
      (t / σ) ^ r * renormalizedSpatialWeight σ (k + r) l := by
  have hh : (σ * l) ^ r ≤ (1 + σ * l) ^ r :=
    pow_le_pow_left₀ (mul_nonneg hσ.le hl) (by linarith) r
  have he : t ^ r * l ^ r = (t / σ) ^ r * (σ * l) ^ r := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [he]
  unfold renormalizedSpatialWeight
  rw [pow_add]
  calc
    _ ≤ (t / σ) ^ r * (1 + σ * l) ^ r * (1 + σ * l) ^ k := by
      gcongr
    _ = _ := by ring

/-- Weighted absolute mass of a spatial coefficient family. Finiteness
is always expressed by `Summable` separately, so the real `tsum`
convention for a divergent family is never used as a norm bound.
The branching factorial belongs to the vertex, not to this mass.
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] noncomputable def renormalizedWeightedMass {I : Type*}
    (σ : ℝ) (k : ℕ) (l : I → ℝ) (w : I → ℂ) : ℝ :=
  ∑' i, ‖w i‖ * renormalizedSpatialWeight σ k (l i)

/-- Weighted absolute convergence controls all lower moment orders.
The scale ratio is explicit in both convergence and the mass bound. -/
theorem renormalizedWeightedMass_moment {I : Type*}
    (σ t : ℝ) (hσ : 0 < σ) (ht : 0 ≤ t) (k r : ℕ)
    (l : I → ℝ) (hl : ∀ i, 0 ≤ l i) (w : I → ℂ)
    (hs : Summable (fun i => ‖w i‖ * renormalizedSpatialWeight σ (k + r) (l i))) :
    Summable (fun i => ‖w i‖ * (t ^ r * l i ^ r *
      renormalizedSpatialWeight σ k (l i))) ∧
    (∑' i, ‖w i‖ * (t ^ r * l i ^ r * renormalizedSpatialWeight σ k (l i))) ≤
      (t / σ) ^ r * renormalizedWeightedMass σ (k + r) l w := by
  have hb (i : I) := mul_le_mul_of_nonneg_left
    (renormalizedSpatialWeight_moment σ t hσ ht k r (l i) (hl i)) (norm_nonneg (w i))
  have hp (i : I) : ‖w i‖ * (t ^ r * l i ^ r * renormalizedSpatialWeight σ k (l i)) ≤
      (t / σ) ^ r * (‖w i‖ * renormalizedSpatialWeight σ (k + r) (l i)) := by
    nlinarith only [hb i]
  have ha := (hs.mul_left ((t / σ) ^ r)).of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (mul_nonneg
      (mul_nonneg (pow_nonneg ht _) (pow_nonneg (hl i) _))
      (renormalizedSpatialWeight_nonneg σ hσ.le k _ (hl i)))) hp
  exact ⟨ha, (ha.tsum_le_tsum hp (hs.mul_left _)).trans_eq tsum_mul_left⟩

/-- Weighted connected Wick convolution. Its rows contain BOTH the
shell propagator and its spatial weight. The weight on the full parent
tree is therefore preserved while the shell rows are summed in ℓ¹.
The determinant may depend on every position, and is bounded by its
actual individual Gram vectors. The branching factorial and the complex
normalization remain explicit (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).

This is the spatial-kernel vertex case; distributional local-slope
children still require mixed-derivative transport before this lemma can
be applied to `renormalizedTreeFunctional`. -/
theorem renormalizedGraphAnchor_weighted_gram_contraction
    {V X H : Type*} [Fintype V] [AddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (σ : ℝ) (hσ : 0 ≤ σ) (k : ℕ)
    (l : {v : V // v ≠ root} → X → ℝ) (hl : ∀ i y, 0 ≤ l i y)
    (edge : {v : V // v ≠ root} → X → ℂ)
    (B : {v : V // v ≠ root} → ℝ)
    (hs : ∀ i, Summable (fun y => ‖edge i y‖ * renormalizedSpatialWeight σ k (l i y)))
    (hb : ∀ i, ∑' y, ‖edge i y‖ * renormalizedSpatialWeight σ k (l i y) ≤ B i)
    (left right : {x : V → X // x root = 0} → Fin m → H)
    (hleft : ∀ x i, ‖left x i‖ ≤ 1) (hright : ∀ x i, ‖right x i‖ ≤ 1)
    (z : ℂ) (branches : ℕ) :
    let d := fun (x : {x : V → X // x root = 0}) i =>
      x.1 i.1 - x.1 (renormalizedAnchorParent G hc root i)
    let f := fun x : {x : V → X // x root = 0} =>
      (∏ i, edge i (d x i)) *
        (Matrix.of fun i j => inner ℂ (left x i) (right x j)).det
    Summable (fun x => ‖f x‖ * renormalizedSpatialWeight σ k (∑ i, l i (d x i))) ∧
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (∑' x, ‖f x‖ * renormalizedSpatialWeight σ k (∑ i, l i (d x i))) ≤
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ * ∏ i, B i := by
  intro d f
  have hp := renormalizedGraphAnchor_product_summable G hc root
    (fun i y => ‖edge i y‖ * renormalizedSpatialWeight σ k (l i y)) B
    (fun i y => mul_nonneg (norm_nonneg _)
      (renormalizedSpatialWeight_nonneg σ hσ k _ (hl i y))) hs hb
  have hf (x : {x : V → X // x root = 0}) : ‖f x‖ ≤ ∏ i, ‖edge i (d x i)‖ := by
    dsimp only [f]
    rw [norm_mul, norm_prod]
    exact (mul_le_mul_of_nonneg_left
      (shortMemory_normalized_gram_det_le_one _ _ (hleft x) (hright x))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).trans_eq (mul_one _)
  have hpoint (x : {x : V → X // x root = 0}) :
      ‖f x‖ * renormalizedSpatialWeight σ k (∑ i, l i (d x i)) ≤
      ∏ i, ‖edge i (d x i)‖ * renormalizedSpatialWeight σ k (l i (d x i)) := by
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul (hf x)
      (renormalizedSpatialWeight_sum Finset.univ σ hσ k _ (fun i => hl i _))
      (renormalizedSpatialWeight_nonneg σ hσ k _ (Finset.sum_nonneg (fun i _ => hl i _)))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  have ha := hp.1.of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _)
      (renormalizedSpatialWeight_nonneg σ hσ k _ (Finset.sum_nonneg (fun i _ => hl i _)))) hpoint
  refine ⟨ha, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  exact (ha.tsum_le_tsum hpoint hp.1).trans hp.2

/-- Any finite polynomial moment is paid by a positive part of the
stretched-exponential weight. The constant is explicit; in particular
its factorial dependence is not silently treated as uniform in k.
Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedSpatialWeight_le_stretched (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ k ≤ K * Real.exp (a * Real.sqrt t) := by
  let D : ℝ := (Nat.factorial (2 * k) : ℝ) / a ^ (2 * k)
  refine ⟨2 ^ (k - 1) * (1 + D), by dsimp [D]; positivity, ?_⟩
  intro t ht
  have hs : (Real.sqrt t) ^ (2 * k) = t ^ k := by
    rw [pow_mul, Real.sq_sqrt ht]
  have hp := Real.pow_div_factorial_le_exp (a * Real.sqrt t)
    (mul_nonneg ha.le (Real.sqrt_nonneg t)) (2 * k)
  rw [mul_pow, hs] at hp
  have hf : (0 : ℝ) < Nat.factorial (2 * k) := by positivity
  have ha' : 0 < a ^ (2 * k) := pow_pos ha _
  have hp' : t ^ k ≤ D * Real.exp (a * Real.sqrt t) := by
    dsimp [D]
    have hh := (div_le_iff₀ hf).mp hp
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha').mpr
    nlinarith only [hh]
  have he : 1 ≤ Real.exp (a * Real.sqrt t) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg t))
  calc
    (1 + t) ^ k ≤ 2 ^ (k - 1) * (1 ^ k + t ^ k) := add_pow_le zero_le_one ht k
    _ ≤ 2 ^ (k - 1) * (Real.exp (a * Real.sqrt t) +
        D * Real.exp (a * Real.sqrt t)) := by gcongr; simpa using he
    _ = _ := by ring

/-- All finite weighted moments of an individual continuous propagator
are summable on every real lattice translate. k is fixed before K;
there is no assumption that its moment constants are degree-uniform.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedRealShift_all_moments_of_decay
    (c S : ℝ) (hc : 0 < c) (hS : 0 < S) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s A : ℝ), 0 < s → s ≤ S → 0 ≤ A →
      ∀ f : ℝ × ℝ → ℂ,
      (∀ y, ‖f y‖ ≤ A * Real.exp (-c * Real.sqrt (s * momentumNorm y))) →
      ∀ v : ℝ × ℝ,
      Summable (fun x : ℤ × ℤ => ‖f (rgIntegerDisplacement x + v)‖ *
        renormalizedSpatialWeight s k (momentumNorm (rgIntegerDisplacement x + v))) ∧
      (∑' x : ℤ × ℤ, ‖f (rgIntegerDisplacement x + v)‖ *
        renormalizedSpatialWeight s k (momentumNorm (rgIntegerDisplacement x + v))) ≤
          K * A / s ^ 2 := by
  obtain ⟨C, hC, hsums⟩ := renormalizedRealShift_decay_sum (c / 2) S (by positivity) hS
  obtain ⟨B, hB, hpoly⟩ := renormalizedSpatialWeight_le_stretched (c / 2) (by positivity) k
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  intro s A hs hsS hA f hf v
  let row := fun x : ℤ × ℤ => ‖f (rgIntegerDisplacement x + v)‖ *
    renormalizedSpatialWeight s k (momentumNorm (rgIntegerDisplacement x + v))
  have hp (x : ℤ × ℤ) : row x ≤ (B * A) * Real.exp
      (-(c / 2) * Real.sqrt (s * momentumNorm (rgIntegerDisplacement x + v))) := by
    let y := rgIntegerDisplacement x + v
    have ht : 0 ≤ s * momentumNorm y := mul_nonneg hs.le (momentumNorm_nonneg _)
    calc
      row x ≤ (A * Real.exp (-c * Real.sqrt (s * momentumNorm y))) *
          (B * Real.exp ((c / 2) * Real.sqrt (s * momentumNorm y))) :=
        mul_le_mul (hf y) (hpoly _ ht)
          (renormalizedSpatialWeight_nonneg s hs.le k _ (momentumNorm_nonneg _))
          (by positivity)
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add, mul_comm A B]
        congr 1
        congr 1
        ring
  have hsum : Summable (fun x : ℤ × ℤ => Real.exp
      (-(c / 2) * Real.sqrt (s * momentumNorm (rgIntegerDisplacement x + v)))) :=
    (hsums s hs hsS v).1
  have hmajor := hsum.mul_left (B * A)
  have habs : Summable row := hmajor.of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _)
      (renormalizedSpatialWeight_nonneg s hs.le k _ (momentumNorm_nonneg _))) hp
  refine ⟨habs, (habs.tsum_le_tsum hp hmajor).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ (B * A) * (C / s ^ 2) :=
      mul_le_mul_of_nonneg_left (hsums s hs hsS v).2 (mul_nonneg hB.le hA)
    _ = _ := by ring

/-- The actual shell supplies every finite weighted derivative row
needed in the connected convolution above, uniformly in the scale and
real Taylor offset. This proves row summability rather than adding it
to the source hypotheses (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedRealShift_shell_all_moments
    (D : InfraredShellData) (a b k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor (v : ℝ × ℝ),
      Summable (fun x : ℤ × ℤ =>
        ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b)
          (rgIntegerDisplacement x + v)‖ *
        renormalizedSpatialWeight (infraredScale D j) k
          (momentumNorm (rgIntegerDisplacement x + v))) ∧
      (∑' x : ℤ × ℤ,
        ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b)
          (rgIntegerDisplacement x + v)‖ *
        renormalizedSpatialWeight (infraredScale D j) k
          (momentumNorm (rgIntegerDisplacement x + v))) ≤
          C * infraredScale D j ^ (a + b) / infraredScale D j := by
  obtain ⟨A, c, hA, hc, hb⟩ := shellCovarianceInterpolation_uniform_bound_multiPartial D a b
  obtain ⟨K, hK, hsum⟩ := renormalizedRealShift_all_moments_of_decay c D.dStar.1
    hc D.dStar.property k
  refine ⟨K * A, mul_pos hK hA, ?_⟩
  intro j flavor v
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have h := hsum (infraredScale D j) (A * infraredScale D j ^ (1 + (a + b))) hs
    (infraredScale_le_dStar D j) (by positivity)
    (shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b)) (hb j flavor) v
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [pow_add, pow_one]
  field_simp

/-- The actual quadratic R is controlled by a weighted child mass of
order k+2, with its full parent/child scale ratio squared. This is a
bound on the spatial envelope, not a false uniform bound on R F.
The original child factorial and normalization have not been dropped.
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedVertex_quadraticWeightedMass {I : Type*}
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : RenormalizedTest 2) (b : ℕ → ℝ)
    (hF : RenormalizedMixedTestBudget 2 b F)
    (σ t M : ℝ) (hσ : 0 < σ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hb : b 2 ≤ M * t ^ 2) (k : ℕ)
    (w : I → ℂ) (x : I → RenormalizedPositions 2) (l : I → ℝ)
    (hl : ∀ i, ‖x i - renormalizedCollapsed (x i)‖ ≤ l i)
    (hs : Summable (fun i => ‖w i‖ * renormalizedSpatialWeight σ (k + 2) (l i)))
    (z : ℂ) (branches : ℕ) :
    Summable (fun i => ‖w i * renormalizedTestRemainder 2 α F (x i)‖ *
      renormalizedSpatialWeight σ k (l i)) ∧
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (∑' i, ‖w i * renormalizedTestRemainder 2 α F (x i)‖ *
          renormalizedSpatialWeight σ k (l i)) ≤
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (M * (t / σ) ^ 2 * renormalizedWeightedMass σ (k + 2) l w) := by
  have hl0 (i : I) : 0 ≤ l i := (norm_nonneg _).trans (hl i)
  have he := renormalizedWeightedMass_moment σ t hσ ht k 2 l hl0 w hs
  have hp (i : I) : ‖w i * renormalizedTestRemainder 2 α F (x i)‖ *
      renormalizedSpatialWeight σ k (l i) ≤
      M * (‖w i‖ * (t ^ 2 * l i ^ 2 * renormalizedSpatialWeight σ k (l i))) := by
    have hr := renormalizedQuadraticRemainder_secondBudget α hα F b hF (x i)
    have hr' : ‖renormalizedTestRemainder 2 α F (x i)‖ ≤ M * t ^ 2 * l i ^ 2 :=
      hr.trans (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) (hl i) 2)
        (sq_nonneg _) (mul_nonneg hM (sq_nonneg _)))
    rw [norm_mul]
    calc
      _ ≤ ‖w i‖ * (M * t ^ 2 * l i ^ 2) * renormalizedSpatialWeight σ k (l i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (norm_nonneg _))
          (renormalizedSpatialWeight_nonneg σ hσ.le k _ (hl0 i))
      _ = _ := by ring
  have ha := (he.1.mul_left M).of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _)
      (renormalizedSpatialWeight_nonneg σ hσ.le k _ (hl0 i))) hp
  refine ⟨ha, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  calc
    _ ≤ ∑' i, M * (‖w i‖ * (t ^ 2 * l i ^ 2 * renormalizedSpatialWeight σ k (l i))) :=
      ha.tsum_le_tsum hp (he.1.mul_left M)
    _ = M * ∑' i, ‖w i‖ * (t ^ 2 * l i ^ 2 * renormalizedSpatialWeight σ k (l i)) :=
      tsum_mul_left
    _ ≤ M * ((t / σ) ^ 2 * renormalizedWeightedMass σ (k + 2) l w) :=
      mul_le_mul_of_nonneg_left he.2 hM
    _ = _ := by ring

/-- Weighted mixed tests for the strengthened induction. All derivatives
are allowed polynomial growth in the RELATIVE field positions. A
uniform mixed test budget is the special case p=0. Keeping p explicit
prevents a quadratic R insertion from being assigned a false uniform
bound. This is test data, not an estimate of a contracted amplitude
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
structure RenormalizedWeightedMixedTestBudget {n : ℕ}
    (σ : ℝ) (p r : ℕ) (b : ℕ → ℝ) (F : RenormalizedTest (n + 1)) : Prop where
  smooth : ContDiff ℝ ∞ F
  bound : ∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤
    b k * renormalizedSpatialWeight σ p ‖x - renormalizedCollapsed x‖

/-- Monotonicity of the relative-position weight. -/
theorem renormalizedSpatialWeight_mono (σ : ℝ) (hσ : 0 ≤ σ)
    (k : ℕ) {l m : ℝ} (hl : 0 ≤ l) (hlm : l ≤ m) :
    renormalizedSpatialWeight σ k l ≤ renormalizedSpatialWeight σ k m := by
  exact pow_le_pow_left₀ (by positivity : 0 ≤ 1 + σ * l)
    (by linarith [mul_le_mul_of_nonneg_left hlm hσ]) k

/-- Collapse-relative distances contract on the actual Taylor path.
The fixed anchor is unchanged by localization. -/
theorem renormalizedTaylorPath_relative_norm {n : ℕ}
    (x : RenormalizedPositions (n + 1)) (t : ℝ) :
    ‖renormalizedTaylorPath x t - renormalizedCollapsed (renormalizedTaylorPath x t)‖ =
      |t| * ‖x - renormalizedCollapsed x‖ := by
  have he : renormalizedTaylorPath x t -
      renormalizedCollapsed (renormalizedTaylorPath x t) =
      t • (x - renormalizedCollapsed x) := by
    funext i
    simp [renormalizedTaylorPath, renormalizedCollapsed]
  rw [he, norm_smul, Real.norm_eq_abs]

/-- Weighted second-jet control of the entire coupled test gives the
quadratic Taylor moment in EVERY quadratic ordering. The weight stays
on the spatial position; it is not replaced by a uniform constant.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedQuadraticRemainder_weightedSecondBudget
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : RenormalizedTest 2) (σ : ℝ) (hσ : 0 ≤ σ)
    (p : ℕ) (b : ℕ → ℝ) (hb : 0 ≤ b 2)
    (hF : RenormalizedWeightedMixedTestBudget σ p 2 b F)
    (x : RenormalizedPositions 2) :
    ‖renormalizedTestRemainder 2 α F x‖ ≤
      b 2 * renormalizedSpatialWeight σ p ‖x - renormalizedCollapsed x‖ *
        ‖x - renormalizedCollapsed x‖ ^ 2 := by
  apply renormalizedCoupledTest_quadratic_gain α hα F hF.smooth x
    (mul_nonneg hb (renormalizedSpatialWeight_nonneg σ hσ p _ (norm_nonneg _)))
  intro t ht
  have hd : ‖fderiv ℝ (fderiv ℝ F) (renormalizedTaylorPath x t)‖ =
      ‖iteratedFDeriv ℝ 2 F (renormalizedTaylorPath x t)‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  rw [hd]
  apply (hF.bound 2 le_rfl _).trans
  apply mul_le_mul_of_nonneg_left _ hb
  apply renormalizedSpatialWeight_mono σ hσ p (norm_nonneg _)
  rw [renormalizedTaylorPath_relative_norm, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- The quartic analogue uses one spatial moment and the full weighted
first derivative. This includes every permutation of the local quartic
labels (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedQuarticRemainder_weightedFirstBudget
    (α : Fin 4 → Fin 4) (hα : Function.Injective α)
    (F : RenormalizedTest 4) (σ : ℝ) (hσ : 0 ≤ σ)
    (p : ℕ) (b : ℕ → ℝ) (hb : 0 ≤ b 1)
    (hF : RenormalizedWeightedMixedTestBudget σ p 1 b F)
    (x : RenormalizedPositions 4) :
    ‖renormalizedTestRemainder 4 α F x‖ ≤
      b 1 * renormalizedSpatialWeight σ p ‖x - renormalizedCollapsed x‖ *
        ‖x - renormalizedCollapsed x‖ := by
  apply renormalizedCoupledTest_quartic_gain α hα F
    (hF.smooth.differentiable (by simp)) x
  intro t ht
  rw [← norm_iteratedFDeriv_one]
  apply (hF.bound 1 le_rfl _).trans
  apply mul_le_mul_of_nonneg_left _ hb
  apply renormalizedSpatialWeight_mono σ hσ p (norm_nonneg _)
  rw [renormalizedTaylorPath_relative_norm, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- The source's stretched-exponential spatial weight, at a running
shell scale. Here l is an unscaled spatial tree length (Theorem 5.17 [`thm:conditional-renormalized-trees`]). Unlike a fixed polynomial weight, this can pay a Taylor
moment while retaining the same positive exponent at the next scale. -/
@[expose] noncomputable def renormalizedStretchedWeight (a σ l : ℝ) : ℝ :=
  Real.exp (a * Real.sqrt (σ * l))

/-- Spatial weights multiply along the union of connected pieces.
This applies before either Gram estimation or spatial summation. -/
theorem renormalizedStretchedWeight_add (a σ l m : ℝ)
    (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    renormalizedStretchedWeight a σ (l + m) ≤
      renormalizedStretchedWeight a σ l * renormalizedStretchedWeight a σ m := by
  unfold renormalizedStretchedWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hx := Real.sq_sqrt (mul_nonneg hσ hl)
  have hy := Real.sq_sqrt (mul_nonneg hσ hm)
  have hz := Real.sq_sqrt (mul_nonneg hσ (add_nonneg hl hm))
  have hh : Real.sqrt (σ * (l + m)) ≤ Real.sqrt (σ * l) + Real.sqrt (σ * m) := by
    nlinarith [Real.sqrt_nonneg (σ * l), Real.sqrt_nonneg (σ * m),
      Real.sqrt_nonneg (σ * (l + m)),
      mul_nonneg (Real.sqrt_nonneg (σ * l)) (Real.sqrt_nonneg (σ * m))]
  nlinarith

/-- A strict dyadic gap reserves a fixed quarter of the child spatial
exponent. This pays either localization moment WITHOUT increasing the
spatial norm order. C is chosen before both scales, the spatial length,
and r∈{0,1,2} (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedStretchedWeight_scale_moment (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ t l : ℝ), 0 < σ → 0 ≤ t → 2 * t ≤ σ →
      0 ≤ l → ∀ r : ℕ, r ≤ 2 →
      (t * l) ^ r * renormalizedStretchedWeight a t l ≤
        C * (t / σ) ^ r * renormalizedStretchedWeight a σ l := by
  obtain ⟨C, hC, hpoly⟩ := shortMemory_polynomial_le_stretched_exp (a / 4) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro σ t l hσ ht hgap hl r hr
  have hsl : 0 ≤ σ * l := mul_nonneg hσ.le hl
  have htl : 0 ≤ t * l := mul_nonneg ht hl
  have hroot : Real.sqrt (t * l) ≤ (3 / 4 : ℝ) * Real.sqrt (σ * l) := by
    have hs := Real.sq_sqrt hsl
    have ht' := Real.sq_sqrt htl
    have hg := mul_le_mul_of_nonneg_right hgap hl
    nlinarith [Real.sqrt_nonneg (t * l), Real.sqrt_nonneg (σ * l)]
  have hp : (σ * l) ^ r ≤ C * Real.exp ((a / 4) * Real.sqrt (σ * l)) := by
    apply (pow_le_pow_left₀ hsl (by linarith : σ * l ≤ 1 + σ * l) r).trans
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + σ * l) hr).trans (hpoly _ hsl)
  have he : (t * l) ^ r = (t / σ) ^ r * (σ * l) ^ r := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [he]
  unfold renormalizedStretchedWeight
  calc
    _ ≤ (t / σ) ^ r * (C * Real.exp ((a / 4) * Real.sqrt (σ * l))) *
        Real.exp (a * Real.sqrt (t * l)) := by gcongr
    _ = C * (t / σ) ^ r * Real.exp
        ((a / 4) * Real.sqrt (σ * l) + a * Real.sqrt (t * l)) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith

/-- Same-norm weighted Taylor envelope across one strict dyadic scale
gap. This is the weighted vertex mechanism: it derives absolute
convergence and the scale-ratio gain from the child's spatial norm,
without postulating a uniform bound after R and without consuming an
extra polynomial order at every internal vertex. The raw G may be the
actual quadratic or quartic Taylor remainder. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedVertex_stretchedWeightedEnvelope (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} (σ t M : ℝ),
      0 < σ → 0 ≤ t → 2 * t ≤ σ → 0 ≤ M →
      ∀ (r : ℕ), r ≤ 2 → ∀ (l : I → ℝ), (∀ i, 0 ≤ l i) →
      ∀ (w G : I → ℂ),
      (∀ i, ‖G i‖ ≤ M * (t * l i) ^ r) →
      Summable (fun i => ‖w i‖ * renormalizedStretchedWeight a σ (l i)) →
      ∀ (z : ℂ) (branches : ℕ),
      Summable (fun i => ‖w i * G i‖ * renormalizedStretchedWeight a t (l i)) ∧
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (∑' i, ‖w i * G i‖ * renormalizedStretchedWeight a t (l i)) ≤
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (C * M * (t / σ) ^ r *
          ∑' i, ‖w i‖ * renormalizedStretchedWeight a σ (l i)) := by
  obtain ⟨C, hC, hmoment⟩ := renormalizedStretchedWeight_scale_moment a ha
  refine ⟨C, hC, ?_⟩
  intro I σ t M hσ ht hgap hM r hr l hl w G hG hs z branches
  have hp (i : I) : ‖w i * G i‖ * renormalizedStretchedWeight a t (l i) ≤
      (C * M * (t / σ) ^ r) * (‖w i‖ * renormalizedStretchedWeight a σ (l i)) := by
    rw [norm_mul]
    calc
      _ ≤ ‖w i‖ * (M * (t * l i) ^ r) * renormalizedStretchedWeight a t (l i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG i) (norm_nonneg _))
          (Real.exp_pos _).le
      _ = (‖w i‖ * M) * ((t * l i) ^ r * renormalizedStretchedWeight a t (l i)) := by ring
      _ ≤ (‖w i‖ * M) *
          (C * (t / σ) ^ r * renormalizedStretchedWeight a σ (l i)) :=
        mul_le_mul_of_nonneg_left (hmoment σ t (l i) hσ ht hgap (hl i) r hr)
          (mul_nonneg (norm_nonneg _) hM)
      _ = _ := by ring
  have hm := hs.mul_left (C * M * (t / σ) ^ r)
  have hs' := hm.of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hp
  refine ⟨hs', mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  exact (hs'.tsum_le_tsum hp hm).trans_eq tsum_mul_left

/-- The source's spatial weight splits over all connected pieces, with
constant one at every branching degree (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedStretchedWeight_sum {I : Type*} (s : Finset I)
    (a σ : ℝ) (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (l : I → ℝ) (hl : ∀ i, 0 ≤ l i) :
    renormalizedStretchedWeight a σ (∑ i ∈ s, l i) ≤
      ∏ i ∈ s, renormalizedStretchedWeight a σ (l i) := by
  induction s using Finset.induction_on with
  | empty => simp [renormalizedStretchedWeight]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (renormalizedStretchedWeight_add a σ _ _ ha hσ (hl i)
        (Finset.sum_nonneg (fun j _ => hl j))).trans
        (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

/-- The same stretched-exponential norm passes through an entire
connected spatial Gram block. The spatial coefficient, its weighted
absolute convergence and the branching factorial are all explicit.
Together with `renormalizedVertex_stretchedWeightedEnvelope`, this
closes the spatial-kernel part of the weighted vertex estimate.
It does not identify iterated distributional child evaluation with
this absolutely convergent joint spatial block (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedGraphAnchor_stretched_gram_contraction
    {V X H : Type*} [Fintype V] [AddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (a σ : ℝ) (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (l : {v : V // v ≠ root} → X → ℝ) (hl : ∀ i y, 0 ≤ l i y)
    (edge : {v : V // v ≠ root} → X → ℂ)
    (B : {v : V // v ≠ root} → ℝ)
    (hs : ∀ i, Summable (fun y => ‖edge i y‖ * renormalizedStretchedWeight a σ (l i y)))
    (hb : ∀ i, ∑' y, ‖edge i y‖ * renormalizedStretchedWeight a σ (l i y) ≤ B i)
    (left right : {x : V → X // x root = 0} → Fin m → H)
    (hleft : ∀ x i, ‖left x i‖ ≤ 1) (hright : ∀ x i, ‖right x i‖ ≤ 1)
    (z : ℂ) (branches : ℕ) :
    let d := fun (x : {x : V → X // x root = 0}) i =>
      x.1 i.1 - x.1 (renormalizedAnchorParent G hc root i)
    let f := fun x : {x : V → X // x root = 0} =>
      (∏ i, edge i (d x i)) *
        (Matrix.of fun i j => inner ℂ (left x i) (right x j)).det
    Summable (fun x => ‖f x‖ * renormalizedStretchedWeight a σ (∑ i, l i (d x i))) ∧
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (∑' x, ‖f x‖ * renormalizedStretchedWeight a σ (∑ i, l i (d x i))) ≤
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ * ∏ i, B i := by
  intro d f
  have hp := renormalizedGraphAnchor_product_summable G hc root
    (fun i y => ‖edge i y‖ * renormalizedStretchedWeight a σ (l i y)) B
    (fun i y => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hs hb
  have hf (x : {x : V → X // x root = 0}) : ‖f x‖ ≤ ∏ i, ‖edge i (d x i)‖ := by
    dsimp only [f]
    rw [norm_mul, norm_prod]
    exact (mul_le_mul_of_nonneg_left
      (shortMemory_normalized_gram_det_le_one _ _ (hleft x) (hright x))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).trans_eq (mul_one _)
  have hpoint (x : {x : V → X // x root = 0}) :
      ‖f x‖ * renormalizedStretchedWeight a σ (∑ i, l i (d x i)) ≤
      ∏ i, ‖edge i (d x i)‖ * renormalizedStretchedWeight a σ (l i (d x i)) := by
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul (hf x)
      (renormalizedStretchedWeight_sum Finset.univ a σ ha hσ _ (fun i => hl i _))
      (Real.exp_pos _).le (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  have hs' := hp.1.of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hpoint
  refine ⟨hs', mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  exact (hs'.tsum_le_tsum hpoint hp.1).trans hp.2

/-- Actual shell derivative rows have a positive stretched-exponential
weight on every real translate. The exponent and C precede all scales,
flavors and offsets. No spatial-kernel contraction bound is an input
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedRealShift_shell_stretched
    (D : InfraredShellData) (a b : ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ j flavor (v : ℝ × ℝ),
      Summable (fun x : ℤ × ℤ =>
        ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b)
          (rgIntegerDisplacement x + v)‖ *
        renormalizedStretchedWeight κ (infraredScale D j)
          (momentumNorm (rgIntegerDisplacement x + v))) ∧
      (∑' x : ℤ × ℤ,
        ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b)
          (rgIntegerDisplacement x + v)‖ *
        renormalizedStretchedWeight κ (infraredScale D j)
          (momentumNorm (rgIntegerDisplacement x + v))) ≤
          C * infraredScale D j ^ (a + b) / infraredScale D j := by
  obtain ⟨A, c, hA, hc, hb⟩ := shellCovarianceInterpolation_uniform_bound_multiPartial D a b
  obtain ⟨K, hK, hsum⟩ := renormalizedRealShift_decay_sum (c / 2) D.dStar.1
    (by positivity) D.dStar.property
  refine ⟨c / 2, K * A, by positivity, mul_pos hK hA, ?_⟩
  intro j flavor v
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have he (x : ℤ × ℤ) :
      ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b)
          (rgIntegerDisplacement x + v)‖ *
        renormalizedStretchedWeight (c / 2) s
          (momentumNorm (rgIntegerDisplacement x + v)) ≤
      (A * s ^ (1 + (a + b))) * Real.exp
        (-(c / 2) * Real.sqrt (s * momentumNorm (rgIntegerDisplacement x + v))) := by
    calc
      _ ≤ (A * s ^ (1 + (a + b)) * Real.exp
          (-c * Real.sqrt (s * momentumNorm (rgIntegerDisplacement x + v)))) *
          Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (rgIntegerDisplacement x + v))) :=
        mul_le_mul_of_nonneg_right (hb j flavor _) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hmaj := ((hsum s hs (infraredScale_le_dStar D j) v).1).mul_left
    (A * s ^ (1 + (a + b)))
  have habs := hmaj.of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) he
  refine ⟨habs, (habs.tsum_le_tsum he hmaj).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ (A * s ^ (1 + (a + b))) * (K / s ^ 2) :=
      mul_le_mul_of_nonneg_left (hsum s hs (infraredScale_le_dStar D j) v).2 (by positivity)
    _ = (K * A) * s ^ (a + b) / s := by
      rw [pow_add, pow_one]
      field_simp

/-- The Taylor scale ratio is precisely the required dyadic power.
The same fixed shell datum is used at both scales, as in the source's
normalized-shell convention (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedStretchedWeight_dyadic_moment (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (j d : ℕ), 1 ≤ d →
      ∀ l : ℝ, 0 ≤ l → ∀ r : ℕ, r ≤ 2 →
      (infraredScale D (j + d) * l) ^ r *
        renormalizedStretchedWeight a (infraredScale D (j + d)) l ≤
      C * ((2 : ℝ) ^ d)⁻¹ ^ r *
        renormalizedStretchedWeight a (infraredScale D j) l := by
  obtain ⟨C, hC, hm⟩ := renormalizedStretchedWeight_scale_moment a ha
  refine ⟨C, hC, ?_⟩
  intro D j d hd l hl r hr
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have ht : 0 < infraredScale D (j + d) := by simp [infraredScale, D.dStar.property]
  have hstep : infraredScale D (j + d) = infraredScale D j / (2 : ℝ) ^ d := by
    simp only [infraredScale, pow_add, div_div]
  have hp : (0 : ℝ) < 2 ^ d := by positivity
  have htwo : (2 : ℝ) ≤ 2 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
  have hgap : 2 * infraredScale D (j + d) ≤ infraredScale D j := by
    rw [hstep, ← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have hratio : infraredScale D (j + d) / infraredScale D j = ((2 : ℝ) ^ d)⁻¹ := by
    rw [hstep]
    field_simp
  simpa only [hratio] using hm (infraredScale D j) (infraredScale D (j + d)) l
    hs ht.le hgap hl r hr

/-- Stronger graph version retaining the PRODUCT of individual edge
weights. This is exp(a times the SUM of square-root edge lengths),
as in the source's minimum spanning-tree norm, rather than merely the
square root of the total unscaled length. A selected tree bounds the
minimum-tree weight from above. Absolute convergence is proved before
any spatial sums are used (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
-/
theorem renormalizedGraphAnchor_stretched_treeNorm_contraction
    {V X H : Type*} [Fintype V] [AddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (a σ : ℝ) (l : {v : V // v ≠ root} → X → ℝ)
    (edge : {v : V // v ≠ root} → X → ℂ)
    (B : {v : V // v ≠ root} → ℝ)
    (hs : ∀ i, Summable (fun y => ‖edge i y‖ * renormalizedStretchedWeight a σ (l i y)))
    (hb : ∀ i, ∑' y, ‖edge i y‖ * renormalizedStretchedWeight a σ (l i y) ≤ B i)
    (left right : {x : V → X // x root = 0} → Fin m → H)
    (hleft : ∀ x i, ‖left x i‖ ≤ 1) (hright : ∀ x i, ‖right x i‖ ≤ 1)
    (z : ℂ) (branches : ℕ) :
    let d := fun (x : {x : V → X // x root = 0}) i =>
      x.1 i.1 - x.1 (renormalizedAnchorParent G hc root i)
    let f := fun x : {x : V → X // x root = 0} =>
      (∏ i, edge i (d x i)) *
        (Matrix.of fun i j => inner ℂ (left x i) (right x j)).det
    Summable (fun x => ‖f x‖ * ∏ i, renormalizedStretchedWeight a σ (l i (d x i))) ∧
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (∑' x, ‖f x‖ * ∏ i, renormalizedStretchedWeight a σ (l i (d x i))) ≤
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ * ∏ i, B i := by
  intro d f
  have hp := renormalizedGraphAnchor_product_summable G hc root
    (fun i y => ‖edge i y‖ * renormalizedStretchedWeight a σ (l i y)) B
    (fun i y => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hs hb
  have hpoint (x : {x : V → X // x root = 0}) :
      ‖f x‖ * (∏ i, renormalizedStretchedWeight a σ (l i (d x i))) ≤
      ∏ i, ‖edge i (d x i)‖ * renormalizedStretchedWeight a σ (l i (d x i)) := by
    rw [Finset.prod_mul_distrib]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
    dsimp only [f]
    rw [norm_mul, norm_prod]
    exact (mul_le_mul_of_nonneg_left
      (shortMemory_normalized_gram_det_le_one _ _ (hleft x) (hright x))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).trans_eq (mul_one _)
  have hs' := hp.1.of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))) hpoint
  refine ⟨hs', mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  exact (hs'.tsum_le_tsum hpoint hp.1).trans hp.2

/-- Actual quadratic R in the same stretched spatial norm across a
strict scale gap. The input is the raw second-derivative test bound,
before child evaluation; both spatial convergence and the squared
scale-ratio gain are conclusions. This is not a hypothesis asserting
the desired bound on a recursively contracted amplitude.
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedVertex_quadraticStretchedMass (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} (σ t M : ℝ),
      0 < σ → 0 ≤ t → 2 * t ≤ σ → 0 ≤ M →
      ∀ (α : Fin 2 → Fin 4), InfraredQuadraticLabels α →
      ∀ (F : RenormalizedTest 2) (b : ℕ → ℝ),
      RenormalizedMixedTestBudget 2 b F → b 2 ≤ M * t ^ 2 →
      ∀ (w : I → ℂ) (x : I → RenormalizedPositions 2) (l : I → ℝ),
      (∀ i, ‖x i - renormalizedCollapsed (x i)‖ ≤ l i) →
      Summable (fun i => ‖w i‖ * renormalizedStretchedWeight a σ (l i)) →
      ∀ (z : ℂ) (branches : ℕ),
      Summable (fun i => ‖w i * renormalizedTestRemainder 2 α F (x i)‖ *
        renormalizedStretchedWeight a t (l i)) ∧
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (∑' i, ‖w i * renormalizedTestRemainder 2 α F (x i)‖ *
          renormalizedStretchedWeight a t (l i)) ≤
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (C * M * (t / σ) ^ 2 *
          ∑' i, ‖w i‖ * renormalizedStretchedWeight a σ (l i)) := by
  obtain ⟨C, hC, hbound⟩ := renormalizedVertex_stretchedWeightedEnvelope a ha
  refine ⟨C, hC, ?_⟩
  intro I σ t M hσ ht hgap hM α hα F b hF hb w x l hl hs z branches
  have hl0 (i : I) : 0 ≤ l i := (norm_nonneg _).trans (hl i)
  apply hbound σ t M hσ ht hgap hM 2 le_rfl l hl0 w
    (fun i => renormalizedTestRemainder 2 α F (x i)) _ hs z branches
  intro i
  calc
    _ ≤ b 2 * ‖x i - renormalizedCollapsed (x i)‖ ^ 2 :=
      renormalizedQuadraticRemainder_secondBudget α hα F b hF (x i)
    _ ≤ (M * t ^ 2) * l i ^ 2 :=
      mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) (hl i) 2)
        (sq_nonneg _) (mul_nonneg hM (sq_nonneg _))
    _ = M * (t * l i) ^ 2 := by ring

/-- Actual quartic R has the single scale-ratio gain, in the SAME
stretched spatial norm. C is uniform in the field-label permutation,
both scales, the spatial coefficient family and its range.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedVertex_quarticStretchedMass (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} (σ t M : ℝ),
      0 < σ → 0 ≤ t → 2 * t ≤ σ → 0 ≤ M →
      ∀ (α : Fin 4 → Fin 4), Function.Injective α →
      ∀ (F : RenormalizedTest 4) (b : ℕ → ℝ),
      RenormalizedMixedTestBudget 1 b F → b 1 ≤ M * t →
      ∀ (w : I → ℂ) (x : I → RenormalizedPositions 4) (l : I → ℝ),
      (∀ i, ‖x i - renormalizedCollapsed (x i)‖ ≤ l i) →
      Summable (fun i => ‖w i‖ * renormalizedStretchedWeight a σ (l i)) →
      ∀ (z : ℂ) (branches : ℕ),
      Summable (fun i => ‖w i * renormalizedTestRemainder 4 α F (x i)‖ *
        renormalizedStretchedWeight a t (l i)) ∧
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (∑' i, ‖w i * renormalizedTestRemainder 4 α F (x i)‖ *
          renormalizedStretchedWeight a t (l i)) ≤
      ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (C * M * (t / σ) *
          ∑' i, ‖w i‖ * renormalizedStretchedWeight a σ (l i)) := by
  obtain ⟨C, hC, hbound⟩ := renormalizedVertex_stretchedWeightedEnvelope a ha
  refine ⟨C, hC, ?_⟩
  intro I σ t M hσ ht hgap hM α hα F b hF hb w x l hl hs z branches
  have hl0 (i : I) : 0 ≤ l i := (norm_nonneg _).trans (hl i)
  have h := hbound σ t M hσ ht hgap hM 1 (by omega) l hl0 w
    (fun i => renormalizedTestRemainder 4 α F (x i)) (fun i => ?_) hs z branches
  · simpa only [pow_one] using h
  · calc
      _ ≤ b 1 * ‖x i - renormalizedCollapsed (x i)‖ :=
        renormalizedQuarticRemainder_firstBudget α hα F b hF (x i)
      _ ≤ (M * t) * l i :=
        mul_le_mul hb (hl i) (norm_nonneg _) (mul_nonneg hM ht)
      _ = M * (t * l i) ^ 1 := by ring

/-- A selected spatial tree controls the ACTUAL source minimum-tree
length. This bridges the graph convolution weights to the norm
carrier, without defining a second minimum-tree length. -/
theorem renormalizedSourceTreeLength_le_cost {n : ℕ} (s₀ : ℝ)
    (x : Fin n → ℤ × ℤ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    conditionalRGPositionTreeLength s₀ x ≤ conditionalRGPositionTreeCost s₀ x T := by
  unfold conditionalRGPositionTreeLength
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨U, _, rfl⟩
    unfold conditionalRGPositionTreeCost
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  · exact ⟨T, hT, rfl⟩

/-- The positive exponential in the endpoint norm is bounded
by the selected-tree exponential estimated by the weighted graph
convolution. This is a source-carrier bridge, not a new kernel norm.
 -/
theorem renormalizedSourceTreeWeight_le_cost {n : ℕ} (a : ℝ) (ha : 0 ≤ a)
    (s₀ : ℝ) (x : Fin n → ℤ × ℤ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    Real.exp (a * conditionalRGPositionTreeLength s₀ x) ≤
      Real.exp (a * conditionalRGPositionTreeCost s₀ x T) := by
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (renormalizedSourceTreeLength_le_cost s₀ x T hT) ha)

/-- Locally bounded spatial weights suffice for differentiation of a joint
spatial series. The weight need not be uniformly bounded in the remaining
child positions. This is the weighted replacement for the uniform-budget
interchange (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). The codomain can itself be a
space of multilinear maps, so mixed jets are included. -/
theorem renormalizedWeightedSeries_hasFDerivAt {E Y I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : I → E → Y) (b c : I → ℝ) (W : E → ℝ)
    (hW : ∀ x, ∃ ε C : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball x ε, W y ≤ C)
    (hb : Summable b) (hc : Summable c) (hc0 : ∀ i, 0 ≤ c i)
    (hf : ∀ i, Differentiable ℝ (f i))
    (hv : ∀ i x, ‖f i x‖ ≤ b i * W x)
    (hd : ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ c i * W x) (x : E) :
    Summable (fun i => ‖f i x‖) ∧
    Summable (fun i => ‖fderiv ℝ (f i) x‖) ∧
    HasFDerivAt (fun y => ∑' i, f i y) (∑' i, fderiv ℝ (f i) x) x := by
  have hs := (hb.mul_right (W x)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hv i x)
  have hds := (hc.mul_right (W x)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hd i x)
  obtain ⟨ε, C, hε, hC⟩ := hW x
  refine ⟨hs, hds, ?_⟩
  exact hasFDerivAt_tsum_of_isPreconnected (hc.mul_right C) Metric.isOpen_ball
    (convex_ball x ε).isPreconnected
    (fun i y _ => (hf i y).hasFDerivAt)
    (fun i y hy => (hd i y).trans (mul_le_mul_of_nonneg_left (hC y hy) (hc0 i)))
    (Metric.mem_ball_self hε) hs.of_norm (Metric.mem_ball_self hε)

/-- All mixed derivatives commute with spatial summation under a locally
bounded common weight. The individual jet envelopes are summable; no
completed child amplitude or uniform bound on an R test is an input.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedWeightedSeries_iteratedFDeriv {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (f : I → E → ℂ) (b : ℕ → I → ℝ) (W : E → ℝ)
    (hW : ∀ x, ∃ ε C : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball x ε, W y ≤ C)
    (hf : ∀ i, ContDiff ℝ r (f i))
    (hb : ∀ k ≤ r, Summable (b k)) (hb0 : ∀ k ≤ r, ∀ i, 0 ≤ b k i)
    (hd : ∀ k ≤ r, ∀ i x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ b k i * W x) :
    ∀ k ≤ r, ∀ x,
      Summable (fun i => ‖iteratedFDeriv ℝ k (f i) x‖) ∧
      iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x =
        ∑' i, iteratedFDeriv ℝ k (f i) x := by
  have hs k (hk : k ≤ r) x : Summable (fun i => ‖iteratedFDeriv ℝ k (f i) x‖) :=
    ((hb k hk).mul_right (W x)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => hd k hk i x)
  intro k
  induction k with
  | zero =>
      intro hk x
      refine ⟨hs 0 hk x, ?_⟩
      simp_rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.map_tsum
  | succ k ih =>
      intro hk x
      have hkr : k < r := by omega
      have heq : (iteratedFDeriv ℝ k fun y => ∑' i, f i y) =
          fun y => ∑' i, iteratedFDeriv ℝ k (f i) y :=
        funext (fun y => (ih (by omega) y).2)
      have hj := renormalizedWeightedSeries_hasFDerivAt
        (fun i => iteratedFDeriv ℝ k (f i)) (b k) (b (k + 1)) W hW
        (hb k (by omega)) (hb (k + 1) hk) (hb0 (k + 1) hk)
        (fun i => (hf i).differentiable_iteratedFDeriv (by exact_mod_cast hkr))
        (hd k (by omega)) (fun i y => ?_) x
      · refine ⟨hs (k + 1) hk x, ?_⟩
        simp_rw [iteratedFDeriv_succ_eq_comp_left]
        rw [heq]
        simp only [Function.comp_apply]
        rw [hj.2.2.fderiv]
        exact (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (k + 1) => E) ℂ).symm.toContinuousLinearEquiv.map_tsum
      · simpa only [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_map,
          Function.comp_apply] using hd (k + 1) hk i y

/-- Smooth weighted spatial series remain smooth, and retain the SAME
weight on every mixed jet. Local boundedness is enough: moments are not
replaced by a global position-independent test budget (Theorem 5.17 [`thm:conditional-renormalized-trees`]).
This closure result is applied before a remaining child derivative acts. -/
theorem renormalizedWeightedSeries_smooth {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : I → E → ℂ) (b : ℕ → I → ℝ) (W : E → ℝ)
    (hW : ∀ x, ∃ ε C : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball x ε, W y ≤ C)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ k, Summable (b k)) (hb0 : ∀ k i, 0 ≤ b k i)
    (hd : ∀ k i x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ b k i * W x) :
    ContDiff ℝ ∞ (fun y => ∑' i, f i y) ∧
    ∀ k x, ‖iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x‖ ≤
      (∑' i, b k i) * W x := by
  have he k x := renormalizedWeightedSeries_iteratedFDeriv k f b W hW
    (fun i => (hf i).of_le (by simp)) (fun m _ => hb m)
    (fun m _ => hb0 m) (fun m _ => hd m) k le_rfl x
  have hdiff k : Differentiable ℝ (fun y => iteratedFDeriv ℝ k
      (fun z => ∑' i, f i z) y) := by
    have heq : (fun y => iteratedFDeriv ℝ k (fun z => ∑' i, f i z) y) =
        fun y => ∑' i, iteratedFDeriv ℝ k (f i) y := funext (fun y => (he k y).2)
    rw [heq]
    intro x
    apply (renormalizedWeightedSeries_hasFDerivAt
      (fun i => iteratedFDeriv ℝ k (f i)) (b k) (b (k + 1)) W hW
      (hb k) (hb (k + 1)) (hb0 (k + 1))
      (fun i => (hf i).differentiable_iteratedFDeriv (by exact_mod_cast (ENat.natCast_lt_top k)))
      (hd k) (fun i y => ?_) x).2.2.differentiableAt
    simpa only [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_map,
      Function.comp_apply] using hd (k + 1) i y
  refine ⟨contDiff_iff_continuous_differentiable.mpr
    ⟨fun m _ => (hdiff m).continuous, fun m _ => hdiff m⟩, ?_⟩
  intro k x
  rw [(he k x).2]
  exact (norm_tsum_le_tsum_norm (he k x).1).trans
    (((he k x).1.tsum_le_tsum (fun i => hd k i x)
      ((hb k).mul_right (W x))).trans_eq (tsum_mul_right))

/-- Continuous spatial weights are locally bounded even when they grow
at infinity. In particular this applies to the polynomial and stretched
weights used above (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedContinuousWeight_locallyBounded {E : Type*}
    [PseudoMetricSpace E] (W : E → ℝ) (hW : Continuous W) :
    ∀ x, ∃ ε C : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball x ε, W y ≤ C := by
  intro x
  have hn : ∀ᶠ y in nhds x, W y < W x + 1 :=
    hW.continuousAt.eventually (gt_mem_nhds (by linarith : W x < W x + 1))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp hn
  exact ⟨ε, W x + 1, hε, fun y hy => (hb y hy).le⟩

/-- Weighted transport through the ACTUAL initial child, with all other
child positions as parameters. The raw integrands include R, the anchor
mask and V₀. Their weighted jet envelopes imply absolute convergence,
smoothness and every mixed derivative identity, retaining the exact
child factorial. No weight is replaced by its global supremum.
This is an interchange step, not the recursive Wick-envelope estimate
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedInitialEndpoint_weightedMixedJets {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4) (pinned : Bool)
    (F : E → RenormalizedTest (k + 2)) (W : E → ℝ) (hW : Continuous W)
    (b : ℕ → (ℤ × ℤ) × RGAnchoredPositionTuple (k + 1) → ℝ)
    (hf : ∀ z, ContDiff ℝ ∞ (renormalizedInitialMixedIntegrand V₀ k α pinned F z))
    (hb : ∀ d, Summable (b d)) (hb0 : ∀ d z, 0 ≤ b d z)
    (hd : ∀ d z p, ‖iteratedFDeriv ℝ d
      (renormalizedInitialMixedIntegrand V₀ k α pinned F z) p‖ ≤ b d z * W p) :
    ContDiff ℝ ∞ (fun p => renormalizedInitialEndpoint V₀ k α pinned (F p)) ∧
    ∀ d p,
      Summable (fun z => ‖iteratedFDeriv ℝ d
        (renormalizedInitialMixedIntegrand V₀ k α pinned F z) p‖) ∧
      iteratedFDeriv ℝ d (fun p => renormalizedInitialEndpoint V₀ k α pinned (F p)) p =
        (Nat.factorial (k + 2) : ℂ)⁻¹ •
          ∑' z, iteratedFDeriv ℝ d
            (renormalizedInitialMixedIntegrand V₀ k α pinned F z) p ∧
      ‖iteratedFDeriv ℝ d (fun p => renormalizedInitialEndpoint V₀ k α pinned (F p)) p‖ ≤
        (Nat.factorial (k + 2) : ℝ)⁻¹ * (∑' z, b d z) * W p := by
  let g := renormalizedInitialMixedIntegrand V₀ k α pinned F
  have hw := renormalizedContinuousWeight_locallyBounded W hW
  have he d p := renormalizedWeightedSeries_iteratedFDeriv d g b W hw
    (fun z => (hf z).of_le (by simp)) (fun m _ => hb m)
    (fun m _ => hb0 m) (fun m _ => hd m) d le_rfl p
  have hs := renormalizedWeightedSeries_smooth g b W hw hf hb hb0 hd
  have hfun : (fun p => renormalizedInitialEndpoint V₀ k α pinned (F p)) =
      fun p => (Nat.factorial (k + 2) : ℂ)⁻¹ * ∑' z, g z p := by
    funext p
    apply renormalizedInitialEndpoint_eq_mixedSeries
    have h0 : Summable (fun z => ‖g z p‖) := by
      simpa only [norm_iteratedFDeriv_zero] using (he 0 p).1
    exact h0.of_norm
  rw [hfun]
  refine ⟨?_, fun d p => ?_⟩
  · simpa only [smul_eq_mul] using hs.1.const_smul (Nat.factorial (k + 2) : ℂ)⁻¹
  ·
    have heq : iteratedFDeriv ℝ d
        (fun p => (Nat.factorial (k + 2) : ℂ)⁻¹ * ∑' z, g z p) p =
        (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑' z, iteratedFDeriv ℝ d (g z) p := by
      change iteratedFDeriv ℝ d
        (fun p => (Nat.factorial (k + 2) : ℂ)⁻¹ • (∑' z, g z p)) p = _
      rw [iteratedFDeriv_const_smul_apply' ((hs.1.of_le (by simp)).contDiffAt), (he d p).2]
    refine ⟨(he d p).1, heq, ?_⟩
    rw [heq, norm_smul, norm_inv, Complex.norm_natCast]
    rw [← (he d p).2]
    exact (mul_le_mul_of_nonneg_left (hs.2 d p)
      (inv_nonneg.mpr (Nat.cast_nonneg (Nat.factorial (k + 2))))).trans_eq (by ring)

/-- Subgraphs cannot increase the selected spatial tree cost. This is
used when the union of child trees and Wick spanning lines has redundant
edges (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedSourceTreeCost_mono {n : ℕ} (s₀ : ℝ)
    (x : Fin n → ℤ × ℤ) {T G : SimpleGraph (Fin n)} (hTG : T ≤ G) :
    conditionalRGPositionTreeCost s₀ x T ≤ conditionalRGPositionTreeCost s₀ x G := by
  unfold conditionalRGPositionTreeCost
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with ht hg hg
  · exact le_rfl
  · exact (hg ⟨ht.1, hTG ht.2⟩).elim
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- The source minimum-tree weight is controlled by ANY connected
spatial graph, including a union of child spatial trees and Wick lines.
The graph need not already be a tree: its spanning tree is extracted
here, rather than required as a hypothesis.
-/
theorem renormalizedSourceTreeWeight_le_connected_cost {n : ℕ}
    (a : ℝ) (ha : 0 ≤ a) (s₀ : ℝ) (x : Fin n → ℤ × ℤ)
    (G : SimpleGraph (Fin n)) (hc : G.Connected) :
    Real.exp (a * conditionalRGPositionTreeLength s₀ x) ≤
      Real.exp (a * conditionalRGPositionTreeCost s₀ x G) := by
  obtain ⟨T, hTG, hT⟩ := hc.exists_isTree_le
  exact (renormalizedSourceTreeWeight_le_cost a ha s₀ x T hT).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (renormalizedSourceTreeCost_mono s₀ x hTG) ha))

/-- Tonelli for the independent relative coordinates of all children.
The fibers may depend on the child degree. This proves joint summability
before any order of child evaluation is chosen (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedChildProduct_summable
    {I : Type*} [Fintype I] {Y : I → Type*}
    (w : (i : I) → Y i → ℝ) (B : I → ℝ)
    (hn : ∀ i y, 0 ≤ w i y) (hs : ∀ i, Summable (w i))
    (hb : ∀ i, ∑' y, w i y ≤ B i) :
    Summable (fun y : (i : I) → Y i => ∏ i, w i (y i)) ∧
      (∑' y : (i : I) → Y i, ∏ i, w i (y i)) ≤ ∏ i, B i := by
  have hfinite (S : Finset ((i : I) → Y i)) :
      (∑ y ∈ S, ∏ i, w i (y i)) ≤ ∏ i, B i := by
    let box : (i : I) → Finset (Y i) := fun i => S.image (fun y => y i)
    calc
      _ ≤ ∑ y ∈ Fintype.piFinset box, ∏ i, w i (y i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          simp only [Fintype.mem_piFinset]
          exact fun i => Finset.mem_image_of_mem (fun y => y i) hy
        · exact fun y _ _ => Finset.prod_nonneg (fun i _ => hn i (y i))
      _ = ∏ i, ∑ y ∈ box i, w i y := (Finset.prod_univ_sum box w).symm
      _ ≤ ∏ i, B i := by
        apply Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun y _ => hn i y))
        exact fun i _ => ((hs i).sum_le_tsum (box i) (fun y _ => hn i y)).trans (hb i)
  exact ⟨summable_of_sum_le (fun y => Finset.prod_nonneg (fun i _ => hn i (y i))) hfinite,
    Real.tsum_le_of_sum_le (fun y => Finset.prod_nonneg (fun i _ => hn i (y i))) hfinite⟩

/-- Explicit joint envelope for one differentiated Wick channel. The
nonnegative coefficient c contains that channel's Gram cost and label
multiplicity. Child weights and factorials stay in w, and the vertex
factorial is retained separately. The shell rows may depend on ALL child
relative positions (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedJointWickEnvelope
    {I V X : Type*} [Fintype I] [Fintype V] [AddCommGroup X]
    {Y : I → Type*} (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (c : ℝ) (branches : ℕ) (w : (i : I) → Y i → ℝ)
    (row : ((i : I) → Y i) → {v : V // v ≠ root} → X → ℝ)
    (p : ((i : I) → Y i) × {x : V → X // x root = 0}) : ℝ :=
  c * (Nat.factorial branches : ℝ)⁻¹ * (∏ i, w i (p.1 i)) *
    ∏ i, row p.1 i (p.2.1 i.1 - p.2.1 (renormalizedAnchorParent G hc root i))

/-- The explicit product envelope is summable jointly in every child
relative coordinate and every pinned anchor. Its mass is bounded by the
product of the child weighted norms and spanning-shell row norms. There
is no assumed bound on the tensor evaluation or on a completed vertex. -/
theorem renormalizedJointWickEnvelope_summable
    {I V X : Type*} [Fintype I] [Fintype V] [AddCommGroup X]
    {Y : I → Type*} (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (c : ℝ) (hc0 : 0 ≤ c) (branches : ℕ)
    (w : (i : I) → Y i → ℝ) (N : I → ℝ)
    (hw : ∀ i y, 0 ≤ w i y) (hws : ∀ i, Summable (w i))
    (hN : ∀ i, ∑' y, w i y ≤ N i)
    (row : ((i : I) → Y i) → {v : V // v ≠ root} → X → ℝ)
    (B : {v : V // v ≠ root} → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hr : ∀ y i x, 0 ≤ row y i x)
    (hrs : ∀ y i, Summable (row y i)) (hrB : ∀ y i, ∑' x, row y i x ≤ B i) :
    Summable (renormalizedJointWickEnvelope G hc root c branches w row) ∧
      (∑' p, renormalizedJointWickEnvelope G hc root c branches w row p) ≤
        c * (Nat.factorial branches : ℝ)⁻¹ * (∏ i, N i) * ∏ i, B i := by
  have hwprod := renormalizedChildProduct_summable w N hw hws hN
  have hp := renormalizedGraphAnchor_relative_majorant G hc root row B hr hrs hrB
    (fun y => ∏ i, w i (y i)) (fun y => Finset.prod_nonneg (fun i _ => hw i (y i)))
    hwprod.1
  have heq : renormalizedJointWickEnvelope G hc root c branches w row =
      fun p => (c * (Nat.factorial branches : ℝ)⁻¹) *
        ((∏ i, w i (p.1 i)) * ∏ i, row p.1 i
          (p.2.1 i.1 - p.2.1 (renormalizedAnchorParent G hc root i))) := by
    funext p
    simp only [renormalizedJointWickEnvelope, mul_assoc]
  rw [heq]
  refine ⟨hp.1.mul_left _, ?_⟩
  rw [tsum_mul_left]
  have hpos : 0 ≤ c * (Nat.factorial branches : ℝ)⁻¹ := by positivity
  calc
    _ ≤ (c * (Nat.factorial branches : ℝ)⁻¹) *
        ((∑' y : (i : I) → Y i, ∏ i, w i (y i)) * ∏ i, B i) :=
      mul_le_mul_of_nonneg_left hp.2 hpos
    _ ≤ _ := by
      have hposB : 0 ≤ ∏ i, B i := Finset.prod_nonneg (fun i _ => hB i)
      have h := mul_le_mul_of_nonneg_right hwprod.2 hposB
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hpos

/-- Absolute joint spatial bound for an ACTUAL Gram contraction with
independent weighted child kernels. The Gram vectors may depend on all
positions; shell offsets may depend on all child relative coordinates.
This is the explicit envelope, before the distributional child transport.
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedJointWick_weighted_gram
    {I V X H : Type*} [Fintype I] [Fintype V] [AddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Y : I → Type*} {m : ℕ}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (a σ : ℝ) (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (K : (i : I) → Y i → ℂ) (L : (i : I) → Y i → ℝ)
    (hL : ∀ i y, 0 ≤ L i y)
    (hsK : ∀ i, Summable (fun y => ‖K i y‖ * renormalizedStretchedWeight a σ (L i y)))
    (edge : ((i : I) → Y i) → {v : V // v ≠ root} → X → ℂ)
    (l : ((i : I) → Y i) → {v : V // v ≠ root} → X → ℝ)
    (hl : ∀ y i x, 0 ≤ l y i x)
    (B : {v : V // v ≠ root} → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hse : ∀ y i, Summable (fun x => ‖edge y i x‖ * renormalizedStretchedWeight a σ (l y i x)))
    (hBe : ∀ y i, ∑' x, ‖edge y i x‖ * renormalizedStretchedWeight a σ (l y i x) ≤ B i)
    (left right : ((i : I) → Y i) × {x : V → X // x root = 0} → Fin m → H)
    (hleft : ∀ p i, ‖left p i‖ ≤ 1) (hright : ∀ p i, ‖right p i‖ ≤ 1)
    (z : ℂ) (branches : ℕ) :
    let d := fun (p : ((i : I) → Y i) × {x : V → X // x root = 0}) i =>
      p.2.1 i.1 - p.2.1 (renormalizedAnchorParent G hc root i)
    let f := fun p => z * (Nat.factorial branches : ℂ)⁻¹ *
      (∏ i, K i (p.1 i)) * (∏ i, edge p.1 i (d p i)) *
        (Matrix.of fun i j => inner ℂ (left p i) (right p j)).det
    let W := fun p => renormalizedStretchedWeight a σ
      ((∑ i, L i (p.1 i)) + ∑ i, l p.1 i (d p i))
    Summable (fun p => ‖f p‖ * W p) ∧
      (∑' p, ‖f p‖ * W p) ≤ ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (∏ i, ∑' y, ‖K i y‖ * renormalizedStretchedWeight a σ (L i y)) * ∏ i, B i := by
  intro d f W
  let w := fun i y => ‖K i y‖ * renormalizedStretchedWeight a σ (L i y)
  let row := fun y i x => ‖edge y i x‖ * renormalizedStretchedWeight a σ (l y i x)
  have he := renormalizedJointWickEnvelope_summable G hc root ‖z‖ (norm_nonneg _) branches
    w (fun i => ∑' y, w i y) (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hsK (fun _ => le_rfl)
    row B hB (fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hse hBe
  have hpoint (p : ((i : I) → Y i) × {x : V → X // x root = 0}) :
      ‖f p‖ * W p ≤ renormalizedJointWickEnvelope G hc root ‖z‖ branches w row p := by
    have hgram := shortMemory_normalized_gram_det_le_one _ _ (hleft p) (hright p)
    have hnorm : ‖f p‖ ≤ ‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        (∏ i, ‖K i (p.1 i)‖) * ∏ i, ‖edge p.1 i (d p i)‖ := by
      dsimp only [f]
      simp only [norm_mul, norm_prod, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hgram (by positivity)).trans_eq (mul_one _)
    have hweight : W p ≤ (∏ i, renormalizedStretchedWeight a σ (L i (p.1 i))) *
        ∏ i, renormalizedStretchedWeight a σ (l p.1 i (d p i)) :=
      (renormalizedStretchedWeight_add a σ _ _ ha hσ
        (Finset.sum_nonneg (fun i _ => hL i _))
        (Finset.sum_nonneg (fun i _ => hl _ i _))).trans
        (mul_le_mul (renormalizedStretchedWeight_sum _ a σ ha hσ _ (fun i => hL i _))
          (renormalizedStretchedWeight_sum _ a σ ha hσ _ (fun i => hl _ i _))
          (Real.exp_pos _).le (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)))
    have h := mul_le_mul hnorm hweight (Real.exp_pos _).le (by positivity)
    simpa only [renormalizedJointWickEnvelope, w, row, d, Finset.prod_mul_distrib,
      mul_assoc, mul_left_comm, mul_comm] using h
  have hs := he.1.of_nonneg_of_le (fun p => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hpoint
  exact ⟨hs, (hs.tsum_le_tsum hpoint he.1).trans he.2⟩

universe u v

/-- Independent spatial choices in child evaluation order. This keeps
all child degree-dependent position carriers (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] def RenormalizedTensorChoices {I : Type u} (Y : I → Type v) : List I → Type v
  | [] => PUnit
  | i :: l => Y i × RenormalizedTensorChoices Y l

/-- The actual ordered tensor integrand for spatial-series children.
It updates exactly the positions updated by renormalizedTensorEvaluation;
no coupled cumulant or external test is factorized (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedTensorSpatialIntegrand
    {s : ℕ} (degree : Fin s → ℕ) {Y : Fin s → Type*}
    (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i)) :
    (l : List (Fin s)) →
    (((i : Fin s) → RenormalizedPositions (degree i)) → ℂ) →
    ((i : Fin s) → RenormalizedPositions (degree i)) →
    RenormalizedTensorChoices Y l → ℂ
  | [], F, x, _ => F x
  | i :: l, F, x, p => K i p.1 *
      renormalizedTensorSpatialIntegrand degree K position l F
        (Function.update x i (position i p.1)) p.2

/-- Fubini for the actual nested child evaluations. Absolute JOINT
summability suffices, including when some child coefficients vanish.
The proof never gives a divergent inner sum the value of an integral. -/
theorem renormalizedTensor_fold_eq_jointSeries_of_summable
    {s : ℕ} (degree : Fin s → ℕ) {Y : Fin s → Type*}
    (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (l : List (Fin s))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ)
    (x : (i : Fin s) → RenormalizedPositions (degree i))
    (hs : Summable (fun p => ‖renormalizedTensorSpatialIntegrand degree K position l F x p‖)) :
    (l.foldr (fun i rest x => ∑' y, K i y * rest (Function.update x i (position i y))) F) x =
      ∑' p, renormalizedTensorSpatialIntegrand degree K position l F x p := by
  induction l generalizing x with
  | nil => simp [renormalizedTensorSpatialIntegrand, RenormalizedTensorChoices]
  | cons i l ih =>
      change (∑' y, K i y *
        (l.foldr (fun i rest x => ∑' y, K i y * rest (Function.update x i (position i y))) F)
          (Function.update x i (position i y))) = _
      calc
        _ = ∑' y, K i y * ∑' p, renormalizedTensorSpatialIntegrand degree K position l F
            (Function.update x i (position i y)) p := by
          apply tsum_congr
          intro y
          by_cases hy : K i y = 0
          · simp only [hy, zero_mul]
          · rw [ih (Function.update x i (position i y))]
            apply (summable_mul_left_iff (norm_ne_zero_iff.mpr hy)).mp
            simpa only [renormalizedTensorSpatialIntegrand, norm_mul] using hs.prod_factor y
        _ = ∑' y, ∑' p, K i y * renormalizedTensorSpatialIntegrand degree K position l F
            (Function.update x i (position i y)) p := by
          simp only [tsum_mul_left]
        _ = _ := hs.of_norm.tsum_prod.symm

/-- Transport the actual tensor evaluator with spatial-series children
into a single absolutely convergent joint sum, and bound its norm by
that same absolute sum. The full coupled test F is retained. This is the
zeroth-jet transport; local-slope and R jets require their own envelope.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedTensorEvaluation_eq_jointSeries_of_summable
    {s : ℕ} (degree : Fin s → ℕ) {Y : Fin s → Type*}
    (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ)
    (hs : Summable (fun p => ‖renormalizedTensorSpatialIntegrand degree K position
      (List.finRange s) F (fun _ _ => (0, 0)) p‖)) :
    renormalizedTensorEvaluation degree
      (fun i test => ∑' y, K i y * test (position i y)) F =
        ∑' p, renormalizedTensorSpatialIntegrand degree K position
          (List.finRange s) F (fun _ _ => (0, 0)) p ∧
    ‖renormalizedTensorEvaluation degree
      (fun i test => ∑' y, K i y * test (position i y)) F‖ ≤
        ∑' p, ‖renormalizedTensorSpatialIntegrand degree K position
          (List.finRange s) F (fun _ _ => (0, 0)) p‖ := by
  have heq := renormalizedTensor_fold_eq_jointSeries_of_summable degree K position
    (List.finRange s) F (fun _ _ => (0, 0)) hs
  change renormalizedTensorEvaluation degree
    (fun i test => ∑' y, K i y * test (position i y)) F = _ at heq
  exact ⟨heq, heq ▸ norm_tsum_le_tsum_norm hs⟩

/-- Construct every mixed-jet envelope as a FINITE sum of explicit Wick
product envelopes. Tonelli derives summability and its full product mass;
there is no summability assumption on b_d or bound on a contracted vertex.
The raw Wick-jet representation is an explicit remaining input of this
helper, not a hypothesis of the source node (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedJointWick_mixedSeries_of_rawJets
    {I V X E : Type*} [Fintype I] [Fintype V] [AddCommGroup X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : I → Type*}
    (root : V) (channels : ℕ → ℕ)
    (G : (d : ℕ) → Fin (channels d) → SimpleGraph V)
    (hc : ∀ d j, (G d j).Connected) (branches : ℕ)
    (c : (d : ℕ) → Fin (channels d) → ℝ) (hc0 : ∀ d j, 0 ≤ c d j)
    (w : (d : ℕ) → Fin (channels d) → (i : I) → Y i → ℝ)
    (N : (d : ℕ) → Fin (channels d) → I → ℝ)
    (hw : ∀ d j i y, 0 ≤ w d j i y) (hsw : ∀ d j i, Summable (w d j i))
    (hN : ∀ d j i, ∑' y, w d j i y ≤ N d j i)
    (row : (d : ℕ) → Fin (channels d) → ((i : I) → Y i) →
      {v : V // v ≠ root} → X → ℝ)
    (B : (d : ℕ) → Fin (channels d) → {v : V // v ≠ root} → ℝ)
    (hB : ∀ d j i, 0 ≤ B d j i) (hr : ∀ d j y i x, 0 ≤ row d j y i x)
    (hsr : ∀ d j y i, Summable (row d j y i))
    (hrB : ∀ d j y i, ∑' x, row d j y i x ≤ B d j i)
    (f : ((i : I) → Y i) × {x : V → X // x root = 0} → E → ℂ)
    (W : E → ℝ) (hW : Continuous W) (hW0 : ∀ x, 0 ≤ W x)
    (hf : ∀ p, ContDiff ℝ ∞ (f p))
    (hd : ∀ d p x, ‖iteratedFDeriv ℝ d (f p) x‖ ≤
      (∑ j, renormalizedJointWickEnvelope (G d j) (hc d j) root
        (c d j) branches (w d j) (row d j) p) * W x) :
    ContDiff ℝ ∞ (fun x => ∑' p, f p x) ∧
    ∀ d x, Summable (fun p => ‖iteratedFDeriv ℝ d (f p) x‖) ∧
      iteratedFDeriv ℝ d (fun x => ∑' p, f p x) x = ∑' p, iteratedFDeriv ℝ d (f p) x ∧
      ‖iteratedFDeriv ℝ d (fun x => ∑' p, f p x) x‖ ≤
        (∑ j, c d j * (Nat.factorial branches : ℝ)⁻¹ *
          (∏ i, N d j i) * ∏ i, B d j i) * W x := by
  let b := fun d p => ∑ j, renormalizedJointWickEnvelope (G d j) (hc d j) root
    (c d j) branches (w d j) (row d j) p
  have he d j := renormalizedJointWickEnvelope_summable (G d j) (hc d j) root
    (c d j) (hc0 d j) branches (w d j) (N d j) (hw d j) (hsw d j) (hN d j)
    (row d j) (B d j) (hB d j) (hr d j) (hsr d j) (hrB d j)
  have hb d : Summable (b d) := summable_sum (fun j _ => (he d j).1)
  have hb0 d p : 0 ≤ b d p := by
    apply Finset.sum_nonneg
    intro j _
    unfold renormalizedJointWickEnvelope
    exact mul_nonneg (mul_nonneg (mul_nonneg (hc0 d j) (by positivity))
      (Finset.prod_nonneg (fun i _ => hw d j i _)))
      (Finset.prod_nonneg (fun i _ => hr d j _ i _))
  have hmass d : (∑' p, b d p) ≤ ∑ j, c d j * (Nat.factorial branches : ℝ)⁻¹ *
      (∏ i, N d j i) * ∏ i, B d j i := by
    change (∑' p, ∑ j, _) ≤ _
    rw [Summable.tsum_finsetSum (fun j _ => (he d j).1)]
    exact Finset.sum_le_sum (fun j _ => (he d j).2)
  have hs := renormalizedWeightedSeries_smooth f b W
    (renormalizedContinuousWeight_locallyBounded W hW) hf hb hb0 hd
  refine ⟨hs.1, fun d x => ?_⟩
  have hj := renormalizedWeightedSeries_iteratedFDeriv d f b W
    (renormalizedContinuousWeight_locallyBounded W hW)
    (fun p => (hf p).of_le (by simp)) (fun k _ => hb k)
    (fun k _ => hb0 k) (fun k _ => hd k) d le_rfl x
  exact ⟨hj.1, hj.2, (hs.2 d x).trans (mul_le_mul_of_nonneg_right (hmass d) (hW0 x))⟩

end TiltedIsing.Impl.RG

/-!

The six theorem statements above, verbatim in their declarations, are
helper statements. Their clause mapping is:
* Independent child relative positions: dependent Y i in childProduct.
* Explicit b_d: jointWickEnvelope and the finite-channel b in mixedSeries.
* Shell rows and offsets depending on every relative coordinate: row.
* Gram/mark/multiplicity cost: c; actual Gram determinant: weighted_gram.
* Exact vertex factorial: branches! throughout; child factorials remain
  in their individual w/K, without a degree-independent replacement.
* Absolute JOINT convergence: Summable precedes each use of a joint tsum.
* Actual nested evaluation and coupled test: tensorEvaluation_eq_jointSeries.
* All mixed jets and their interchanges: mixedSeries_of_rawJets.

Remaining inequality: the hd premise of mixedSeries_of_rawJets must be
DERIVED for the mixed Wick integrands obtained after recursive local-slope
and R child evaluation. The spatial-series tensor transport covers the
zeroth-jet part; it does not identify these derivative channels. Thus
hvertex, the unconditional weighted comparison and the source nodes are
NOT asserted. No counterexample to their weighted inequality was found.

Scale bookkeeping is unchanged: sum f_i=2q+n; shell/Gram costs give
sigma^(q-2(m-1)), child dimensions sigma^(2m-q-n/2), hence sigma^(2-n/2).
Localization across gap d must then give 2^(-r(n)d), with r(2)=2, r(4)=1,
and r(n)=0 for even n>=6. With history losses the exponent is
(2-n/2-r(n)+loss*n)d. That bookkeeping is not derived here for the nested jets.
-/
