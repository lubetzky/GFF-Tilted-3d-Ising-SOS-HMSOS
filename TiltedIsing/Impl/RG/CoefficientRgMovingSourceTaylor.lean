-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Tactic

/-!
# The source-monomial expansion of the moving first step

The coefficient of one input tuple of the moving first step with sources is a
finite product of exponential polynomials of the sources (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]): the
pattern multipliers `∏_{e ∈ P} e^{A(e)}` and the pure source factors
`K_e (e^{A(e)} - 1)`. This file proves that the product of the vertex series
(`movingSourceVertexSeries`) converges absolutely, at every source, to the
actual tuple coefficient, so its coefficients are the coefficients of `A^m`
(Theorem 5.13 [`thm:bulk-first-step`]: "the coefficient of `A^m` includes `1/m!`").

The general tool is the absolutely convergent evaluation `MvAbsEval` of a
multivariate power series and its multiplicativity (the Cauchy product over the
antidiagonals of `σ →₀ ℕ`, `Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal`).

The expansion of the whole source part (`MovingFirstStepSignedSourceExpansion`)
is then proved from the absolute summability of the double family
(tuples × monomials): `movingFirstStepSignedSourceExpansion_of_summable`. That
summability is the source-marked bound of the first step (eq. (5.10) [`eq:source-marked-norm`],
Theorem 5.13 [`thm:bulk-first-step`]) for the moving fast covariance (Lemma 5.27 [`lem:moving-first-integration`]: "the proof of
`thm:bulk-first-step` applies uniformly to the fast part"); it is NOT proved here.
-/

@[expose] public section

open Classical
open scoped BigOperators Nat

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge Finset

/-! ## Absolutely convergent evaluation of multivariate power series -/

section MvAbsEval

variable {σ : Type*}

/-- The value of the monomial `x^n = ∏_e x_e^{n_e}`. -/
noncomputable def mvMonomialValue (x : σ → ℂ) (n : σ →₀ ℕ) : ℂ :=
  n.prod fun e k => x e ^ k

theorem mvMonomialValue_add (x : σ → ℂ) (k l : σ →₀ ℕ) :
    mvMonomialValue x (k + l) = mvMonomialValue x k * mvMonomialValue x l :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

@[simp] theorem mvMonomialValue_zero_index (x : σ → ℂ) : mvMonomialValue x 0 = 1 := by
  simp [mvMonomialValue]

theorem mvMonomialValue_zero_point {n : σ →₀ ℕ} (hn : n ≠ 0) :
    mvMonomialValue (0 : σ → ℂ) n = 0 := by
  obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.mpr hn
  unfold mvMonomialValue Finsupp.prod
  refine Finset.prod_eq_zero he ?_
  simp [Finsupp.mem_support_iff.mp he]

/-- `Φ` converges absolutely at `x` to `c`. -/
def MvAbsEval (Φ : MvPowerSeries σ ℂ) (x : σ → ℂ) (c : ℂ) : Prop :=
  Summable (fun n => ‖MvPowerSeries.coeff n Φ * mvMonomialValue x n‖) ∧
    HasSum (fun n => MvPowerSeries.coeff n Φ * mvMonomialValue x n) c

theorem MvAbsEval.one (x : σ → ℂ) : MvAbsEval (1 : MvPowerSeries σ ℂ) x 1 := by
  have h : (fun n => MvPowerSeries.coeff n (1 : MvPowerSeries σ ℂ) * mvMonomialValue x n) =
      fun n => if n = 0 then 1 else 0 := by
    funext n
    rw [MvPowerSeries.coeff_one]
    split_ifs with hn
    · subst hn; simp
    · simp
  have h' := congrFun h
  refine ⟨?_, ?_⟩
  · simp only [h']
    exact (hasSum_ite_eq (0 : σ →₀ ℕ) (1 : ℝ)).summable.congr fun n => by split_ifs <;> simp
  · simp only [h']
    exact hasSum_ite_eq _ _

theorem MvAbsEval.C_mul {Φ : MvPowerSeries σ ℂ} {x : σ → ℂ} {c : ℂ} (h : MvAbsEval Φ x c)
    (a : ℂ) : MvAbsEval (MvPowerSeries.C a * Φ) x (a * c) := by
  refine ⟨(h.1.mul_left ‖a‖).congr fun n => ?_, ?_⟩
  · simp only [MvPowerSeries.coeff_C_mul, mul_assoc, norm_mul]
  · convert h.2.mul_left a using 1
    funext n
    rw [MvPowerSeries.coeff_C_mul, mul_assoc]

theorem MvAbsEval.sub {Φ Ψ : MvPowerSeries σ ℂ} {x : σ → ℂ} {a b : ℂ}
    (hΦ : MvAbsEval Φ x a) (hΨ : MvAbsEval Ψ x b) : MvAbsEval (Φ - Ψ) x (a - b) := by
  simp only [MvAbsEval, map_sub, sub_mul]
  refine ⟨?_, hΦ.2.sub hΨ.2⟩
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
    (hΦ.1.add hΨ.1)

theorem MvAbsEval.mul {Φ Ψ : MvPowerSeries σ ℂ} {x : σ → ℂ} {a b : ℂ}
    (hΦ : MvAbsEval Φ x a) (hΨ : MvAbsEval Ψ x b) : MvAbsEval (Φ * Ψ) x (a * b) := by
  set f : (σ →₀ ℕ) → ℂ := fun n => MvPowerSeries.coeff n Φ * mvMonomialValue x n
  set g : (σ →₀ ℕ) → ℂ := fun n => MvPowerSeries.coeff n Ψ * mvMonomialValue x n
  have hterm : ∀ n, MvPowerSeries.coeff n (Φ * Ψ) * mvMonomialValue x n =
      ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2 := by
    intro n
    rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, mvMonomialValue_add]
    simp only [f, g]
    ring
  have hprod : Summable fun z : (σ →₀ ℕ) × (σ →₀ ℕ) => ‖f z.1‖ * ‖g z.2‖ :=
    hΦ.1.mul_of_nonneg hΨ.1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hfg : Summable fun z : (σ →₀ ℕ) × (σ →₀ ℕ) => f z.1 * g z.2 :=
    Summable.of_norm (by simpa only [norm_mul] using hprod)
  have hnorm := summable_sum_mul_antidiagonal_of_summable_mul
    (f := fun n => ‖f n‖) (g := fun n => ‖g n‖) hprod
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hnorm
    rw [hterm]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul]
  · have hs := summable_sum_mul_antidiagonal_of_summable_mul hfg
    have heq := hΦ.2.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hΨ.2.summable hfg
    rw [hΦ.2.tsum_eq, hΨ.2.tsum_eq] at heq
    rw [heq]
    simp only [hterm]
    exact hs.hasSum

theorem MvAbsEval.prod {V : Type*} (s : Finset V) {Φ : V → MvPowerSeries σ ℂ}
    {x : σ → ℂ} {c : V → ℂ} (h : ∀ v ∈ s, MvAbsEval (Φ v) x (c v)) :
    MvAbsEval (∏ v ∈ s, Φ v) x (∏ v ∈ s, c v) := by
  induction s using Finset.induction_on with
  | empty => simpa using MvAbsEval.one x
  | insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv]
      exact (h v (Finset.mem_insert_self v s)).mul
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

/-- At the zero point the evaluation is the constant coefficient. -/
theorem MvAbsEval.eq_coeff_zero {Φ : MvPowerSeries σ ℂ} {c : ℂ}
    (h : MvAbsEval Φ (0 : σ → ℂ) c) : c = MvPowerSeries.coeff 0 Φ := by
  have h0 : (fun n => MvPowerSeries.coeff n Φ * mvMonomialValue (0 : σ → ℂ) n) =
      fun n => if n = 0 then MvPowerSeries.coeff 0 Φ else 0 := by
    funext n
    split_ifs with hn
    · subst hn; simp
    · simp [mvMonomialValue_zero_point hn]
  have h2 := h.2
  rw [h0] at h2
  exact h2.unique (hasSum_ite_eq _ _)

end MvAbsEval

/-! ## The exponential series of one edge -/

theorem movingSourceExpSeries_coeff_single (e : FirstSourceEdge) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single e k) (movingSourceExpSeries e) =
      ((k ! : ℕ) : ℂ)⁻¹ := by
  change (if _ then _ else _) = _
  simp

theorem movingSourceExpSeries_coeff_of_not_mem (e : FirstSourceEdge) (n : FirstSourceEdge →₀ ℕ)
    (hn : n ∉ Set.range (Finsupp.single e)) :
    MvPowerSeries.coeff n (movingSourceExpSeries e) = 0 := by
  change (if _ then _ else _) = _
  rw [ite_eq_right_iff]
  intro h
  exact absurd ⟨n e, h.symm⟩ hn

theorem movingSourceExpSeries_absEval (e : FirstSourceEdge) (x : FirstSourceEdge → ℂ) :
    MvAbsEval (movingSourceExpSeries e) x (Complex.exp (x e)) := by
  have hinj : Function.Injective (Finsupp.single e : ℕ → FirstSourceEdge →₀ ℕ) :=
    Finsupp.single_injective e
  have hcomp : ∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single e k) (movingSourceExpSeries e) *
      mvMonomialValue x (Finsupp.single e k) = x e ^ k / (k ! : ℂ) := by
    intro k
    rw [movingSourceExpSeries_coeff_single]
    simp [mvMonomialValue, Finsupp.prod_single_index, div_eq_mul_inv, mul_comm]
  have hzero : ∀ n ∉ Set.range (Finsupp.single e),
      MvPowerSeries.coeff n (movingSourceExpSeries e) * mvMonomialValue x n = 0 := by
    intro n hn
    rw [movingSourceExpSeries_coeff_of_not_mem e n hn, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (fun n hn => by simp [hzero n hn])]
    simp only [Function.comp_def, hcomp]
    exact NormedSpace.norm_expSeries_div_summable (x e)
  · rw [← hinj.hasSum_iff hzero]
    simp only [Function.comp_def, hcomp]
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (x e)

/-! ## The vertex and tuple coefficients -/

variable [LinearOrder FieldOccurrence]

/-- The extension by zero of a finite source. -/
noncomputable def movingSourceExtend (J : Finset FirstSourceEdge) (A : J → ℂ) :
    FirstSourceEdge → ℂ :=
  fun e => if h : e ∈ J then A ⟨e, h⟩ else 0

omit [LinearOrder FieldOccurrence] in
theorem movingSourceExtend_zero (J : Finset FirstSourceEdge) :
    movingSourceExtend J 0 = 0 := by
  funext e
  simp [movingSourceExtend]

omit [LinearOrder FieldOccurrence] in
/-- The physical edge source seen by a pattern edge `src e` is the source of `e`. -/
theorem movingSource_edgeSource_apply (J : Finset FirstSourceEdge) (A : J → ℂ)
    (e : FirstSourceEdge) :
    (∑ e' : J, if torusFirstStepSourceEdge e'.val = torusFirstStepSourceEdge e then A e' else 0) =
      movingSourceExtend J A e := by
  unfold movingSourceExtend
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨e, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro hbe
      exact absurd (Subtype.ext (torusFirstStepSourceEdge_injective hbe)) hb
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    intro hbe
    exact absurd (torusFirstStepSourceEdge_injective hbe ▸ b.property) h

omit [LinearOrder FieldOccurrence] in
/-- The pattern source multiplier is the product of `e^{A_e}` over the source
edges of the pattern. -/
theorem rgPlanarPatternSourceMultiplier_movingSource (P : RGPlanarPattern)
    (J : Finset FirstSourceEdge) (A : J → ℂ) :
    rgPlanarPatternSourceMultiplier P
        (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then A e else 0) =
      ∏ e ∈ movingSourcePatternEdges P, Complex.exp (movingSourceExtend J A e) := by
  unfold rgPlanarPatternSourceMultiplier movingSourcePatternEdges
  rw [← Finset.prod_preimage torusFirstStepSourceEdge (rgPlanarPatternEdges P)
    torusFirstStepSourceEdge_injective.injOn]
  · refine Finset.prod_congr rfl fun e _ => ?_
    exact congrArg Complex.exp (movingSource_edgeSource_apply J A e)
  · intro edge _ hrange
    dsimp only
    rw [Finset.sum_eq_zero, Complex.exp_zero]
    intro b _
    rw [ite_eq_right_iff]
    intro hb
    exact absurd ⟨b.val, hb⟩ hrange

omit [LinearOrder FieldOccurrence] in
/-- **Each vertex series converges absolutely to the actual vertex coefficient**
at the extended source. -/
theorem movingSourceVertexSeries_absEval
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset FirstSourceEdge) (A : J → ℂ)
    (x : FirstSourceCombinedInput) :
    MvAbsEval (movingSourceVertexSeries Q w x) (movingSourceExtend J A)
      (movingFirstSourceCoefficient Q w J A x) := by
  cases x with
  | inl p =>
      show MvAbsEval (MvPowerSeries.C (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p) *
          ∏ e ∈ movingSourcePatternEdges p.1, movingSourceExpSeries e) _
        (rgPlanarPatternSourceMultiplier p.1
          (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then A e else 0) *
          firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p)
      rw [rgPlanarPatternSourceMultiplier_movingSource]
      have h := (MvAbsEval.prod (movingSourcePatternEdges p.1) fun e _ =>
        movingSourceExpSeries_absEval e (movingSourceExtend J A)).C_mul
          (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p)
      rwa [mul_comm (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p)] at h
  | inr e =>
      show MvAbsEval (MvPowerSeries.C (rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
          (torusFirstStepSourceEdge e)) * (movingSourceExpSeries e - 1)) _
        (if e ∈ J then firstSourceFreeCoefficient w (fun _ => 1)
          (fun e => if h : e ∈ J then A ⟨e, h⟩ else 0) e else 0)
      have hval : (if e ∈ J then firstSourceFreeCoefficient w (fun _ => 1)
          (fun e => if h : e ∈ J then A ⟨e, h⟩ else 0) e else 0) =
          rgPlanarBerezinEdgeCoefficient w (fun _ => 1) (torusFirstStepSourceEdge e) *
            (Complex.exp (movingSourceExtend J A e) - 1) := by
        by_cases he : e ∈ J
        · simp only [he, ↓reduceIte, firstSourceFreeCoefficient, movingSourceExtend]
          rfl
        · simp [movingSourceExtend, he]
      rw [hval]
      exact ((movingSourceExpSeries_absEval e (movingSourceExtend J A)).sub
        (MvAbsEval.one (movingSourceExtend J A))).C_mul
          (rgPlanarBerezinEdgeCoefficient w (fun _ => 1) (torusFirstStepSourceEdge e))

omit [LinearOrder FieldOccurrence] in
/-- **The tuple Taylor expansion** (PROVEN): at every finite source, the tuple
coefficient `∏_v c_v(A)` is the absolutely convergent sum of its `A^m`
coefficients times the source monomials. -/
theorem movingSourceTupleTaylor_absEval
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset FirstSourceEdge) (A : J → ℂ)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    MvAbsEval (∏ v, movingSourceVertexSeries Q w (i.2 v)) (movingSourceExtend J A)
      (∏ v, movingFirstSourceCoefficient Q w J A (i.2 v)) :=
  MvAbsEval.prod _ fun v _ => movingSourceVertexSeries_absEval Q w J A (i.2 v)

omit [LinearOrder FieldOccurrence] in
/-- The constant coefficient of the tuple series is the tuple coefficient at zero
source. -/
theorem movingSourceTupleTaylor_zero
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset FirstSourceEdge)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    movingSourceTupleTaylor Q w 0 i = ∏ v, movingFirstSourceCoefficient Q w J 0 (i.2 v) := by
  have h := movingSourceTupleTaylor_absEval Q w J 0 i
  rw [movingSourceExtend_zero] at h
  exact (MvAbsEval.eq_coeff_zero h).symm

omit [LinearOrder FieldOccurrence] in
/-- The source-dependent part of one tuple coefficient is the sum over `m ≠ 0`. -/
theorem movingSourceTupleTaylor_hasSum_sourcePart
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset FirstSourceEdge) (A : J → ℂ)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    HasSum (fun m : CoefficientRgFirstStepPlanarMultiIndex =>
        if m = 0 then 0 else
          movingSourceTupleTaylor Q w m i * mvMonomialValue (movingSourceExtend J A) m)
      (∏ v, movingFirstSourceCoefficient Q w J A (i.2 v) -
        ∏ v, movingFirstSourceCoefficient Q w J 0 (i.2 v)) := by
  have h := (movingSourceTupleTaylor_absEval Q w J A i).2.update 0 0
  have hz := movingSourceTupleTaylor_zero Q w J i
  convert h using 1
  · funext m
    by_cases hm : m = 0
    · subst hm
      simp
    · simp only [hm, ite_false, Function.update]
      rfl
  · rw [← hz]
    simp only [mvMonomialValue_zero_index, mul_one]
    unfold movingSourceTupleTaylor
    ring

/-! ## The expansion of the moving source part -/

variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- The double family (input tuples × source monomials `m ≠ 0`) of the source
expansion of the support `S` at the source `A`. -/
noncomputable def movingSourceDoubleTerm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (J : Finset FirstSourceEdge) (A : J → ℂ)
    (S : Finset FieldOccurrence)
    (z : FirstTreeInputTupleIndex FirstSourceCombinedInput ×
      CoefficientRgFirstStepPlanarMultiIndex) : ℂ :=
  if z.2 = 0 then 0 else
    movingSourceTupleTaylor Q K.weights z.2 z.1 * mvMonomialValue (movingSourceExtend J A) z.2 *
      (monomialBasis (firstTreeSupportWindowSize sites S)).coord
        (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
        (movingFirstSourceUnitTerm L T K y
          (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) z.1)

/-- The absolute summability of the double family on the source polydisc: the
analytic input of the expansion, i.e. the source-marked bound of the first step
(eq. (5.10) [`eq:source-marked-norm`], Theorem 5.13 [`thm:bulk-first-step`]) for the moving fast covariance (Lemma 5.27 [`lem:moving-first-integration`]). A statement; it is NOT proved here. -/
def MovingFirstStepSourceDoubleSummable
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (sourceRadius : ℝ) (J : Finset FirstSourceEdge) : Prop :=
  ∀ A : J → ℂ, (∀ e, ‖A e‖ < sourceRadius) → ∀ S : Finset FieldOccurrence,
    FirstTreePhysicalSupport S → Summable (movingSourceDoubleTerm Q K L T sites y J A S)

/-- **The expansion of the moving source part in source monomials**, PROVEN
UNDER the absolute summability of the double family: on the source polydisc,
for every support `S`, `Σ_{m ≠ 0} w(S;m) A^m` is the source-dependent part of the
moving signed kernel (Theorem 5.13 [`thm:bulk-first-step`]). The tuple expansions are proved without
premise (`movingSourceTupleTaylor_hasSum_sourcePart`); the premise only allows
summing them over the tuples in either order. -/
theorem movingFirstStepSignedSourceExpansion_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (sourceRadius : ℝ) (J : Finset FirstSourceEdge)
    (hsum : MovingFirstStepSourceDoubleSummable Q K L T sites y sourceRadius J) :
    MovingFirstStepSignedSourceExpansion Q K L T sites y sourceRadius J := by
  intro A hA S
  by_cases hS : FirstTreePhysicalSupport S
  swap
  · have h0 : (fun m : CoefficientRgFirstStepPlanarMultiIndex =>
        if m = 0 then 0 else movingFirstStepBulkKernel Q K L T sites y S m *
          ∏ e ∈ m.support, (if h : e ∈ J then A ⟨e, h⟩ else 0) ^ m e) = fun _ => 0 := by
      funext m
      by_cases hm : m = 0
      · simp [hm]
      · simp [hm, movingFirstStepBulkKernel, hS]
    rw [h0]
    simp only [movingFirstStepSignedSourcePartAt, hS, ↓reduceIte]
    exact hasSum_zero
  set d := firstTreeSupportWindowSize sites S
  set U := firstTreeWindowLabels sites d S
  set X : FirstTreeInputTupleIndex FirstSourceCombinedInput → ℂ := fun i =>
    (monomialBasis d).coord U (movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites d) i)
  set f := movingSourceDoubleTerm Q K L T sites y J A S
  have hf : Summable f := hsum A hA S hS
  -- the fibres over the tuples
  have hfibre_i : ∀ i, HasSum (fun m => f (i, m))
      ((monomialBasis d).coord U
        (movingFirstSourceSeriesTerm Q L T K y J A (firstTreeWindowSite sites d) i -
          movingFirstSourceSeriesTerm Q L T K y J 0 (firstTreeWindowSite sites d) i)) := by
    intro i
    have h := (movingSourceTupleTaylor_hasSum_sourcePart Q K.weights J A i).mul_right (X i)
    rw [movingFirstSourceSeriesTerm_eq_smul, movingFirstSourceSeriesTerm_eq_smul, ← sub_smul,
      map_smul, smul_eq_mul]
    convert h using 1
    funext m
    by_cases hm : m = 0
    · simp [f, movingSourceDoubleTerm, hm]
    · simp only [f, movingSourceDoubleTerm, X, hm, ↓reduceIte]
      rfl
  have htot_i := hf.hasSum.prod_fiberwise hfibre_i
  -- the fibres over the monomials
  have hswap : Summable fun z : CoefficientRgFirstStepPlanarMultiIndex ×
      FirstTreeInputTupleIndex FirstSourceCombinedInput => f (z.2, z.1) := hf.prod_symm
  have htot_m := hswap.hasSum.prod_fiberwise fun m => (hswap.prod_factor m).hasSum
  have hfibre_m : ∀ m : CoefficientRgFirstStepPlanarMultiIndex, (∑' i, f (i, m)) =
      if m = 0 then 0 else (∑' i, movingSourceTupleTaylor Q K.weights m i * X i) *
        mvMonomialValue (movingSourceExtend J A) m := by
    intro m
    by_cases hm : m = 0
    · simp [f, movingSourceDoubleTerm, hm]
    · simp only [hm, ↓reduceIte]
      rw [← tsum_mul_right]
      refine tsum_congr fun i => ?_
      simp only [f, movingSourceDoubleTerm, hm, ↓reduceIte, X]
      ring
  have hsw : ∑' z : CoefficientRgFirstStepPlanarMultiIndex ×
      FirstTreeInputTupleIndex FirstSourceCombinedInput, f (z.2, z.1) = ∑' z, f z :=
    (Equiv.prodComm _ _).tsum_eq f
  rw [hsw] at htot_m
  have hpart : movingFirstStepSignedSourcePartAt Q K L T sites y J A S =
      initialEndpoint_supportSign sites S * ∑' z, f z := by
    simp only [movingFirstStepSignedSourcePartAt, hS, ↓reduceIte]
    rw [htot_i.tsum_eq]
  rw [hpart]
  have hm := htot_m.mul_left (initialEndpoint_supportSign sites S)
  convert hm using 1
  funext m
  rw [hfibre_m m]
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte, movingFirstStepBulkKernel, hS]
    unfold mvMonomialValue movingSourceExtend Finsupp.prod
    ring

end TiltedIsing.Impl.RG

/-!
## `movingSourceTupleTaylor_absEval` (PROVEN, no premise)

```lean
theorem movingSourceTupleTaylor_absEval Q w J (A : J → ℂ) i :
    MvAbsEval (∏ v, movingSourceVertexSeries Q w (i.2 v)) (movingSourceExtend J A)
      (∏ v, movingFirstSourceCoefficient Q w J A (i.2 v))
```

* Source: Step 6 of the proof of Proposition 5.12 [`st:first-sources`] (vertex coefficients: pattern multipliers
  `∏_{e∈P} e^{A(e)}`, `rgPlanarPatternSourceMultiplier`; pure source vertices
  `K_e (e^{A(e)} - 1)`, `firstSourceFreeCoefficient`), Theorem 5.13 [`thm:bulk-first-step`].
* For every finite source, at every point (no radius): the tuple coefficient is
  the absolutely convergent multi-index series of its `A^m` coefficients.
  Method: one-variable exponential series (`NormedSpace.expSeries_div_hasSum_exp`)
  and the Cauchy product over the antidiagonals of `σ →₀ ℕ`
  (`Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal`, Mathlib).

## `movingFirstStepSignedSourceExpansion_of_summable`

```lean
theorem movingFirstStepSignedSourceExpansion_of_summable Q K L T sites y sourceRadius J
    (hsum : MovingFirstStepSourceDoubleSummable Q K L T sites y sourceRadius J) :
    MovingFirstStepSignedSourceExpansion Q K L T sites y sourceRadius J
```

* PROVEN UNDER `hsum`: absolute summability, on the polydisc and for every
  physical support `S`, of the double family
  `(i, m) ↦ [m ≠ 0] w_i(m) A^m coord_S(X_i)`.
* `hsum` is the analytic content of eq. (5.10) [`eq:source-marked-norm`] (Theorem 5.13 [`thm:bulk-first-step`]) for
  the moving fast covariance (Lemma 5.27 [`lem:moving-first-integration`], "the proof of `thm:bulk-first-step`
  applies uniformly to the fast part"): the source's tree bounds are bounds on the
  absolute values of exactly these tuple contributions. It is NOT proved here and
  is not a premise of any source statement.
-/
