-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVGaussianTransfer
public import TiltedIsing.Impl.RG.ReferenceUVTorusTestedScalarSplit
import TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingTraceProductOrder
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTraceReadout
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTrace
import TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
import TiltedIsing.Impl.RG.DiracParityReferenceFinite
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroTestBound
import Mathlib.Tactic

/-! # Opening a vacuum vertex at the prescribed Gaussian width

The empty exterior word uses the two labeled density insertions of the
opened interaction. The identity holds for every continuous even spatial
interaction at the same period and UV cutoff.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped FirstSourceGaussianBanach ENNReal NNReal

private theorem externalSubstitution_finLastCases {n d k : ℕ}
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (A : Algebra n) (X : Fin k → Algebra n) :
    (fun i => referenceUV_externalSubstitution P (Fin.lastCases A X i)) =
      Fin.lastCases (referenceUV_externalSubstitution P A) (fun i => referenceUV_externalSubstitution P (X i)) := by
  funext i
  refine Fin.lastCases (motive := fun i =>
    referenceUV_externalSubstitution P (Fin.lastCases A X i) =
      Fin.lastCases (referenceUV_externalSubstitution P A) (fun i => referenceUV_externalSubstitution P (X i)) i) ?_ ?_ i
  · simp only [Fin.lastCases_last]
  · intro j
    simp only [Fin.lastCases_castSucc]

set_option backward.isDefEq.respectTransparency false in
private theorem scalarCouplingCumulant_eq_trace (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
    let ρ := referenceUV_densityOnTorus L hL M
    grassmannScalarPart d
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) => referenceUV_externalSubstitution P V)) =
    grassmannScalarPart d
      (∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L,
        v (z.1-z.2) • gaussianCovarianceJointCumulant C
        (Fin.lastCases (referenceUV_externalSubstitution P (ρ false z.2))
          (Fin.lastCases (referenceUV_externalSubstitution P (ρ true z.1))
            (fun _ : Fin r => referenceUV_externalSubstitution P V)))) := by
  intro C V ρ
  rw [referenceUV_torusCoupling_eq_markedTraceProduct_order r L hL M h n v hv hev P]
  rw [map_add, add_eq_left, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  let K (k : ℕ) (ω : Bool) := referenceUV_torusOneMarkedCumulant (r := k)
    L hL M h n v (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) P ω
  have hK (k : ℕ) (ω : Bool) (z : ReferenceUVSquareTorus L) : grassmannScalarPart d (K k ω z) = 0 :=
    referenceUV_torusOneMarkedCumulant_scalar_zero k L hL M h n hM v hv hev P ω z
  let read := (grassmannScalarPart d).toContinuousLinearMap
  change read (r.choose k • ∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L,
    v (z.1-z.2) • (K k true z.1 * K (r-k) false z.2)) = 0
  rw [map_nsmul, ← read.integral_comp_comm]
  · have hh (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
        read (v (z.1-z.2) • (K k true z.1 * K (r-k) false z.2)) = 0 := by
      rw [map_smul, smul_eq_mul]
      change _ * grassmannScalarPart d (K k true z.1 * K (r-k) false z.2) = 0
      have hm (x y : Algebra d) : grassmannScalarPart d (x*y) =
          grassmannScalarPart d x * grassmannScalarPart d y := by
        simp [grassmannScalarPart_eq_augmentation]
      rw [hm, hK, zero_mul, mul_zero]
    simp only [Function.comp_apply, hh, integral_zero, nsmul_zero]
  · have hcont (k : ℕ) (ω : Bool) : Continuous (K k ω) :=
      referenceUV_torusOneMarkedCumulant_continuous L hL M h n v (Fin.elim0 : Fin 0 → Bool)
        (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) P ω
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (hv.comp (continuous_fst.sub continuous_snd)).smul
      (((hcont k true).comp continuous_fst).mul ((hcont (r-k) false).comp continuous_snd))

private theorem scalarTrace_readout
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (j : Fin 0 ⊕ Fin 2) :
    let u : Finset (Fin (2*d)) := ∅
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
    let S := ReferenceUVSquareTorus L
    let ρ := referenceUV_densityOnTorus L hL M
    let A := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_restoredLabeledSourceTrace L v
        (referenceUV_torusRestoredCoefficient (r := r) L hL v χ β M h n j)]) =
    (r.factorial : ℂ)⁻¹ * (monomialBasis d).coord u
      (∫ z : S × S, v (z.1-z.2) • gaussianCovarianceJointCumulant C
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
          (referenceUV_externalSubstitution P (ρ false z.2))
          (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
            (referenceUV_externalSubstitution P (ρ true z.1))
            (fun _ : Fin r => referenceUV_externalSubstitution P V)))) := by
  classical
  intro u Q T χ C V S D A
  let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
  let κ : Fin 0 → Bool := Fin.elim0
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have h2 := referenceUV_torusRestoredLabeledSourceTrace_pair (r := r) L hL M h n
    v hv hev κ φ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u j P
  let mark (i : Fin 2) : Fin (r+2) := (finSumFinEquiv (m := r) (n := 2)) (.inr (Fin.natAdd 0 i))
  let φ₀ : Fin (0+2) → ℝ × ℝ → ℂ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => 1)
  let W (i : Fin (r+2)) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ φ₀ i x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r 2 i => m))
  let Z (z : S × S) := Function.update (Function.update W (mark 0)
    (referenceUV_externalSubstitution P (D true z.1))) (mark 1)
    (referenceUV_externalSubstitution P (D false z.2))
  change (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
    referenceUV_restoredLabeledSourceTrace L v
      (referenceUV_torusRestoredCoefficient (r := r) L hL v χ β M h n j)]) =
    ((r.factorial : ℂ)*((0).factorial : ℂ))⁻¹ * (monomialBasis d).coord u
      (∫ z : S × S, v (z.1-z.2) • gaussianCovarianceJointCumulant C (Z z)) at h2
  have hp : mark 0 = Fin.castSucc (Fin.last r) := by apply Fin.ext; rfl
  have hm : mark 1 = Fin.last (r+1) := by apply Fin.ext; rfl
  have hZ (z : S × S) :
      Z z = fun i => referenceUV_externalSubstitution P
        (Fin.lastCases (D false z.2) (Fin.lastCases (D true z.1) (fun _ : Fin r => V)) i) := by
    funext i
    unfold Z
    rw [hp, hm]
    refine Fin.lastCases (motive := fun i =>
      Function.update (Function.update W (Fin.castSucc (Fin.last r))
        (referenceUV_externalSubstitution P (D true z.1))) (Fin.last (r+1))
        (referenceUV_externalSubstitution P (D false z.2)) i =
        referenceUV_externalSubstitution P (Fin.lastCases (D false z.2)
          (Fin.lastCases (D true z.1) (fun _ : Fin r => V)) i)) ?_ ?_ i
    · simp only [Function.update_self, Fin.lastCases_last]
    · intro i
      rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last i)), Fin.lastCases_castSucc]
      refine Fin.lastCases (motive := fun i =>
        Function.update W (Fin.castSucc (Fin.last r)) (referenceUV_externalSubstitution P (D true z.1))
          (Fin.castSucc i) =
        referenceUV_externalSubstitution P (Fin.lastCases (D true z.1) (fun _ : Fin r => V) i)) ?_ ?_ i
      · simp only [Function.update_self, Fin.lastCases_last]
      · intro k
        have hne : Fin.castSucc (Fin.castSucc k) ≠ Fin.castSucc (Fin.last r) :=
          fun h => (Fin.ne_of_lt (Fin.castSucc_lt_last k)) (Fin.castSucc_injective _ h)
        rw [Function.update_of_ne hne, Fin.lastCases_castSucc]
        change W ((finSumFinEquiv (m := r) (n := 2)) (.inl k)) =
          referenceUV_externalSubstitution P V
        unfold W
        rw [referenceUV_bareSpatialVertex_integral_coupling L hL M v hv hev χ φ₀ k]
  have hArg (z : S × S) :
      Z z = Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
        (referenceUV_externalSubstitution P (D false z.2))
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
          (referenceUV_externalSubstitution P (D true z.1))
          (fun _ : Fin r => referenceUV_externalSubstitution P V)) := by
    rw [hZ z, externalSubstitution_finLastCases, externalSubstitution_finLastCases]
  simp only [hArg, Nat.factorial_zero, Nat.cast_one, mul_one] at h2
  exact h2

/-- The vacuum coefficient of the canonical band at unit coupling, opened
at one vertex. The two source orders and the restored translation give
`2 * L^2`. The same potential determines the interaction and the test. -/
theorem gmt20UVBand_vacuumCoeff_succ
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (N r : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (vInf : ℝ) (hbound : ∀ z, ‖v z‖ ≤ vInf) :
    let χ : Fin 2 → Bool := Fin.addCases (motive := fun _ : Fin (0+2) => Bool)
      (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    (↑(r+1) : ℂ) * grassmannScalarPart _
      (diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL 0 N N]
        (referenceDensityTorusInteraction L hL N 1 (referenceUV_potentialFourier L v)) (r+1)) =
      (2 : ℂ) * (L : ℂ)^2 *
        ∫ᵛ z, v z ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_torusScalarDisplacementCoefficient r L hL N 0 N v χ (.inr 1)] := by
  classical
  intro χ
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  let J : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := LinearMap.id
  let C := -referenceUV_bandCovariance L hL 0 (0+(N : ℤ)) N
  let V := referenceDensityTorusInteraction L hL N 1 (referenceUV_potentialFourier L v)
  let j : Fin 0 ⊕ Fin 2 := .inr 1
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let W := referenceUV_torusRestoredCoefficient (r := r) L hL v χ α N 0 N j
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hread := scalarTrace_readout r L hL N 0 N v hv hev J j
  have htr := scalarCouplingCumulant_eq_trace r L hL N 0 N (by simp) v hv hev J
  have hconn : diracSuccessiveConnectedCoefficient [C] V (r+1) =
      ((r+1).factorial : ℂ)⁻¹ •
        gaussianCovarianceJointCumulant C
          (fun _ : Fin (r+1) => referenceUV_externalSubstitution J V) := by
    rw [← diracConnectedCoefficient_eq_cumulant]
    have hdiag : diracFieldDiagonal d =
        LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace d) +
          (LinearMap.inr ℂ (GeneratorSpace d) (GeneratorSpace d)).comp J := by
      ext x <;> simp [diracFieldDiagonal, J]
    simp only [diracSuccessiveConnectedCoefficient, diracLogMomentCoefficient,
      diracConnectedCoefficient, diracSuccessiveMoment, diracGaussianIntegration,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow,
      referenceUV_externalSubstitution]
    rw [show diracFieldDiagonal (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) = _ from hdiag]
  have hp : (r.factorial : ℂ)⁻¹ *
      grassmannScalarPart d (gaussianCovarianceJointCumulant C
        (fun _ : Fin (r+1) => referenceUV_externalSubstitution J V)) =
      (↑(r+1) : ℂ) * grassmannScalarPart d (diracSuccessiveConnectedCoefficient [C] V (r+1)) := by
    rw [hconn, map_smul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
    have hr : (↑(r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have hf : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    field_simp
  let u : Finset (Fin (2*d)) := ∅
  have hCoordOne : (monomialBasis d).coord u (1 : Algebra d) = 1 := by
    change (monomialBasis d).coord ∅ (1 : Algebra d) = 1
    rw [← monomialBasis_empty d]
    simp
  have hone (β : Fin 0 → Bool × Bool) (x : (Fin 0 ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_exteriorCoefficientTest u β
        (fun a y => J (referenceUV_positionFieldVector L hL N a.1 a.2 y))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) x = 1 := by
    simp only [referenceUV_exteriorCoefficientTest, Fintype.prod_empty, one_mul,
      ExteriorAlgebra.ιMulti_zero_apply, hCoordOne]
  have htrace : (∫ᵛ x, (1 : ℂ) ∂[B; referenceUV_restoredLabeledSourceTrace (q := 0) L v W]) =
      (r.factorial : ℂ)⁻¹ *
        grassmannScalarPart d (gaussianCovarianceJointCumulant C
          (fun _ : Fin (r+1) => referenceUV_externalSubstitution J V)) := by
    rw [htr]
    dsimp only at hread
    change (∑ β : Fin 0 → Bool × Bool, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β
      (fun a y => J (referenceUV_positionFieldVector L hL N a.1 a.2 y))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) x ∂[B; referenceUV_restoredLabeledSourceTrace (q := 0) L v
        (referenceUV_torusRestoredCoefficient (r := r) L hL v χ β N 0 N j)]) = _ at hread
    simp only [hone] at hread
    rw [Fintype.sum_eq_single α (fun β hβ => (hβ (Subsingleton.elim β α)).elim)] at hread
    exact hread
  have hir : IsFiniteMeasure W.variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ α N 0 N j
  let D := referenceUV_torusScalarDisplacement L
  let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) := v (D x)
  have hF : Measurable F := hv.measurable.comp (referenceUV_torusScalarDisplacement_measurable L)
  have hf (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) : v (referenceUV_sourcePairDisplacement (f := 0) (q := 0) L x) = F x := by
    change v (referenceUV_toSquareTorus L (x (.inr 0) - x (.inr 1))) = _
    have he : referenceUV_toSquareTorus L (x (.inr 0) - x (.inr 1)) = -D x := by
      rw [show x (.inr 0) - x (.inr 1) = -(x (.inr 1)-x (.inr 0)) by abel]
      simp [D, referenceUV_torusScalarDisplacement, referenceUV_toSquareTorus]
    rw [he]
    exact hev (D x)
  have hI : W.Integrable (fun x => (2 : ℂ) * F x) :=
    (Integrable.of_bound hF.aestronglyMeasurable vInf
      (Filter.Eventually.of_forall fun x => hbound (D x))).const_mul 2
  let keep := fun x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ => x ∘ (referenceUV_keepSourcePair (f := 0) (q := 0))
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
  have htest :
      (∫ᵛ x, (1 : ℂ) ∂[B; referenceUV_restoredLabeledSourceTrace (q := 0) L v W]) =
        2 * ∫ᵛ x, F x ∂[B; W] := by
    unfold referenceUV_restoredLabeledSourceTrace
    norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
    simp_rw [hf]
    rw [referenceUV_pair_weightedPushforward W _ hI keep hkeep _ measurable_const 1 (by simp)]
    simp only [one_mul]
    rw [referenceUV_pair_const_mul]
    exact Integrable.of_bound hF.aestronglyMeasurable vInf
      (Filter.Eventually.of_forall fun x => hbound (D x))
  have hmap := referenceUV_torusScalarDisplacement_map_reanchor L j W
  haveI : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  rw [show referenceUV_wrappedCoefficientReanchor L j W =
    (L : ℂ)^2 • referenceUV_torusCoefficient (r := r) L hL v χ α N 0 N j from
      referenceUV_torusRestoredCoefficient_wrapped_eq_pinned L hL v hv χ α N 0 N j j,
    VectorMeasure.map_smul] at hmap
  have hpair : (∫ᵛ x, F x ∂[B; W]) =
      (L : ℂ)^2 * ∫ᵛ x, v x ∂[B; referenceUV_torusScalarDisplacementCoefficient r L hL N 0 N v χ j] := by
    rw [← VectorMeasure.integral_map (referenceUV_torusScalarDisplacement_measurable L)
      hv.measurable.aestronglyMeasurable
      (Integrable.of_bound hF.aestronglyMeasurable vInf
        (Filter.Eventually.of_forall fun x => hbound (D x)))]
    change (∫ᵛ x, v x ∂[B; W.map D]) = _
    rw [← hmap, show (L : ℂ)^2 = ((L^2 : ℝ) : ℂ) by push_cast; rfl,
      referenceUV_pair_real_smul_vectorMeasure]
    rfl
  dsimp only [C] at hp htrace
  simp only [zero_add] at hp htrace
  rw [← hp, ← htrace, htest, hpair]
  ring

/-- The vacuum coefficient of the band `(h, h + n]` on upper carrier `M`, opened
at one vertex. The two source orders and the restored translation give
`2 * L^2`. The same potential determines the interaction and the test. -/
theorem gmt20UVBand_vacuumCoeff_succ_general
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n r : ℕ)
    (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (vInf : ℝ) (hbound : ∀ z, ‖v z‖ ≤ vInf) :
    let χ : Fin 2 → Bool := Fin.addCases (motive := fun _ : Fin (0+2) => Bool)
      (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    (↑(r+1) : ℂ) * grassmannScalarPart _
      (diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL h (h + (n : ℤ)) M]
        (referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)) (r+1)) =
      (2 : ℂ) * (L : ℂ)^2 *
        ∫ᵛ z, v z ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_torusScalarDisplacementCoefficient r L hL M h n v χ (.inr 1)] := by
  classical
  intro χ
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let J : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := LinearMap.id
  let C := -referenceUV_bandCovariance L hL h (h + (n : ℤ)) M
  let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
  let j : Fin 0 ⊕ Fin 2 := .inr 1
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let W := referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hread := scalarTrace_readout r L hL M h n v hv hev J j
  have htr := scalarCouplingCumulant_eq_trace r L hL M h n hM v hv hev J
  have hconn : diracSuccessiveConnectedCoefficient [C] V (r+1) =
      ((r+1).factorial : ℂ)⁻¹ •
        gaussianCovarianceJointCumulant C
          (fun _ : Fin (r+1) => referenceUV_externalSubstitution J V) := by
    rw [← diracConnectedCoefficient_eq_cumulant]
    have hdiag : diracFieldDiagonal d =
        LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace d) +
          (LinearMap.inr ℂ (GeneratorSpace d) (GeneratorSpace d)).comp J := by
      ext x <;> simp [diracFieldDiagonal, J]
    simp only [diracSuccessiveConnectedCoefficient, diracLogMomentCoefficient,
      diracConnectedCoefficient, diracSuccessiveMoment, diracGaussianIntegration,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow,
      referenceUV_externalSubstitution]
    rw [show diracFieldDiagonal (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) = _ from hdiag]
  have hp : (r.factorial : ℂ)⁻¹ *
      grassmannScalarPart d (gaussianCovarianceJointCumulant C
        (fun _ : Fin (r+1) => referenceUV_externalSubstitution J V)) =
      (↑(r+1) : ℂ) * grassmannScalarPart d (diracSuccessiveConnectedCoefficient [C] V (r+1)) := by
    rw [hconn, map_smul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
    have hr : (↑(r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have hf : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    field_simp
  let u : Finset (Fin (2*d)) := ∅
  have hCoordOne : (monomialBasis d).coord u (1 : Algebra d) = 1 := by
    change (monomialBasis d).coord ∅ (1 : Algebra d) = 1
    rw [← monomialBasis_empty d]
    simp
  have hone (β : Fin 0 → Bool × Bool) (x : (Fin 0 ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_exteriorCoefficientTest u β
        (fun a y => J (referenceUV_positionFieldVector L hL M a.1 a.2 y))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) x = 1 := by
    simp only [referenceUV_exteriorCoefficientTest, Fintype.prod_empty, one_mul,
      ExteriorAlgebra.ιMulti_zero_apply, hCoordOne]
  have htrace : (∫ᵛ x, (1 : ℂ) ∂[B; referenceUV_restoredLabeledSourceTrace (q := 0) L v W]) =
      (r.factorial : ℂ)⁻¹ *
        grassmannScalarPart d (gaussianCovarianceJointCumulant C
          (fun _ : Fin (r+1) => referenceUV_externalSubstitution J V)) := by
    rw [htr]
    dsimp only at hread
    change (∑ β : Fin 0 → Bool × Bool, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β
      (fun a y => J (referenceUV_positionFieldVector L hL M a.1 a.2 y))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) x ∂[B; referenceUV_restoredLabeledSourceTrace (q := 0) L v
        (referenceUV_torusRestoredCoefficient (r := r) L hL v χ β M h n j)]) = _ at hread
    simp only [hone] at hread
    rw [Fintype.sum_eq_single α (fun β hβ => (hβ (Subsingleton.elim β α)).elim)] at hread
    exact hread
  have hir : IsFiniteMeasure W.variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ α M h n j
  let D := referenceUV_torusScalarDisplacement L
  let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) := v (D x)
  have hF : Measurable F := hv.measurable.comp (referenceUV_torusScalarDisplacement_measurable L)
  have hf (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) : v (referenceUV_sourcePairDisplacement (f := 0) (q := 0) L x) = F x := by
    change v (referenceUV_toSquareTorus L (x (.inr 0) - x (.inr 1))) = _
    have he : referenceUV_toSquareTorus L (x (.inr 0) - x (.inr 1)) = -D x := by
      rw [show x (.inr 0) - x (.inr 1) = -(x (.inr 1)-x (.inr 0)) by abel]
      simp [D, referenceUV_torusScalarDisplacement, referenceUV_toSquareTorus]
    rw [he]
    exact hev (D x)
  have hI : W.Integrable (fun x => (2 : ℂ) * F x) :=
    (Integrable.of_bound hF.aestronglyMeasurable vInf
      (Filter.Eventually.of_forall fun x => hbound (D x))).const_mul 2
  let keep := fun x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ => x ∘ (referenceUV_keepSourcePair (f := 0) (q := 0))
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
  have htest :
      (∫ᵛ x, (1 : ℂ) ∂[B; referenceUV_restoredLabeledSourceTrace (q := 0) L v W]) =
        2 * ∫ᵛ x, F x ∂[B; W] := by
    unfold referenceUV_restoredLabeledSourceTrace
    norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
    simp_rw [hf]
    rw [referenceUV_pair_weightedPushforward W _ hI keep hkeep _ measurable_const 1 (by simp)]
    simp only [one_mul]
    rw [referenceUV_pair_const_mul]
    exact Integrable.of_bound hF.aestronglyMeasurable vInf
      (Filter.Eventually.of_forall fun x => hbound (D x))
  have hmap := referenceUV_torusScalarDisplacement_map_reanchor L j W
  haveI : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  rw [show referenceUV_wrappedCoefficientReanchor L j W =
    (L : ℂ)^2 • referenceUV_torusCoefficient (r := r) L hL v χ α M h n j from
      referenceUV_torusRestoredCoefficient_wrapped_eq_pinned L hL v hv χ α M h n j j,
    VectorMeasure.map_smul] at hmap
  have hpair : (∫ᵛ x, F x ∂[B; W]) =
      (L : ℂ)^2 * ∫ᵛ x, v x ∂[B; referenceUV_torusScalarDisplacementCoefficient r L hL M h n v χ j] := by
    rw [← VectorMeasure.integral_map (referenceUV_torusScalarDisplacement_measurable L)
      hv.measurable.aestronglyMeasurable
      (Integrable.of_bound hF.aestronglyMeasurable vInf
        (Filter.Eventually.of_forall fun x => hbound (D x)))]
    change (∫ᵛ x, v x ∂[B; W.map D]) = _
    rw [← hmap, show (L : ℂ)^2 = ((L^2 : ℝ) : ℂ) by push_cast; rfl,
      referenceUV_pair_real_smul_vectorMeasure]
    rfl
  dsimp only [C] at hp htrace
  rw [← hp, ← htrace, htest, hpair]
  ring

/-- At a fixed Gaussian width, the vacuum coefficients have a common
coupling radius for the periods covered by the tested scalar estimate. -/
theorem gmt20UVWidthGaussian_vacuumCoeffBound (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ), ∀ (T : ℝ) [Fact (0 < T)] [Fact (0 < w*T)] (hT : 0 < T),
      1 ≤ T → 1 ≤ w*T → ∃ K ≥ (0 : ℝ), ∀ N r : ℕ,
        let L := w*T
        let hL := mul_pos hw hT
        let v := referencePlanar_widthTorusPotential T w hT hw
        ‖grassmannScalarPart _ (diracSuccessiveConnectedCoefficient
          [-referenceUV_bandCovariance L hL 0 N N]
          (referenceDensityTorusInteraction L hL N 1 (referenceUV_potentialFourier L v)) (r+1))‖ *
            R^(r+1) ≤ K := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ, hκ, hUV⟩ := referenceUV_torusQuadraticPairing_coeffBound ε hε hsmall
  obtain ⟨vInf, v₁, v₂, hInf, h₁, h₂, hv⟩ := referencePlanar_widthTorusPotential_bounds w κ hw hκ.le
  obtain ⟨R, hR, H⟩ := hUV vInf v₁ v₂ hInf h₁ h₂
  refine ⟨R, by exact_mod_cast hR, ?_⟩
  intro T _ _ hT hside hL₁
  let L := w*T
  have hL : 0 < L := mul_pos hw hT
  let v := referencePlanar_widthTorusPotential T w hT hw
  have hv := hv T hT hside
  obtain ⟨A₀, hA₀, hess⟩ := referenceUV_torusLift_hessian_bounded L hL v hv.hessian.1
  obtain ⟨A, hA, hAbs⟩ := H L hL hL₁ v hv v hv.continuous hv.hessian.1 A₀ hA₀ hess
  let K := 2 * L^2 * (R : ℝ) * A.toReal
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro N r L' hL' v'
  let χ : Fin 2 → Bool := Fin.addCases (motive := fun _ : Fin (0+2) => Bool)
    (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
  let μ := referenceUV_torusScalarDisplacementCoefficient r L hL N 0 N v χ (.inr 1)
  let z := ∫ᵛ x, v x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  have hz : ‖z‖ₑ ≤ referenceUV_torusScalarTestNorm L v μ := by
    simpa [z, referenceUV_torusScalarTest] using referenceUV_torusScalarTest_pair_le L v μ 0 false
  have hs : referenceUV_torusScalarTestNorm L v μ ≤
      referenceUV_torusTestedScalarOrderMass r L hL N 0 N v v :=
    Finset.single_le_sum (f := fun a : Fin 2 → Bool => referenceUV_torusScalarTestNorm L v
      (referenceUV_torusScalarDisplacementCoefficient r L hL N 0 N v a (.inr 1)))
      (fun _ _ => zero_le) (Finset.mem_univ χ)
  have hbig := ((mul_le_mul' (le_rfl (a := (R : ℝ≥0∞)^r)) (hz.trans hs)).trans
    (ENNReal.le_tsum (f := fun r => (R : ℝ≥0∞)^r *
      referenceUV_torusTestedScalarOrderMass r L hL N 0 N v v) r)).trans (hAbs N)
  have hnorm : (R : ℝ)^r * ‖z‖ ≤ A.toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, toReal_enorm]
      using ENNReal.toReal_mono hA hbig
  have hh := congrArg norm (gmt20UVBand_vacuumCoeff_succ L hL N r v hv.continuous hv.even vInf hv.supNorm)
  simp only [norm_mul, Complex.norm_two, Complex.norm_natCast, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hL.le] at hh
  let c := ‖grassmannScalarPart _ (diracSuccessiveConnectedCoefficient
    [-referenceUV_bandCovariance L hL 0 N N]
    (referenceDensityTorusInteraction L hL N 1 (referenceUV_potentialFourier L v)) (r+1))‖
  change (↑(r+1 : ℕ) : ℝ) * c = 2 * L^2 * ‖z‖ at hh
  have hc : c ≤ 2 * L^2 * ‖z‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast (show 1 ≤ r+1 by omega))).trans_eq hh
  change c * (R : ℝ)^(r+1) ≤ K
  rw [pow_succ]
  calc
    _ ≤ (2 * L^2 * ‖z‖) * ((R : ℝ)^r * R) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (2 * L^2 * R) * ((R : ℝ)^r * ‖z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)

private theorem augmentation_comp_exteriorMap {M M' : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    (e : M →ₗ[ℂ] M') :
    (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℂ M' →ₐ[ℂ] ℂ).comp
        (ExteriorAlgebra.map e) = ExteriorAlgebra.algebraMapInv := by
  apply ExteriorAlgebra.hom_ext
  ext x
  simp [ExteriorAlgebra.algebraMapInv]

private theorem projectedVacuum_nonzero_of_summable {m d : ℕ}
    (e : TwoBlock.Gen m →ₗ[ℂ] TwoBlock.Gen d) (C : Fin m → ℂ) (X : Alg m)
    (hX : scalarPart X = 0)
    (hSum : Summable fun r => ‖scalarPart (ExteriorAlgebra.map e (stepLogCoefficient C X r))‖) :
    scalarPart (ExteriorAlgebra.map e (partialWick C (expTrunc X))) ≠ 0 := by
  have haug (Y : Alg m) : scalarPart (ExteriorAlgebra.map e Y) = scalarPart Y := by
    simp only [scalarPart_apply, ← AlgHom.comp_apply, augmentation_comp_exteriorMap]
  rw [haug]
  apply scalarPart_partialWick_expTrunc_ne_zero_of_summable C hX
  have hlog (r : ℕ) :
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) X) r =
          scalarPart (stepLogCoefficient C X r) := by
    let a : Alg m →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    rw [scalarPart_eq_algebraMapInv]
    change _ = a (stepLogCoefficient C X r)
    rw [stepLogCoefficient, firstSourceOrdinaryLogCoefficient_map_algHom]
    congr 1
    ext n
    rw [PowerSeries.coeff_map]
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    change _ = a (_ • _)
    rw [map_smul]
  simpa only [haug, hlog] using hSum

/-- On the selected fixed-width band, the scalar part of the actual native
weight is nonzero on a disc independent of the period and the UV cutoff.
The period restrictions are those of the available tested scalar bound. -/
theorem gmt20NativeUVWidthGaussian_vacuum_ne_zero
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ), ∀ (T : ℝ) (hT : 0 < T), 1 ≤ T → 1 ≤ w*T →
      ∀ (g : ℂ), ‖g‖ < R → ∀ N : ℕ,
        let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
        scalarPart (gmt20NativeUVWeight P gmt20ProjectNativeUVProfile 2
          (gmt20NativeUVWidthGaussian w hw) g (w*T) N) ≠ 0 := by
  obtain ⟨R, hR, H⟩ := gmt20UVWidthGaussian_vacuumCoeffBound w hw
  let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
  let Δ := P.discriminant
  have hΔ' : 0 < Δ := P.discriminant_pos'
  refine ⟨R * Δ, mul_pos hR hΔ', ?_⟩
  intro T hT hside hL₁ g hg N P'
  let L := w*T
  have hL : 0 < L := mul_pos hw hT
  letI periodT : Fact (0 < T) := ⟨hT⟩
  letI periodL : Fact (0 < L) := ⟨hL⟩
  obtain ⟨K, hK, hV⟩ := H T hT hside hL₁
  let b := gmt20NativeUVRadius N
  let v := gmt20NativeUVWidthGaussian w hw
  let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N
  let X := substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)
  let F := gmt20NativeRestrictModes b 2 L
  have hX : scalarPart X = 0 := by
    have h (p : Bool) (n : ℤ × ℤ) (a : ℤˣ) :
        scalarPart (if gmt20ProjectNativeUVProfile.cutoff P L N n = 0
          then (0 : Alg (irDim (gmt20NativeUVRadius N) L))
          else phiMode (gmt20NativeUVRadius N) L p n a) = 0 := by
      split_ifs <;> simp [scalarPart_phiMode]
    simp only [X, scalarPart_substitute, gmt20NativeUVVertex, map_smul, map_sum,
      scalarPart_mul, h, mul_zero, smul_zero, Finset.sum_const_zero]
  have hSum : Summable fun r => ‖scalarPart (F (stepLogCoefficient C X r))‖ := by
    rw [← summable_nat_add_iff 1]
    let z := g / (Δ : ℂ)
    have hz : ‖z‖ / R < 1 := by
      rw [div_lt_one hR, show ‖z‖ = ‖g‖ / Δ by
        simp [z, Real.norm_of_nonneg hΔ'.le], div_lt_iff₀ hΔ']
      exact hg
    have hz₀ : 0 ≤ ‖z‖ / R := by positivity
    refine (((summable_geometric_of_lt_one hz₀ hz).mul_left K).mul_right (‖z‖ / R))
      |>.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro r
    have hc := gmt20NativeUVStepLog_eq_signedBandConnected α₁ α₂ β₁ β₂ Z hΔ hZ v g L hL N (r+1)
    let V := referenceDensityTorusInteraction L hL N 1
      (referenceUV_potentialFourier L (referencePlanar_widthTorusPotential T w hT hw))
    have htransfer : gmt20NativeUVTransfer v L =
        referenceUV_potentialFourier L (referencePlanar_widthTorusPotential T w hT hw) :=
      funext (gmt20NativeUVWidthGaussian_transfer_eq_torus P w T hw hT)
    have hsmul : referenceDensityTorusInteraction L hL N z
        (gmt20NativeUVTransfer v L) = z • V := by
      rw [htransfer]
      unfold V referenceDensityTorusInteraction
      simp only [Finset.smul_sum, smul_smul, one_mul, mul_assoc]
    simp only at hc
    rw [hsmul, referencePlanar_successiveConnected_smul] at hc
    let E := ExteriorAlgebra.map ((gmt20NativeUVExternalGen (irDim b L)).comp
      (gmt20NativeUVInverseFieldMap P L hL N))
    let Y := diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL 0 N N] V (r+1)
    change F (stepLogCoefficient C X (r+1)) = (F.comp E) (z^(r+1) • Y) at hc
    have hF (A : Alg (irDim b L)) : scalarPart (F A) = scalarPart A := by
      simp only [F, gmt20NativeRestrictModes, scalarPart_apply, ← AlgHom.comp_apply,
        augmentation_comp_exteriorMap]
    have hE (A : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
        scalarPart (E A) = grassmannScalarPart _ A := by
      rw [scalarPart_apply]
      change (ExteriorAlgebra.algebraMapInv.comp E) A = _
      rw [show ExteriorAlgebra.algebraMapInv.comp E = ExteriorAlgebra.algebraMapInv from
        augmentation_comp_exteriorMap _, grassmannScalarPart_eq_augmentation]
      rfl
    change ‖scalarPart (F (stepLogCoefficient C X (r+1)))‖ ≤ _
    rw [hc, AlgHom.comp_apply, hF, hE, map_smul, smul_eq_mul, norm_mul, norm_pow]
    have hb := hV N r
    change ‖grassmannScalarPart _ (diracSuccessiveConnectedCoefficient
      [-referenceUV_bandCovariance L hL 0 N N] V (r+1))‖ * R^(r+1) ≤ K at hb
    have hb' := (le_div_iff₀ (pow_pos hR (r+1))).2 hb
    calc
      _ ≤ ‖z‖^(r+1) * (K / R^(r+1)) := mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = K * (‖z‖ / R)^r * (‖z‖ / R) := by rw [mul_assoc, ← pow_succ, div_pow]; ring
  change scalarPart (F (partialWick C (expTrunc X))) ≠ 0
  exact projectedVacuum_nonzero_of_summable _ C X hX hSum

/-- For each real period in the range of the fixed-width vacuum estimate,
the empty coordinate of the native logarithm tends to zero along the
integer UV cutoff used in its definition. -/
theorem gmt20NativeUVWidthGaussian_tendsto_vacuumCoord_zero
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ), ∀ L : ℝ, max 1 w ≤ L → ∀ g : ℂ, ‖g‖ < R →
      let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
      Filter.Tendsto (fun N : ℤ => scalarPart (logNormalized
        (gmt20NativeUVWeight P gmt20ProjectNativeUVProfile 2
          (gmt20NativeUVWidthGaussian w hw) g L N))) Filter.atTop (nhds 0) := by
  obtain ⟨R, hR, H⟩ := gmt20NativeUVWidthGaussian_vacuum_ne_zero α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  refine ⟨R, hR, ?_⟩
  intro L hL g hg P
  let T := L / w
  have hT : 0 < T := div_pos (lt_of_lt_of_le zero_lt_one ((le_max_left 1 w).trans hL)) hw
  have hT₁ : 1 ≤ T := (one_le_div hw).2 ((le_max_right 1 w).trans hL)
  have hside : w*T = L := mul_div_cancel₀ _ hw.ne'
  have hside₁ : 1 ≤ w*T := hside.symm ▸ (le_max_left 1 w).trans hL
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℤ)] with N hN
  let Q (side : ℝ) (cutoff : ℤ) : Prop :=
    scalarPart (gmt20NativeUVWeight P gmt20ProjectNativeUVProfile 2
      (gmt20NativeUVWidthGaussian w hw) g side cutoff) ≠ 0
  have h : Q (w*T) (N.toNat : ℤ) := H T hT hT₁ hside₁ g hg N.toNat
  have hn : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN
  have hne : Q L N := (congrArg₂ Q hside hn).mp h
  exact (scalarPart_logNormalized hne).symm

end TiltedIsing.Impl.Reference

