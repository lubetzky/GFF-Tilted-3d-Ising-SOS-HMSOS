-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationNorm
public import TiltedIsing.Impl.RG.TorusFirstStepActualFastLog
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalInputSign
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import Mathlib.Tactic

/-! # The spatial kernel of the first-integrated witness insertion

`prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]) bounds `Q_{x,s}` in the torus norm `eq:single-insertion-norm`, "with the first-step kernel convention, summed field flavors and the
reserve for two spatial moments of `lem:source-endpoints-localization`" (§5.6 [`sec:interacting-witnesses`]). This file constructs that kernel exactly, by
the generic steps of the first-step fast logarithm
(`torusFirstStep_actualNormalizedFastLog_of_absoluteTaylor`: site-to-spatial substitution, external form
of the Gaussian convolution, spatial-to-mode naturality), applied to the integrand `B_{x,s} e^{U₀}`:

* `witnessSpatialInteraction`: the zero-source spatial interaction `Z = ∑_p X_p` of the first
  step (free-source set `F = ∅`, source `0`, generator weights `(r_B, r_W) = (c d^{-1/2}, c d^{1/2})`);
* `witnessLabelledCoefficient`, `witnessSpatialInsertion`: the spatial witness insertion
  `X_B = ∑_P X_P(b_{x,s}(P) ∏_{e ∈ P} K_e)`, with the patch sign of the convention;
* `witnessSpatialKernel`: `K_c = E_C(e^Z)^{-1} E_C(X_B e^Z)`, the normalized Gaussian expectation of the
  witness insertion under the fast covariance `C` (the "connected expectation with one marked insertion");
* `witnessUnitSpatialKernel`: the same kernel with the generator weight `c` removed,
  `K₁ = diag(c^{-1}) K_c`, i.e. in the representative convention of `singleInsertionNorm`.

Proved here (no premise beyond the cutoff separation `hsep`, `c ≠ 0`, and invertibility of `E_C(e^Z)`):

* `overlappingWitnessInsertionPolynomialEnv_eq_patternSum`: `B_{x,s}` is a sum over torus patterns;
* `witnessSpatialInsertion_map`: `J X_B = H B_{x,s}` (spatial and site insertions agree after the
  fast/slow substitution);
* `witnessFirstIntegratedInsertion_eq_map`, `witnessZeroSourceOutput_eq_map`:
  `G(Y_B) = S(E_C(X_B e^Z))`, `G(Y₀) = S(E_C(e^Z))`;
* `witnessFirstIntegrationQ_eq_map_spatialKernel`: `Q_{x,s} = S_c K_c` exactly;
* `torusFirstStepSpatialOutputToRetained_eq_comp_scale`: `S_c = S_1 ∘ diag(c^{-1})`, hence
  `witnessFirstIntegrationQ_eq_unitSpatialOutput`: `Q_{x,s} = S_1 K₁`;
* `witnessSpatialPartition_isUnit_of_finiteConclusion`: `E_C(e^Z)` is a unit whenever the finite
  first step holds (there `E_C(e^Z) = e^{C₀ + V}`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators FirstSourceGaussianBanach

noncomputable section

/-- The zero-source spatial interaction `Z = ∑_p X_p` of the first step, with free-source set
`F = ∅`, zero source, and generator weights `(c d^{-1/2}, c d^{1/2})`. -/
def witnessSpatialInteraction {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d :=
  ∑ p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)),
    torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out (torusFirstTreesInputPattern p)
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p *
        torusFirstTreesInputSourceFactor (fun _ => 0) p)

/-- The labelled witness coefficient `b_{x,s}(P) ∏_{e ∈ P} K_e` of a torus pattern. -/
def witnessLabelledCoefficient {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : RGTorusPattern T) : ℂ :=
  ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs P.1
      (isConnectedRGPartialMatching_of_pattern P) : ℝ) : ℂ) *
    ∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e

/-- The spatial witness insertion `X_B = ∑_P X_P(b_{x,s}(P) ∏_{e∈P} K_e)` (patch-sign convention). -/
def witnessSpatialInsertion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d :=
  ∑ P : RGTorusPattern T,
    torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out P
      (torusFirstTreesPatchInputSign P *
        witnessLabelledCoefficient D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y P)

set_option backward.isDefEq.respectTransparency false in
/-- The spatial kernel `K_c = E_C(e^Z)^{-1} E_C(X_B e^Z)` of the first-integrated witness insertion. -/
def witnessSpatialKernel {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) : Algebra d :=
  let C := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y
  let Z := witnessSpatialInteraction D β ξ hT cut y c out
  Ring.inverse (externalCovarianceFunctional C (NormedSpace.exp Z)) *
    externalCovarianceFunctional C
      (witnessSpatialInsertion D marked β hβ ξ hξ T hT x s hs cut y c out * NormedSpace.exp Z)

/-- The spatial kernel with the generator weight removed, `K₁ = diag(c^{-1}) K_c`. -/
def witnessUnitSpatialKernel {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) : Algebra d :=
  ExteriorAlgebra.map (gaussianDiagonalScale fun _ : Fin (2 * d) => (c : ℂ)⁻¹)
    (witnessSpatialKernel D marked β hβ ξ hξ T hT x s hs cut y c out)

/-- `B_{x,s}` is a sum over torus patterns: a connected partial matching with a nonzero coefficient
contains a (nonempty) marked pattern, and the empty set carries the coefficient `0`. -/
theorem overlappingWitnessInsertionPolynomialEnv_eq_patternSum {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs w y =
      ∑ P : RGTorusPattern T,
        ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs P.1
            (isConnectedRGPartialMatching_of_pattern P) : ℝ) : ℂ) •
          (P.1.toList.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod := by
  unfold overlappingWitnessInsertionPolynomialEnv
  let p : Finset (RGTorusEdgeOrbit T) → Prop := fun U => U.Nonempty ∧ IsRGTorusEdgeMatching U ∧
    ((quotientHoneycomb (rgPeriodLattice T.basis)).induce
      (rgTorusEdgeFamilySupport U : Set (QuotientHexVertex (rgPeriodLattice T.basis)))).Connected
  let g : Finset (RGTorusEdgeOrbit T) →
      Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) := fun U =>
    if hU : IsConnectedRGPartialMatching U then
      ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) •
        (U.toList.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod
    else 0
  have hzero : ∀ U, ¬ p U → g U = 0 := by
    intro U hU
    dsimp only [g]
    split_ifs with hc
    · have hempty : U = ∅ := by
        by_contra hne
        exact hU ⟨Finset.nonempty_iff_ne_empty.mpr hne, hc.1, hc.2⟩
      subst hempty
      have hb : markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs ∅ hc = 0 := by
        unfold markedUnionCoefficientEnv
        apply Finset.sum_eq_zero
        intro W hW
        exfalso
        have hsub := (Finset.mem_filter.mp hW).2.2.2
        exact (Finset.not_nonempty_empty (Finset.subset_empty.mp hsub ▸ W.2.1))
      rw [hb]
      simp
    · rfl
  change ∑ U, g U = _
  rw [← Finset.sum_filter_of_ne (p := p) (fun U _ hne => by
    by_contra hp
    exact hne (hzero U hp))]
  rw [Finset.sum_subtype (Finset.univ.filter p) (p := p) (fun U => by simp)]
  apply Finset.sum_congr rfl
  intro P _
  dsimp only [g]
  split_ifs with h
  · rfl
  · exact absurd (isConnectedRGPartialMatching_of_pattern P) h

/-- The site-to-spatial generator identities of the first step (`hb`, `hw` in the proof of
`torusFirstStep_spatialInsertion_eq`), for one site and its colour label. -/
theorem witnessSpatial_siteVector_map {T : RGTorusShape} {d : ℕ} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) (hrB : rB ≠ 0) (hrW : rW ≠ 0)
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    torusFirstStepSpatialFastSlowMap cut y rB rW out
        (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 0)) =
      -torusFirstStepSiteFastSlowMap T cut.cutoff y (blackVector i) ∧
    torusFirstStepSpatialFastSlowMap cut y rB rW out
        (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 1)) =
      torusFirstStepSiteFastSlowMap T cut.cutoff y (whiteVector i) := by
  constructor
  · apply Prod.ext
    · simp [torusFirstStepSpatialFastSlowMap, torusFirstStepSiteFastSlowMap,
        torusFirstTreesPhysicalSiteVector]
    · change torusFirstStepSpatialOutputToRetained cut y rB rW out
        (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 0)).2 = _
      rw [torusFirstStep_spatialSiteVector_toRetained cut y rB rW hrB hrW out hsep (i, 0)]
      simp [torusFirstStepSiteFastSlowMap, torusFirstTreesPhysicalSiteVector]
  · apply Prod.ext
    · simp [torusFirstStepSpatialFastSlowMap, torusFirstStepSiteFastSlowMap,
        torusFirstTreesPhysicalSiteVector, show (1 : Fin 2) ≠ 0 by decide]
    · change torusFirstStepSpatialOutputToRetained cut y rB rW out
        (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 1)).2 = _
      rw [torusFirstStep_spatialSiteVector_toRetained cut y rB rW hrB hrW out hsep (i, 1)]
      simp [torusFirstStepSiteFastSlowMap, torusFirstTreesPhysicalSiteVector,
        show (1 : Fin 2) ≠ 0 by decide]

/-- One signed pattern input agrees with its labelled edge product after the fast/slow substitution. -/
theorem witnessSpatial_patternInput_map {T : RGTorusShape} {d : ℕ} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) (hrB : rB ≠ 0) (hrW : rW ≠ 0)
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (P : RGTorusPattern T) (b : ℂ) :
    ExteriorAlgebra.map (torusFirstStepSpatialFastSlowMap cut y rB rW out)
        (torusFirstTreesPhysicalSiteInput cut y rB rW out P
          (torusFirstTreesPatchInputSign P * (b * ∏ e ∈ P.1,
            rgBerezinEdgeCoefficient T cut.cutoff.weights y e))) =
      ExteriorAlgebra.map (torusFirstStepSiteFastSlowMap T cut.cutoff y)
        (b • (P.1.toList.map (rgBerezinEdgeTerm T cut.cutoff.weights y (fun _ => 0))).prod) := by
  let H := torusFirstStepSiteFastSlowMap T cut.cutoff y
  let J := torusFirstStepSpatialFastSlowMap cut y rB rW out
  have hb i := (witnessSpatial_siteVector_map cut y rB rW hrB hrW out hsep i).1
  have hw i := (witnessSpatial_siteVector_map cut y rB rW hrB hrW out hsep i).2
  have e := torusFirstTrees_signedSiteInput_map cut y rB rW out P
    (b * ∏ e ∈ P.1, rgBerezinEdgeCoefficient T cut.cutoff.weights y e) J
    (H ∘ blackVector) (H ∘ whiteVector) hb hw
  dsimp only at e
  rw [e, rgBerezinEdgeTermList_factor, smul_smul, map_smul, map_list_prod, List.map_map]
  simp only [Complex.exp_zero, mul_one, Finset.prod_map_toList]
  congr 1
  simp only [Function.comp_def, map_mul, pair, psiB, psiW, ExteriorAlgebra.map_apply_ι]
  rfl

/-- The spatial witness insertion agrees with `B_{x,s}` after the fast/slow substitution. -/
theorem witnessSpatialInsertion_map {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) (hc : c ≠ 0) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖) :
    ExteriorAlgebra.map (torusFirstStepSpatialFastSlowMap cut y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out)
        (witnessSpatialInsertion D marked β hβ ξ hξ T hT x s hs cut y c out) =
      ExteriorAlgebra.map (torusFirstStepSiteFastSlowMap T cut.cutoff y)
        (overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs
          cut.cutoff.weights y) := by
  have hd := (Real.sqrt_pos.mpr cut.cutoff.d.property).ne'
  rw [overlappingWitnessInsertionPolynomialEnv_eq_patternSum, map_sum]
  unfold witnessSpatialInsertion
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro P _
  unfold witnessLabelledCoefficient
  exact witnessSpatial_patternInput_map cut y _ _ (div_ne_zero hc hd) (mul_ne_zero hc hd) out hsep P _

/-- The spatial zero-source interaction agrees with `U₀` after the fast/slow substitution (the `torusFirstStep_spatialInsertion_eq` at `F = ∅` and zero source). -/
theorem witnessSpatialInteraction_map {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) (hc : c ≠ 0) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖) :
    ExteriorAlgebra.map (torusFirstStepSpatialFastSlowMap cut y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out) (witnessSpatialInteraction D β ξ hT cut y c out) =
      ExteriorAlgebra.map (torusFirstStepSiteFastSlowMap T cut.cutoff y)
        (torusFirstStepRGInsertion D β ξ T hT cut.cutoff.weights y (fun _ => 0)) := by
  have hd := (Real.sqrt_pos.mpr cut.cutoff.d.property).ne'
  have h := torusFirstStep_spatialInsertion_eq D β ξ hT cut y _ _ (div_ne_zero hc hd)
    (mul_ne_zero hc hd) out hsep (∅ : Finset (RGTorusEdgeOrbit T)) (fun _ => 0) (fun _ _ => rfl)
  dsimp only at h
  rw [← h]
  unfold witnessSpatialInteraction
  simp only [mul_assoc]

private theorem witness_exp_eq_nilpotent {B : Type*} [NormedRing B] [Algebra ℚ B]
    (z : B) (h : IsNilpotent z) : NormedSpace.exp z = IsNilpotent.exp z := by
  obtain ⟨k, hk⟩ := h
  rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum hk]
  refine tsum_eq_sum (s := Finset.range k) (fun i hi => ?_)
  have hki : k ≤ i := by simpa using hi
  simp [pow_eq_zero_of_le hki hk]

/-- A ring homomorphism maps the inverse of a unit to the inverse of its image. -/
theorem witness_map_ringInverse {A B F : Type*} [Ring A] [Ring B] [FunLike F A B]
    [RingHomClass F A B] (f : F) {a : A} (ha : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  have hb : IsUnit (f a) := ha.map f
  have h1 : f (Ring.inverse a) * f a = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel a ha, map_one]
  calc f (Ring.inverse a) = f (Ring.inverse a) * (f a * Ring.inverse (f a)) := by
        rw [Ring.mul_inverse_cancel _ hb, mul_one]
    _ = Ring.inverse (f a) := by rw [← mul_assoc, h1, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The first integration of a site integrand `X` is the spatial-output image of the Gaussian
expectation of any spatial integrand `X'` that agrees with `X` after the fast/slow substitution (the
generic steps of `torusFirstStep_actualNormalizedFastLog_of_absoluteTaylor`). -/
theorem witnessFirstStepIntegration_eq_map_of_spatial {T : RGTorusShape} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (X : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (X' : GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d)
    (h : ExteriorAlgebra.map (torusFirstStepSpatialFastSlowMap cut y rB rW out) X' =
      ExteriorAlgebra.map (torusFirstStepSiteFastSlowMap T cut.cutoff y) X) :
    witnessFirstStepIntegration T cut.cutoff y X =
      ExteriorAlgebra.map (torusFirstStepSpatialOutputToRetained cut y rB rW out)
        (externalCovarianceFunctional (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y) X') := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let k := Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)
  let G := torusFirstTreesActualFastModeCovariance (T := T) cut.cutoff y
  have hG : G.transpose = G := by
    unfold G torusFirstTreesActualFastModeCovariance
    exact Matrix.diagonal_transpose _
  have hsplit : (firstStepJointGeneratorSplit n k).comp
      ((torusFirstTreesActualConvolutionFieldLift cut.cutoff y).comp
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap) =
      torusFirstStepSiteFastSlowMap T cut.cutoff y := by
    apply LinearMap.ext
    intro v
    exact firstStepJointGeneratorSplit_colourLift
      (torusFirstStepRetainedModeEmbedding T cut.cutoff y)
      (torusFirstStepActualGrassmannFourierEquiv T y v)
  unfold witnessFirstStepIntegration witnessFirstStepLift
  change firstStepGaussianConvolutionPartial n k G _ = _
  rw [firstStepGaussianConvolutionPartial_eq_external G hG]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc, hsplit, ← h]
  exact torusFirstStep_spatialFastFunctional_eq cut.cutoff y _ X'

set_option backward.isDefEq.respectTransparency false in
/-- `G(Y₀) = S_c(E_C(e^Z))`: the zero-source output is the image of the spatial partition function. -/
theorem witnessZeroSourceOutput_eq_map {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) (hc : c ≠ 0) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖) :
    witnessZeroSourceOutput D β ξ T hT cut.cutoff y =
      ExteriorAlgebra.map (torusFirstStepSpatialOutputToRetained cut y
          (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out)
        (externalCovarianceFunctional (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
          (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) := by
  apply witnessFirstStepIntegration_eq_map_of_spatial
  let J := torusFirstStepSpatialFastSlowMap cut y (c / Real.sqrt cut.cutoff.d.1)
    (c * Real.sqrt cut.cutoff.d.1) out
  let H := torusFirstStepSiteFastSlowMap T cut.cutoff y
  let Z := witnessSpatialInteraction D β ξ hT cut y c out
  let U := torusFirstStepRGInsertion D β ξ T hT cut.cutoff.weights y (fun _ => 0)
  have hJ := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (ExteriorAlgebra.map J)
    (ExteriorAlgebra.map J).toLinearMap.continuous_of_finiteDimensional Z (by
      simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using
        (edist_lt_top Z 0))
  have hH := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (ExteriorAlgebra.map H)
    (ExteriorAlgebra.map H).toLinearMap.continuous_of_finiteDimensional U (by
      simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using
        (edist_lt_top U 0))
  change ExteriorAlgebra.map J (NormedSpace.exp Z) = ExteriorAlgebra.map H (IsNilpotent.exp U)
  rw [hJ, witnessSpatialInteraction_map D β ξ hT cut y c hc out hsep, ← hH,
    witness_exp_eq_nilpotent U (torusFirstStep_rgInsertion_isNilpotent D β ξ hT _ y _)]

set_option backward.isDefEq.respectTransparency false in
/-- `G(Y_B) = S_c(E_C(X_B e^Z))`: the first-integrated witness insertion is the image of the spatial
Gaussian expectation of the witness insertion. -/
theorem witnessFirstIntegratedInsertion_eq_map {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) (hc : c ≠ 0) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖) :
    witnessFirstIntegratedInsertion D marked β hβ ξ hξ T hT x s hs cut.cutoff y =
      ExteriorAlgebra.map (torusFirstStepSpatialOutputToRetained cut y
          (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out)
        (externalCovarianceFunctional (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
          (witnessSpatialInsertion D marked β hβ ξ hξ T hT x s hs cut y c out *
            NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) := by
  apply witnessFirstStepIntegration_eq_map_of_spatial
  let J := torusFirstStepSpatialFastSlowMap cut y (c / Real.sqrt cut.cutoff.d.1)
    (c * Real.sqrt cut.cutoff.d.1) out
  let H := torusFirstStepSiteFastSlowMap T cut.cutoff y
  let Z := witnessSpatialInteraction D β ξ hT cut y c out
  let U := torusFirstStepRGInsertion D β ξ T hT cut.cutoff.weights y (fun _ => 0)
  have hJ := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (ExteriorAlgebra.map J)
    (ExteriorAlgebra.map J).toLinearMap.continuous_of_finiteDimensional Z (by
      simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using
        (edist_lt_top Z 0))
  have hH := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (ExteriorAlgebra.map H)
    (ExteriorAlgebra.map H).toLinearMap.continuous_of_finiteDimensional U (by
      simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using
        (edist_lt_top U 0))
  change ExteriorAlgebra.map J (witnessSpatialInsertion D marked β hβ ξ hξ T hT x s hs cut y c out *
      NormedSpace.exp Z) = ExteriorAlgebra.map H
    (overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y *
      IsNilpotent.exp U)
  rw [map_mul, map_mul, hJ, witnessSpatialInteraction_map D β ξ hT cut y c hc out hsep, ← hH,
    witness_exp_eq_nilpotent U (torusFirstStep_rgInsertion_isNilpotent D β ξ hT _ y _),
    witnessSpatialInsertion_map D marked β hβ ξ hξ T hT x s hs cut y c hc out hsep]

set_option backward.isDefEq.respectTransparency false in
/-- The exact spatial kernel of `Q_{x,s}` (Proposition 5.46 [`prop:witness-first-integration`] in the first-step kernel convention,
§5.6 [`sec:interacting-witnesses`]): if `E_C(e^Z)` is a unit, `Q_{x,s} = S_c K_c` with
`K_c = E_C(e^Z)^{-1} E_C(X_B e^Z)`. -/
theorem witnessFirstIntegrationQ_eq_map_spatialKernel {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) (hc : c ≠ 0) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hunit : IsUnit (externalCovarianceFunctional (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out)))) :
    witnessFirstIntegrationQ D marked β hβ ξ hξ T hT x s hs cut.cutoff y =
      ExteriorAlgebra.map (torusFirstStepSpatialOutputToRetained cut y
          (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out)
        (witnessSpatialKernel D marked β hβ ξ hξ T hT x s hs cut y c out) := by
  unfold witnessFirstIntegrationQ witnessSpatialKernel
  rw [witnessZeroSourceOutput_eq_map D β ξ hT cut y c hc out hsep,
    witnessFirstIntegratedInsertion_eq_map D marked β hβ ξ hξ T hT x s hs cut y c hc out hsep,
    map_mul (ExteriorAlgebra.map (torusFirstStepSpatialOutputToRetained cut y
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out)) (Ring.inverse _),
    witness_map_ringInverse _ hunit]

/-- The generator weights factor through the unit weights: `S_c = S_1 ∘ diag(c^{-1})`. -/
theorem torusFirstStepSpatialOutputToRetained_eq_comp_scale {T : RGTorusShape} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    torusFirstStepSpatialOutputToRetained cut y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out =
      (unitSpatialOutput cut y out).comp (gaussianDiagonalScale fun _ => (c : ℂ)⁻¹) := by
  apply LinearMap.ext
  intro v
  simp only [unitSpatialOutput, torusFirstStepSpatialOutputToRetained, LinearMap.comp_apply]
  congr 1
  apply Prod.ext <;> funext i <;>
    simp only [LinearMap.coe_mk, AddHom.coe_mk, gaussianDiagonalScale, Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> split_ifs <;> push_cast <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- The unit-weight form: `Q_{x,s} = S_1 K₁` with `K₁ = diag(c^{-1}) K_c`, the representative convention
of `singleInsertionNorm` (the node bound `torusFirstStep_actualKernelBound_of_finiteConclusion`
uses the same `diag(c^{-1})` and the explicit degree weight `c^{|U|}`). -/
theorem witnessFirstIntegrationQ_eq_unitSpatialOutput {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) (hc : c ≠ 0) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hunit : IsUnit (externalCovarianceFunctional (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out)))) :
    witnessFirstIntegrationQ D marked β hβ ξ hξ T hT x s hs cut.cutoff y =
      ExteriorAlgebra.map (unitSpatialOutput cut y out)
        (witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs cut y c out) := by
  rw [witnessFirstIntegrationQ_eq_map_spatialKernel D marked β hβ ξ hξ T hT x s hs cut y c hc out
    hsep hunit, torusFirstStepSpatialOutputToRetained_eq_comp_scale, ← ExteriorAlgebra.map_comp_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The spatial partition function `E_C(e^Z)` is a unit whenever the finite first step holds at
`F = ∅`: its absolute Taylor clause gives `E_C(e^Z) = e^{C₀ + V}` (`torusFirstStep_spatialExpLog_of_absoluteTaylor`). -/
theorem witnessSpatialPartition_isUnit_of_finiteConclusion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1) (c a ρ : ℝ) (hρ : 0 ≤ ρ) (M δ : ENNReal) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hfin : TorusFirstStepFiniteConclusion D β hβ ξ hξ hT cut y hy c a ρ M δ
      (F := (∅ : Finset (RGTorusEdgeOrbit T))) out) :
    IsUnit (externalCovarianceFunctional (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) := by
  obtain ⟨-, -, hfinite, -, -⟩ := hfin
  have hlog := torusFirstStep_spatialExpLog_of_absoluteTaylor cut y c ρ hρ out
    (fun p => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      torusFirstTreesInputBaseScalar (F := (∅ : Finset (RGTorusEdgeOrbit T))) D β ξ hT
        cut.cutoff.weights y p) (fun _ => 0) (fun _ => by simpa using hρ) hfinite
  dsimp only at hlog
  unfold witnessSpatialInteraction
  rw [hlog.1]
  exact isUnit_normedSpaceExp_algebra _

end

end TiltedIsing.Impl.Transfer
