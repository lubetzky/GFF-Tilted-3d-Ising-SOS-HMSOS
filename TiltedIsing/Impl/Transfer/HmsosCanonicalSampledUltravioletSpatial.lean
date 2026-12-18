-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourcePrefix
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import Mathlib.Tactic

/-! # Spatial readout of the compensated sampled ultraviolet seed -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

/-- The spatial fast covariance of the moving ultraviolet integration.
Its two Fourier factors act on the respective colours of the original
Berezin site generators (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledUVSiteCovariance
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup) :
    Matrix (Fin (torusFirstStepSiteCount T)) (Fin (torusFirstStepSiteCount T)) ℂ :=
  let n := torusFirstStepSiteCount T
  let f := torusFirstStepActualGrassmannFourierEquiv T y
  let B (i : Fin n) := (torusFirstStepGeneratorColorEquiv n (f (blackVector i))).1
  let W (i : Fin n) := (torusFirstStepGeneratorColorEquiv n (f (whiteVector i))).2
  let q := hmsosStoppedMomentum T y
  let g (i : Fin n) := ((1 - physicalDispersionCutoff P (q i) : ℝ) : ℂ) / P.mu (q i)
  Matrix.of fun i j => ∑ a, ∑ b, B i a * (Matrix.diagonal g) a b * W j b

/-- Fourier readout of both colours on the moving positive-cutoff carrier.
This map is shared by the source and zero-source insertions. -/
@[expose] noncomputable def hmsosSampledUVSiteReadout
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup) :
    GeneratorSpace (torusFirstStepSiteCount T) →ₗ[ℂ]
      GeneratorSpace (Fintype.card (hmsosStoppedSlow T y P)) :=
  let s := (Fintype.equivFin (hmsosStoppedSlow T y P)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)
  (firstStepRetainedGeneratorProjection s).comp
    (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap

/-- Connected coefficient at activity order `r`, with the original site
generators retained as the external fields. The insertion contains the
physical pattern terms and free source, with their Berezin signs
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
@[expose] noncomputable def hmsosSampledUVSiteOrder
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (A : RGTorusEdgeOrbit T → ℂ) (r : ℕ) : Algebra (torusFirstStepSiteCount T) :=
  let n := torusFirstStepSiteCount T
  let idₙ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
  let X := ExteriorAlgebra.map (idₙ.prod idₙ) (torusFirstStepRGInsertion F β ξ T hT w y A)
  firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    (externalCovarianceFunctional (hmsosSampledUVSiteCovariance T y P)) X) r

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUV_moment_eq_siteReadout
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (hχ : ∀ i, physicalDispersionCutoff P (hmsosStoppedMomentum T y i) ≤ 1)
    (U : Algebra (torusFirstStepSiteCount T)) :
    let n := torusFirstStepSiteCount T
    let idₙ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
    let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
    let S := hmsosSampledUVSiteReadout T y P
    hmsosSampledSourceFastExpectation T y P (ExteriorAlgebra.map f U) =
      ExteriorAlgebra.map S (externalCovarianceFunctional (hmsosSampledUVSiteCovariance T y P)
        (ExteriorAlgebra.map (idₙ.prod idₙ) U)) := by
  intro n idₙ f S
  let χ := physicalDispersionCutoff P ∘ hmsosStoppedMomentum T y
  let μ := P.mu ∘ hmsosStoppedMomentum T y
  let g (i : Fin n) := ((1 - χ i : ℝ) : ℂ) / μ i
  let k := Fintype.card (hmsosStoppedSlow T y P)
  let s : Fin k ↪ Fin n := (Fintype.equivFin (hmsosStoppedSlow T y P)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)
  let E := torusFirstStepGeneratorColorEquiv
  let L := torusFirstTreesColorConvolutionLift s
  let u := (E (n+k)).symm.toLinearMap.comp ((L.prodMap L).comp (E n).toLinearMap)
  have hg (i : Fin n) (hi : 1 ≤ χ i) : g i = 0 := by
    have hi' : χ i = 1 := le_antisymm (hχ i) hi
    dsimp only [g]
    rw [hi', sub_self, Complex.ofReal_zero, zero_div]
  have hsplit : (firstStepJointGeneratorSplit n k).comp u =
      idₙ.prod (firstStepRetainedGeneratorProjection s) := by
    apply LinearMap.ext
    intro v
    exact firstStepJointGeneratorSplit_colourLift s v
  have hcov : firstStepConvolutionFastCovariance μ χ =
      Matrix.diagonal (g ∘ firstStepFastModeEmbedding χ) := rfl
  have hfull := firstStep_fastConvolution_restrict χ g hg (ExteriorAlgebra.map f U)
  change firstStepGaussianConvolutionPartial _ k (firstStepConvolutionFastCovariance μ χ)
      (firstStepConvolutionSubstitution χ (ExteriorAlgebra.map f U)) = _
  rw [hcov, hfull, firstStepGaussianConvolutionPartial_eq_external _ (Matrix.diagonal_transpose _),
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hsplit]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    show (idₙ.prod (firstStepRetainedGeneratorProjection s)).comp f =
      (f.prodMap S).comp (idₙ.prod idₙ) from rfl,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  have hf := torusFirstStep_actualFourier_eq_linearGeneratorMap (T := T) y
  dsimp only at hf
  change f = _ at hf
  rw [hf, externalCovarianceFunctional_colourLinear_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Order-by-order equality between the original spatial source rows and
the connected ultraviolet seed used by the sampled prefix. This is a
finite Gaussian identity at each twist, even when a retained eigenvalue
vanishes (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledSourceUVOrder_eq_siteReadout
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (hχ : ∀ i, physicalDispersionCutoff P (hmsosStoppedMomentum T y i) ≤ 1)
    (A : RGTorusEdgeOrbit T → ℂ) (r : ℕ) :
    hmsosSampledSourceUVOrder F β ξ T hT w y P A r =
      ExteriorAlgebra.map (hmsosSampledUVSiteReadout T y P)
        (hmsosSampledUVSiteOrder F β ξ T hT w y P A r) := by
  unfold hmsosSampledSourceUVOrder hmsosSampledUVSiteOrder
  dsimp only
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  congr 1
  ext j
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ← map_pow]
  exact congrArg ((((j.factorial : ℂ)⁻¹) • ·))
    (sampledUV_moment_eq_siteReadout T y P hχ
      (torusFirstStepRGInsertion F β ξ T hT w y A ^ j))

set_option backward.isDefEq.respectTransparency false in
/-- Supply the sampled prefix's ultraviolet summability from absolute
convergence of each coefficient of the signed spatial series. The
coefficient estimates concern the projected physical source on the
same moving covariance and are guarded by both canonical cutoffs
(eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledUVSummable_of_spatialCoefficients
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (hχ : ∀ i, physicalDispersionCutoff P (hmsosStoppedMomentum T y i) ≤ 1)
    (Ncan : Finset CoefficientRgEdge → ℕ) (radius : Finset CoefficientRgEdge → ℝ)
    (spatial : ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ radius E →
      ∀ U : Finset (Fin (2 * torusFirstStepSiteCount T)),
        Summable (fun r => ‖(monomialBasis _).coord U
          (hmsosSampledUVSiteOrder F β ξ T hT w y P (torusFirstStepProjectSources T E A) r)‖)) :
    ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ radius E →
        Summable (fun r => ‖hmsosSampledSourceUVOrder F β ξ T hT w y P
          (torusFirstStepProjectSources T E A) r‖) := by
  intro E hN A hA
  let s := (ExteriorAlgebra.map (hmsosSampledUVSiteReadout T y P)).toLinearMap.toContinuousLinearMap
  let f := hmsosSampledUVSiteOrder F β ξ T hT w y P (torusFirstStepProjectSources T E A)
  have hf : Summable (fun r => ‖f r‖) :=
    firstSourceExternal_norm_summable_of_coordinates f (spatial E hN A hA)
  refine (hf.mul_left ‖s‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
  rw [hmsosSampledSourceUVOrder_eq_siteReadout F β ξ T hT w y P hχ]
  exact s.le_opNorm (f r)

set_option backward.isDefEq.respectTransparency false in
/-- Read both centered ultraviolet terms from one difference of signed
spatial series. The source-independent slow quadratic compensation
cancels exactly in the positive-degree difference. The identical moving
cutoff and twist are used at both amplitudes (the proof of Lemma 5.27 [`lem:moving-first-integration`]; eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledUVIncrement_of_spatialCoefficients
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (hχ : ∀ i, physicalDispersionCutoff P (hmsosStoppedMomentum T y i) ≤ 1)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (spatial : ∀ a ∈ ({0, torusFirstStepProjectSources T E A} : Set (RGTorusEdgeOrbit T → ℂ)),
      ∀ U : Finset (Fin (2 * torusFirstStepSiteCount T)),
        Summable (fun r => ‖(monomialBasis _).coord U
          (hmsosSampledUVSiteOrder F β ξ T hT w y P a r)‖)) :
    let Aₜ := torusFirstStepProjectSources T E A
    let L a := ∑' r, hmsosSampledSourceUVOrder F β ξ T hT w y P a r
    let v a := grassmannScalarPart _ (L a)
    let V a := L a - v a • 1 + bilinearForm _ (hmsosSampledSourceCompensation T y P)
    let W a := ∑' r, hmsosSampledUVSiteOrder F β ξ T hT w y P a r
    let U := W Aₜ - W 0
    let d := grassmannScalarPart _ U
    v Aₜ - v 0 = d ∧
      V Aₜ - V 0 = ExteriorAlgebra.map (hmsosSampledUVSiteReadout T y P) (U - d • 1) := by
  intro Aₜ L v V W U d
  let f := hmsosSampledUVSiteReadout T y P
  let s := (ExteriorAlgebra.map f).toLinearMap.toContinuousLinearMap
  have hL a (ha : a ∈ ({0, Aₜ} : Set (RGTorusEdgeOrbit T → ℂ))) : L a = s (W a) := by
    have hsum := (firstSourceExternal_norm_summable_of_coordinates _
      (spatial a ha)).of_norm
    change (∑' r, hmsosSampledSourceUVOrder F β ξ T hT w y P a r) = s (W a)
    rw [show s (W a) = ∑' r, s (hmsosSampledUVSiteOrder F β ξ T hT w y P a r) from
      s.map_tsum hsum]
    exact tsum_congr (hmsosSampledSourceUVOrder_eq_siteReadout F β ξ T hT w y P hχ a)
  have hA := hL Aₜ (by simp)
  have h0 := hL 0 (by simp)
  have hsub : L Aₜ - L 0 = ExteriorAlgebra.map f U := by
    rw [hA, h0, ← map_sub]
    rfl
  have hd : v Aₜ - v 0 = d := by
    change grassmannScalarPart _ (L Aₜ) - grassmannScalarPart _ (L 0) = _
    rw [← map_sub, hsub, grassmannScalarPart_exteriorMap]
  refine ⟨hd, ?_⟩
  rw [map_sub, map_smul, map_one]
  change V Aₜ - V 0 = ExteriorAlgebra.map f U - d • 1
  rw [← hsub, ← hd, sub_smul]
  dsimp only [V]
  abel

end TiltedIsing.Impl.Transfer
end
