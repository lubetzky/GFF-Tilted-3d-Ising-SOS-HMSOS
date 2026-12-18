-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularFibre
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedLiftReadout
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarkedHistories
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import Mathlib.Tactic

/-! # Signed seed coefficients at arbitrary physical field support -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The centered source multiplier in the physical first-step expansion
factors out of the signed planar cumulant at every exterior support. The
bare coefficient retains the original window sign and the full activity
factorial. An injection of a free source still has multiplier
`exp A - 1` at its original planar edge (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosMovingFirstStepSourceSummand_eq_liftIncrement_mul
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (S : Finset FieldOccurrence) (hS : FirstTreePhysicalSupport S)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E))
    (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput) (b : Fin (i.1 + 1) → Bool)
    (hp : ∀ v, firstSourceFiniteInputMap E (i.2 v) = (p v).combined (b v)) :
    let input := firstSourceFiniteInputMap E
    let coeff := hmsosSampledUVPlanarBase Q D.weights ∘ input
    let d := firstTreeSupportWindowSize sites S
    let bare := initialEndpoint_supportSign sites S *
      firstStepFamilySourceCombinedLogCoefficient L M D z 1 (firstTreeWindowSite sites d)
        input coeff i (firstTreeWindowLabels sites d S)
    hmsosMovingFirstStepSourceSummand Q D L M sites z E A S i =
      hmsosSampledUVPlanarSourceIncrement E A p * bare := by
  intro input coeff d bare
  let original (B : CoefficientRgFiniteSource E) :=
    firstSourceCombinedCoefficient Q D.weights (fun _ => 1)
      (fun edge => ∑ e : E, if torusFirstStepSourceEdge e.val = edge then B e else 0)
      E (fun e => if h : e ∈ E then B ⟨e, h⟩ else 0) ∘ input
  let factor (B : CoefficientRgFiniteSource E) :=
    ∏ v, hmsosSampledUVPlanarSource E B (input (i.2 v))
  let term (c : FirstSourceFiniteInput E → ℂ) :=
    firstStepFamilySourceCombinedLogCoefficient L M D z 1 (firstTreeWindowSite sites d)
      input c i (firstTreeWindowLabels sites d S)
  have hcoeff (B : CoefficientRgFiniteSource E) (j : FirstSourceFiniteInput E) :
      original B j = hmsosSampledUVPlanarSource E B (input j) * coeff j := by
    cases j with
    | inl p => rfl
    | inr e =>
      simp [original, input, coeff, firstSourceFiniteInputMap, firstSourceCombinedCoefficient,
        hmsosSampledUVPlanarSource, hmsosSampledUVPlanarBase, firstSourceFreeCoefficient,
        torusFirstStepSourceEdge, e.property, mul_comm]
  have hterm (B : CoefficientRgFiniteSource E) : term (original B) = factor B * term coeff := by
    unfold term firstStepFamilySourceCombinedLogCoefficient firstStepFamilySourceCombinedSeriesTerm
      firstStepFamilySourceCombinedCumulant
    simp only [Function.comp_apply, hcoeff, Finset.prod_mul_distrib, firstTreeCovarianceCumulant_smul_inputs,
      map_smul, smul_eq_mul, factor]
    ring
  have hlift : hmsosSampledUVPlanarSourceIncrement E A p = factor A - factor 0 := by
    have hfact (B : CoefficientRgFiniteSource E) :
        factor B = ∏ v, (p v).sourceFactor (E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding)
          (B ∘ (Finset.equivMap _ E).symm) := by
      apply Finset.prod_congr rfl
      intro v _
      rw [show input (i.2 v) = (p v).combined (b v) from hp v]
      exact hmsosSampledUVPlanarSource_combined E B (p v) (b v)
    unfold hmsosSampledUVPlanarSourceIncrement
    rw [hfact A, hfact 0]
  unfold hmsosMovingFirstStepSourceSummand
  rw [ite_eq_left hS]
  change initialEndpoint_supportSign sites S * (term (original A) - term (original 0)) = _
  rw [hterm, hterm, ← sub_mul, hlift]
  dsimp only [bare, term]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Split the physical sampled ultraviolet coefficient over the original
interaction labels at any outgoing coordinate. All labels have the same
original site word on the quotient, including the single label of a
free-source input. The projected source multiplier is inserted before
the decomposition and the activity factorial remains common to the
signed BBF rows (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularTorusOutputRow_eq_sum_labels
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex
      (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hq : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.2 v))
    (hchart : ∀ v R, p v = Sum.inl R →
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset R) : Set HexCoord))
    (hsmall : ∀ v R, i.2 v = Sum.inl R → (rgTorusPatternSize R : ℝ) < F.cstar * (T.scale : ℝ))
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :
    let Δ := hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
      hmsosSampledUVTupleSource i.2 0
    let I := ∀ v, HmsosSampledUVLabel (p v)
    let bare v (b : HmsosSampledUVLabel (p v)) := (hmsosSampledUVLabelInput (p v) b).elim
      (firstTreeCanonicalInputCoefficient Q w y)
      (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
    let words := hmsosSampledUVInputWord ∘ i.2
    let label := firstTreeInputSlotLabel words
    let idx := Prod.fst ∘ label
    let colour j := decide ((label j).2 = 0)
    let row := torusFirstStepBBFCoordinateSum (hmsosSampledUVSiteCovariance T y P)
      (firstTreeInputWordFamily words) colour idx idx (torusFirstTreesPatternWordVector ∘ label) U
    Δ * hmsosSampledUVTupleCoefficient F β ξ T hT w y P i U =
      ∑ b : I, Δ * ((((i.1 + 1).factorial : ℂ)⁻¹ * ∏ v, bare v (b v)) * row) := by
  intro Δ I bare words label idx colour row
  have hbase v : torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v) = ∑ b, bare v b :=
    hmsosSampledUVTorusBase_eq_sum_labels Q hT w y (i.2 v) (p v) (hi v) (hq v) (hchart v)
      (hsmall v)
  rw [hmsosSampledUVTupleCoefficient_eq_bbfSum]
  change Δ * ((((i.1 + 1).factorial : ℂ)⁻¹ * ∏ v,
      torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v)) * row) = _
  simp only [hbase]
  rw [Fintype.prod_sum bare, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]

end TiltedIsing.Impl.Transfer

end
