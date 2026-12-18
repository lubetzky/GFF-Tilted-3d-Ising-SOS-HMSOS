-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPlanarCoefficient
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularFibre
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTranslation
import Mathlib.Tactic

/-! # The signed physical planar coefficient on independent input lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Moving a labelled input to its physical planar lift transports the
same original word and covariance to any finite exterior window.
The bare coefficient is translation invariant. The physical source
continues to be evaluated on the lifted input
(Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarCumulant_liftAt_eq
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → TorusFirstTreesPlanarInput) (b : Fin (r + 1) → Bool)
    (a : Fin (r + 1) → HexCoord) {d : ℕ} (site : Fin d → HexCoord) :
    let q v := (p v).combined (b v)
    let q' v := (hmsosSampledUVTranslateInput (a v) (p v)).combined (b v)
    let S v := (firstSourceCombinedData L M (q v)).2.2.translate (a v)
    let e := firstStepFamilyPatchOriginalExternal S D z 1 site
    let coeff := hmsosSampledUVPlanarBase Q D.weights
    firstStepFamilySourceCombinedCumulant L M D z 1 site q' (coeff ∘ q') =
      gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D z)
        (fun v => coeff (q v) • ((firstSourceCombinedWord L M (q v)).map (fun j =>
          ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, j.1⟩, j.2)))).prod) := by
  intro q q' S e coeff
  let S₀ v := (firstSourceCombinedData L M (q v)).2.2
  let S' v := (firstSourceCombinedData L M (q' v)).2.2
  let hs v := sampledUVCombinedSupport_translate L M (p v) (b v) (a v)
  let E v := firstBulkTranslatedSlotMap (S₀ v) (S' v) (firstBulkFourierShift (a v)) (hs v)
  let ew v j := (E v (j, true)).1
  let eb v j := (E v (j, false)).1
  have hb v j : selectedPatchFourierCoord (-(S' v).black (eb v j)) =
      selectedPatchFourierCoord (-(S v).black j) + 0 := by
    rw [add_zero, (firstBulkTranslatedSlotMap_endpoints (S₀ v) (S' v) _ (hs v)).1 j]
    change _ = selectedPatchFourierCoord (-((S₀ v).black j + a v))
    rw [selectedPatchFourierCoord_neg_add]
  have hw v j : selectedPatchFourierCoord (-(S' v).white (ew v j)) =
      selectedPatchFourierCoord (-(S v).white j) + 0 := by
    rw [add_zero, (firstBulkTranslatedSlotMap_endpoints (S₀ v) (S' v) _ (hs v)).2 j]
    change _ = selectedPatchFourierCoord (-((S₀ v).white j + a v))
    rw [selectedPatchFourierCoord_neg_add]
  have he := firstStepFamilyOriginalWordCumulant_reindex_translate S S' ew eb D z 1
    site 0 hb hw (fun v => firstSourceCombinedWord L M (q v))
    (coeff ∘ q)
  have hm v j : firstBulkPatchWordMap ew eb v j = E v j := by
    apply Prod.ext
    · rcases j with ⟨j, b⟩
      cases b <;> rfl
    · exact (firstBulkTranslatedSlotMap_color (S₀ v) (S' v) _ (hs v) j).symm
  simp only [hm, add_zero] at he
  unfold firstStepFamilySourceCombinedCumulant
  dsimp only
  have hcoef v : coeff (q' v) = coeff (q v) := sampledUVPlanarBase_translate Q D.weights (p v) (b v) (a v)
  simp_rw [Function.comp_apply, hcoef]
  refine Eq.trans ?_ he
  congr 1
  funext v
  congr 1
  have hword := sampledUVCombinedWord_prod_translate L M (p v) (b v) (a v)
    (fun j => firstTreePatchFullVector
      (firstStepFamilyPatchOriginalExternal S' D z 1 site)
      (⟨v,j.1⟩,j.2))
  simpa only [firstBulkTranslatedSlotMap_color] using hword

/-- Selected-patch readout of a signed planar history row at an arbitrary
exterior coordinate, with the original connected factorial. -/
@[expose] noncomputable def hmsosSampledUVSelectedPlanarCoordinate
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstSourceCombinedInput) (a : Fin (r + 1) → HexCoord)
    (coeff : Fin (r + 1) → ℂ) {d : ℕ} (site : Fin d → HexCoord)
    (U : Finset (Fin (2 * d))) : ℂ :=
  let patch v := (firstSourceCombinedData L M (p v)).2.2
  let n v := (firstSourceCombinedData L M (p v)).1
  let words := firstTreePatchWord n
  let label := firstTreeInputSlotLabel words
  let idx := firstTreePatchSlotIndex n
  ((r + 1).factorial : ℂ)⁻¹ *
    ((∏ v, hmsosSampledUVSourceWordPhase L M (p v) *
        (coeff v / (selectedPatchMatrix (patch v) D.weights).det)) *
      torusFirstStepBBFCoordinateSum
        (firstStepFamilyPatchCovariance (fun v => (patch v).translate (a v)) D z)
        (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx
        (firstStepFamilyPatchConvolutionVector (fun v => (patch v).translate (a v)) D z 1 site ∘ label) U)

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVSelectedPlanarCoordinate_eq
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstSourceCombinedInput) (a : Fin (r + 1) → HexCoord)
    (coeff : Fin (r + 1) → ℂ) {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2 * d)))
    (hdet : ∀ v, coeff v ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (p v)).2.2 D.weights).det ≠ 0) :
    let S v := (firstSourceCombinedData L M (p v)).2.2.translate (a v)
    let e := firstStepFamilyPatchOriginalExternal S D z 1 site
    ((r + 1).factorial : ℂ)⁻¹ * (monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D z)
        (fun v => coeff v • ((firstSourceCombinedWord L M (p v)).map
          (fun j => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, j.1⟩, j.2)))).prod)) =
        hmsosSampledUVSelectedPlanarCoordinate D z L M p a coeff site U := by
  intro S e
  let phase v := hmsosSampledUVSourceWordPhase L M (p v)
  have hword v :
      coeff v • ((firstSourceCombinedWord L M (p v)).map
        (fun j => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, j.1⟩, j.2)))).prod =
        phase v • (coeff v • firstTreePatchFullInput e v) := by
    have h := hmsosSampledUVSourceWordPhase_spec L M (p v) _
      (fun j => firstTreePatchFullVector e (⟨v, j.1⟩, j.2))
    simp only [List.map_append, List.prod_append, List.map_ofFn, Function.comp_def,
      ← ExteriorAlgebra.ιMulti_apply] at h
    rw [h, smul_comm]
    rfl
  have hdet' v (hv : coeff v ≠ 0) : (selectedPatchMatrix (S v) D.weights).det ≠ 0 := by
    simpa only [S, selectedPatchMatrix_translate] using hdet v hv
  simp_rw [hword]
  rw [firstTreeCovarianceCumulant_smul_inputs,
    firstStepFamilyPatchOriginalCumulant_eq S D z 1 site coeff hdet', map_smul, smul_eq_mul]
  unfold firstStepFamilyPatchCumulant hmsosSampledUVSelectedPlanarCoordinate
  rw [← firstTreePatchFullInput_insertion,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even _))]
  simp only [phase, S, selectedPatchMatrix_translate, Finset.prod_mul_distrib, mul_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The physical planar summand of a regular labelled mixed lift equals
its centred source factor times the signed selected BBF exterior row.
The source factor uses the separate physical input lifts and the
window sign belongs to the actual retained support
(Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularPlanarOutputRow_eq_lifted_selected_of_patchDet
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (S : Finset FieldOccurrence) (hS : FirstTreePhysicalSupport S)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E))
    (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput) (b : Fin (i.1 + 1) → Bool)
    (a : Fin (i.1 + 1) → HexCoord)
    (hlift : ∀ v, firstSourceFiniteInputMap E (i.2 v) =
      (hmsosSampledUVTranslateInput (a v) (p v)).combined (b v)) :
    let d := firstTreeSupportWindowSize sites S
    let q v := (p v).combined (b v)
    let lift v := hmsosSampledUVTranslateInput (a v) (p v)
    let coeff v := hmsosSampledUVPlanarBase Q D.weights (q v)
    (∀ v, coeff v ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (q v)).2.2 D.weights).det ≠ 0) →
    hmsosMovingFirstStepSourceSummand Q D L M sites z E A S i =
      hmsosSampledUVPlanarSourceIncrement E A lift *
        (initialEndpoint_supportSign sites S * hmsosSampledUVSelectedPlanarCoordinate D z L M q a coeff
          (firstTreeWindowSite sites d) (firstTreeWindowLabels sites d S)) := by
  intro d q lift coeff hdet
  rw [hmsosMovingFirstStepSourceSummand_eq_liftIncrement_mul Q D z L M sites E A S hS i lift b hlift]
  let site := firstTreeWindowSite sites d
  let U := firstTreeWindowLabels sites d S
  let input := firstSourceFiniteInputMap E
  let bare := hmsosSampledUVPlanarBase Q D.weights
  let q' v := (lift v).combined (b v)
  have hm : input ∘ i.2 = q' := funext hlift
  have hcoeff : (bare ∘ input) ∘ i.2 = bare ∘ q' :=
    congrArg (bare ∘ ·) hm
  have hread :
      firstStepFamilySourceCombinedLogCoefficient L M D z 1 site input (bare ∘ input) i U =
        hmsosSampledUVSelectedPlanarCoordinate D z L M q a coeff site U := by
    unfold firstStepFamilySourceCombinedLogCoefficient firstStepFamilySourceCombinedSeriesTerm
    rw [map_smul, smul_eq_mul, hm, hcoeff, hmsosSampledUVPlanarCumulant_liftAt_eq Q D z L M p b a site]
    exact sampledUVSelectedPlanarCoordinate_eq D z L M q a coeff site U hdet
  exact congrArg (fun X : ℂ => hmsosSampledUVPlanarSourceIncrement E A lift *
    (initialEndpoint_supportSign sites S * X)) hread

end TiltedIsing.Impl.Transfer

end
