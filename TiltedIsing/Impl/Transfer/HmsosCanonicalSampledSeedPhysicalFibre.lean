-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPlanarHistorySum
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedProjectionPhase
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTorusLift
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalPin
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSourceIdentification
import Mathlib.Tactic

/-! # The physical degree-preserving UV projection on a regular input fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The degree-preserving planar projection on a regular input fibre
is the signed sum of the grouped physical histories. The raw planar
degree mass supplies joint summability over labelled inputs and absolute
output lifts. Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVProjectedRegularFibre_eq_sum_history_of_patchDet
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (a : ℝ)
    (i : hmsosSampledUVRegularTorusSet T E a)
    (p : Fin (i.val.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hproj : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.val.2 v))
    (hsmall : ∀ v P, p v = Sum.inl P →
      (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    {n : ℕ} (o : Fin n → HexVertex)
    (ho : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ o))
    (y : Fin 3 → ℂ) {rExt : ℝ} (hrExt : |rExt| ≤ 1) {q₀ : ℝ} (hq₀ : 0 < q₀)
    {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ⊤) :
    let Γ := rgPeriodLattice T.basis
    let V := Fin (i.val.1 + 1)
    let I := (hmsosSampledUVRegularProjection T E a) ⁻¹' {i}
    let out := torusFirstStepImageSiteEquiv T
    let phase := hmsosSampledUVPlanarProjectionPhase out y rExt
    let project (S : Finset FieldOccurrence) :=
      S.image (out.symm ∘ quotientHex Γ ∘ hmsosSampledUVOutputVertex)
    let U := Finset.univ.image (out.symm ∘ quotientHex Γ ∘ o)
    let row (j : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) (S : Finset FieldOccurrence) :=
      hmsosMovingFirstStepSourceSummand Q D L M sites z E A S j
    let projected j := ∑' S : project ⁻¹' {U},
      if S.val.card = (project S.val).card then phase S.val * row j S.val else 0
    let B := {b : V → Bool // ∀ v e, p v = Sum.inr e → b v = false}
    let X (d : Fin n → Γ) := Finset.univ.image (fun j =>
      torusFirstStepImageOutputOccurrence ((o j).1 + (d j).val, (o j).2))
    let w (d : Fin n → Γ) := firstTreeSupportWindowSize sites (X d)
    ∀ (gen : (d : Fin n → Γ) → Fin n → Fin (2 * w d)),
      (∀ d, Function.Injective (gen d)) →
      (∀ d, Finset.univ.image (gen d) = firstTreeWindowLabels sites (w d) (X d)) →
    let q (b : B) v := (p v).combined (b.val v)
    let coeff (b : B) v := hmsosSampledUVPlanarBase Q D.weights (q b v)
    let patch (b : B) v := (firstSourceCombinedData L M (q b v)).2.2
    let words (b : B) := firstTreePatchWord (fun v => (firstSourceCombinedData L M (q b v)).1)
    let label (b : B) := firstTreeInputSlotLabel (words b)
    let idx (b : B) := firstTreePatchSlotIndex (fun v => (firstSourceCombinedData L M (q b v)).1)
    let colour (b : B) j := (label b j).2
    let H (b : B) := HmsosSampledUVBBFHistoryIndex (firstTreeInputWordFamily (words b)) (colour b)
    let lift (d : V → Γ) v := hmsosSampledUVTranslateInput (d v).val (p v)
    let embedded (d : V → Γ) := Set.InjOn (QuotientAddGroup.mk' Γ)
      ((Finset.univ.biUnion fun v => (lift d v).support).image Prod.fst : Set HexCoord)
    let prefactor (b : B) := ((i.val.1 + 1).factorial : ℂ)⁻¹ *
      ∏ v, hmsosSampledUVSourceWordPhase L M (q b v) *
        (coeff b v / (selectedPatchMatrix (patch b v) D.weights).det)
    let entry (b : B) (h : H b) (d : (V → Γ) × (Fin n → Γ)) :=
      let S := X d.2
      let shifted v := (patch b v).translate (d.1 v).val
      let C := firstStepFamilyPatchCovariance shifted D z
      let e := firstStepFamilyPatchConvolutionVector shifted D z 1 (firstTreeWindowSite sites (w d.2))
      if embedded d.1 then
        phase S * hmsosSampledUVPlanarSourceIncrement E A (lift d.1) *
          initialEndpoint_supportSign sites S * prefactor b *
            hmsosSampledUVBBFHistoryEntry C (firstTreeInputWordFamily (words b))
              (colour b) (idx b) (idx b) (e ∘ label b) (gen d.2) h
      else 0
    (∀ b v, coeff b v ≠ 0 → (selectedPatchMatrix (patch b v) D.weights).det ≠ 0) →
    (∑' j, ∑' S, ENNReal.ofReal (q₀ ^ S.card * ‖row j S‖)) ≤ B₀ →
    (∀ b h, Summable (fun d => ‖entry b h d‖)) →
    (∑' j : I, projected j.val.val.val) = ∑ b : B, ∑ h : H b, ∑' d, entry b h d := by
  intro Γ V I out phase project U row projected B X w gen hgen himage
    q coeff patch words label idx colour H lift embedded prefactor entry hdet hmass hentry
  let inputs : I ↪ FirstTreeInputTupleIndex (FirstSourceFiniteInput E) :=
    ⟨fun j => j.val.val.val,
      Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)⟩
  have hs := hmsosSampledUVPhysicalFibre_summable_of_absoluteMass inputs out o ho row phase
    (hmsosSampledUVPlanarProjectionPhase_norm_le out y hrExt) hq₀ hB₀ hmass
  have hzero (j : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) (S : Finset FieldOccurrence)
      (hS : ¬ FirstTreePhysicalSupport S) : row j S = 0 := by
    simp [row, hmsosMovingFirstStepSourceSummand, hS]
  calc
    _ = ∑' j : I, ∑' S : {S : Finset FieldOccurrence //
        FirstTreePhysicalSupport S ∧ S.card = n ∧
          S.image (quotientHex Γ ∘ hmsosSampledUVOutputVertex) =
            Finset.univ.image (quotientHex Γ ∘ o)}, phase S.val * row (inputs j) S.val := by
      apply tsum_congr
      intro j
      exact hmsosSampledUVProjectedPlanarRow_eq_physicalFibre out o ho (row (inputs j)) phase
        (hzero (inputs j))
    _ = _ := hmsosSampledUVRegularJointFibre_eq_sum_history_of_patchDet Q hT D z L M sites
      E A a i p hi hproj hsmall o ho phase gen hgen himage hdet hs hentry

/-- The signed positive-degree defect is zero on every regular fibre without a
projected source orbit. Both physical rows vanish directly at every retained
support, before the rooted bound or any absolute summation is used.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVProjectedRegularFibre_defect_eq_zero_of_noOrbit
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (member : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (a r : ℝ)
    (i : hmsosSampledUVRegularTorusSet T E a)
    (hmiss : ∀ v (f : E), rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∉
      torusFirstTreesInputSourceEdges (i.val.2 v))
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :
    let out := torusFirstStepImageSiteEquiv T
    let phase := hmsosSampledUVPlanarProjectionPhase out y r
    let project (S : Finset FieldOccurrence) :=
      S.image (out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex)
    let torus := (hmsosSampledUVTupleSource i.val.2 (torusFirstStepProjectSources T E A) -
        hmsosSampledUVTupleSource i.val.2 0) *
      hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT cut.cutoff.weights cut fast z y out U
        (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) i.val
    let plane := ∑' j : (hmsosSampledUVRegularProjection T E a) ⁻¹' {i},
      ∑' S : project ⁻¹' {U},
        if S.val.card = (project S.val).card then
          phase S.val * hmsosMovingFirstStepSourceSummand Q D L M sites member E A S.val j.val.val.val
        else 0
    torus - plane = 0 := by
  intro out phase project torus plane
  have ht : torus = 0 := by
    unfold torus
    rw [hmsosSampledUVTupleSource_eq_zeroInput_of_noOrbit E A i.val hmiss, sub_self, zero_mul]
  have hp : plane = 0 := by
    have hz := hmsosSampledUVRegularPlanarSummand_eq_zero_of_noOrbit Q D member L M sites E A a i hmiss
    simp only [plane, hz, mul_zero, ite_self, tsum_zero]
  rw [ht, hp, sub_zero]

end TiltedIsing.Impl.Transfer

end
