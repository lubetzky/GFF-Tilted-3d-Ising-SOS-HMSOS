-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalFibre
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalLabels
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSampledRootedFibre
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSourceIdentification

/-! # The signed physical planar row over the product of input labels -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The physical regular projection is the signed sum of its rows over
the product of the physical input labels. The finite history regrouping
uses the same combined input for the Boolean and physical label
presentations, including the single free-edge label. Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVProjectedRegularFibre_eq_sum_labelRows_of_patchDet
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
    let B := ∀ v, HmsosSampledUVLabel (p v)
    let X (d : Fin n → Γ) := Finset.univ.image (fun j =>
      torusFirstStepImageOutputOccurrence ((o j).1 + (d j).val, (o j).2))
    let w (d : Fin n → Γ) := firstTreeSupportWindowSize sites (X d)
    ∀ (gen : (d : Fin n → Γ) → Fin n → Fin (2 * w d)),
      (∀ d, Function.Injective (gen d)) →
      (∀ d, Finset.univ.image (gen d) = firstTreeWindowLabels sites (w d) (X d)) →
    let q (b : B) v := hmsosSampledUVLabelInput (p v) (b v)
    let coeff (input : V → FirstSourceCombinedInput) v := hmsosSampledUVPlanarBase Q D.weights (input v)
    let patch (input : V → FirstSourceCombinedInput) v := (firstSourceCombinedData L M (input v)).2.2
    let words (input : V → FirstSourceCombinedInput) := firstTreePatchWord (fun v => (firstSourceCombinedData L M (input v)).1)
    let label (input : V → FirstSourceCombinedInput) := firstTreeInputSlotLabel (words input)
    let idx (input : V → FirstSourceCombinedInput) := firstTreePatchSlotIndex (fun v => (firstSourceCombinedData L M (input v)).1)
    let colour (input : V → FirstSourceCombinedInput) j := (label input j).2
    let H (input : V → FirstSourceCombinedInput) := HmsosSampledUVBBFHistoryIndex (firstTreeInputWordFamily (words input)) (colour input)
    let lift (d : V → Γ) v := hmsosSampledUVTranslateInput (d v).val (p v)
    let embedded (d : V → Γ) := Set.InjOn (QuotientAddGroup.mk' Γ)
      ((Finset.univ.biUnion fun v => (lift d v).support).image Prod.fst : Set HexCoord)
    let prefactor (input : V → FirstSourceCombinedInput) := ((i.val.1 + 1).factorial : ℂ)⁻¹ *
      ∏ v, hmsosSampledUVSourceWordPhase L M (input v) *
        (coeff input v / (selectedPatchMatrix (patch input v) D.weights).det)
    let entry (input : V → FirstSourceCombinedInput) (h : H input) (d : (V → Γ) × (Fin n → Γ)) :=
      let S := X d.2
      let shifted v := (patch input v).translate (d.1 v).val
      let C := firstStepFamilyPatchCovariance shifted D z
      let e := firstStepFamilyPatchConvolutionVector shifted D z 1 (firstTreeWindowSite sites (w d.2))
      if embedded d.1 then
        phase S * hmsosSampledUVPlanarSourceIncrement E A (lift d.1) *
          initialEndpoint_supportSign sites S * prefactor input *
            hmsosSampledUVBBFHistoryEntry C (firstTreeInputWordFamily (words input))
              (colour input) (idx input) (idx input) (e ∘ label input) (gen d.2) h
      else 0
    ∀ (planar : B → ℂ),
    (∀ b v, coeff (q b) v ≠ 0 → (selectedPatchMatrix (patch (q b) v) D.weights).det ≠ 0) →
    (∑' j, ∑' S, ENNReal.ofReal (q₀ ^ S.card * ‖row j S‖)) ≤ B₀ →
    (∀ b, (∀ h, Summable (fun d => ‖entry (q b) h d‖)) ∧
      planar b = ∑ h : H (q b), ∑' d, entry (q b) h d) →
    (∑' j : I, projected j.val.val.val) = ∑ b, planar b := by
  intro Γ V I out phase project U row projected B X w gen hgen himage
    q coeff patch words label idx colour H lift embedded prefactor entry planar hdet hmass hentry
  let B' := {b : V → Bool // ∀ v e, p v = Sum.inr e → b v = false}
  let e := sampledUVRegularLabelEquiv p
  let q' (b : B') v := (p v).combined (b.val v)
  have hq (b : B') : q (e.symm b) = q' b := by
    funext v
    simpa only [q, q', e, Equiv.apply_symm_apply] using
      (sampledUVRegularLabelEquiv_combined p (e.symm b) v).symm
  have hd (b : B') (v : V) : coeff (q' b) v ≠ 0 →
      (selectedPatchMatrix (patch (q' b) v) D.weights).det ≠ 0 :=
    hq b ▸ hdet (e.symm b) v
  have hs (b : B') : ∀ h, Summable (fun d => ‖entry (q' b) h d‖) :=
    hq b ▸ (hentry (e.symm b)).1
  let total (input : V → FirstSourceCombinedInput) := ∑ h : H input, ∑' d, entry input h d
  calc
    _ = ∑ b : B', total (q' b) :=
      hmsosSampledUVProjectedRegularFibre_eq_sum_history_of_patchDet
        Q hT D z L M sites E A a i p hi hproj hsmall o ho y hrExt hq₀ hB₀
        gen hgen himage hd hmass hs
    _ = ∑ b : B, total (q b) := hmsosSampledUVPhysicalLabel_sum_eq p total
    _ = _ := Finset.sum_congr rfl (fun b _ => (hentry b).2.symm)

end TiltedIsing.Impl.Transfer

end
