-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedJointFibre
public import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarPerm
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularFibre
import Mathlib.Tactic

/-! # Signed planar histories on an absolute ultraviolet output fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- The BBF history indices before choosing the exterior assignment. -/
abbrev HmsosSampledUVBBFHistoryIndex
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (a : GaussianOccurrenceFamily V N) (colour : Fin N → Bool) :=
  Σ P : {P : Finset (Fin N) //
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack},
    Σ S : {S // S ∈ wickSpanningTrees (V := V)},
      let role := firstTreeChoiceRole colour P.val
      let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role P.property)
      {h // h ∈ compatibleContractionHistories S.val.toList f.blackVertex f.whiteVertex}

/-- The signed coordinate of one BBF history, including all assignments
of its external slots to the enumerated support. -/
@[expose] noncomputable def hmsosSampledUVBBFHistoryEntry
    {V : Type*} [Fintype V] [LinearOrder V] {N m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (v : Fin n → Fin (2 * d))
    (h : HmsosSampledUVBBFHistoryIndex a colour) : ℂ :=
  ∑ σ : Fin (firstTreeRoleCount (firstTreeChoiceRole colour h.1.val) .external) ≃ Fin n,
    torusFirstStepBBFPermEntry C a colour b w e v ⟨h.1, h.2.1, h.2.2, σ⟩

private theorem sampledUVBBF_sum_permEntry_eq_sum_history
    {V : Type*} [Fintype V] [LinearOrder V] {N m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (v : Fin n → Fin (2 * d)) :
    (∑ h, torusFirstStepBBFPermEntry C a colour b w e v h) =
      ∑ h, hmsosSampledUVBBFHistoryEntry C a colour b w e v h := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S _
  exact Fintype.sum_prod_type _

/-- Read the selected planar coordinate on any enumeration of its physical
output support. The sum retains each balanced choice, spanning tree,
compatible history, and exterior assignment, with one connected
factorial (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSelectedPlanarCoordinate_eq_sum_permEntry
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstSourceCombinedInput) (a : Fin (r + 1) → HexCoord)
    (coeff : Fin (r + 1) → ℂ) {d n : ℕ} (site : Fin d → HexCoord)
    (gen : Fin n → Fin (2 * d)) (hgen : Function.Injective gen) :
    let patch v := (firstSourceCombinedData L M (p v)).2.2
    let shifted v := (patch v).translate (a v)
    let words := firstTreePatchWord (fun v => (firstSourceCombinedData L M (p v)).1)
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex (fun v => (firstSourceCombinedData L M (p v)).1)
    let C := firstStepFamilyPatchCovariance shifted D z
    let e := firstStepFamilyPatchConvolutionVector shifted D z 1 site
    let prefactor := ((r + 1).factorial : ℂ)⁻¹ *
      ∏ v, hmsosSampledUVSourceWordPhase L M (p v) *
        (coeff v / (selectedPatchMatrix (patch v) D.weights).det)
    hmsosSampledUVSelectedPlanarCoordinate D z L M p a coeff site (Finset.univ.image gen) =
      prefactor * ∑ h, torusFirstStepBBFPermEntry C (firstTreeInputWordFamily words)
        (fun j => (label j).2) idx idx (e ∘ label) gen h := by
  intro patch shifted words label idx C e prefactor
  change ((r + 1).factorial : ℂ)⁻¹ *
      ((∏ v, hmsosSampledUVSourceWordPhase L M (p v) *
          (coeff v / (selectedPatchMatrix (patch v) D.weights).det)) *
        torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily words)
          (fun j => (label j).2) idx idx (e ∘ label) (Finset.univ.image gen)) = _
  rw [torusFirstStepBBFCoordinateSum_eq_permSum _ _ _ _ _ _ gen hgen,
    torusFirstStepBBFCoordinatePermSum_eq_sum_entry]
  exact (mul_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Expand the actual signed planar coefficient at an absolute output
support. The order correction belongs to the finite window, and the
centered source multiplier uses the lifted inputs. Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVRegularPlanarOutputRow_eq_sum_permEntry_of_patchDet
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (X : Finset FieldOccurrence) (hX : FirstTreePhysicalSupport X)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E))
    (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput) (b : Fin (i.1 + 1) → Bool)
    (a : Fin (i.1 + 1) → HexCoord)
    (hlift : ∀ v, firstSourceFiniteInputMap E (i.2 v) =
      (hmsosSampledUVTranslateInput (a v) (p v)).combined (b v))
    {n : ℕ} (gen : Fin n → Fin (2 * firstTreeSupportWindowSize sites X))
    (hgen : Function.Injective gen)
    (himage : Finset.univ.image gen =
      firstTreeWindowLabels sites (firstTreeSupportWindowSize sites X) X) :
    let d := firstTreeSupportWindowSize sites X
    let q v := (p v).combined (b v)
    let lift v := hmsosSampledUVTranslateInput (a v) (p v)
    let coeff v := hmsosSampledUVPlanarBase Q D.weights (q v)
    let patch v := (firstSourceCombinedData L M (q v)).2.2
    let shifted v := (patch v).translate (a v)
    let words := firstTreePatchWord (fun v => (firstSourceCombinedData L M (q v)).1)
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex (fun v => (firstSourceCombinedData L M (q v)).1)
    let C := firstStepFamilyPatchCovariance shifted D z
    let e := firstStepFamilyPatchConvolutionVector shifted D z 1 (firstTreeWindowSite sites d)
    let prefactor := ((i.1 + 1).factorial : ℂ)⁻¹ *
      ∏ v, hmsosSampledUVSourceWordPhase L M (q v) *
        (coeff v / (selectedPatchMatrix (patch v) D.weights).det)
    (∀ v, coeff v ≠ 0 → (selectedPatchMatrix (patch v) D.weights).det ≠ 0) →
    hmsosMovingFirstStepSourceSummand Q D L M sites z E A X i =
      hmsosSampledUVPlanarSourceIncrement E A lift * (initialEndpoint_supportSign sites X *
        (prefactor * ∑ h, torusFirstStepBBFPermEntry C (firstTreeInputWordFamily words)
          (fun j => (label j).2) idx idx (e ∘ label) gen h)) := by
  intro d q lift coeff patch shifted words label idx C e prefactor hdet
  rw [hmsosSampledUVRegularPlanarOutputRow_eq_lifted_selected_of_patchDet
    Q D z L M sites E A X hX i p b a hlift hdet, ← himage]
  rw [hmsosSampledUVSelectedPlanarCoordinate_eq_sum_permEntry D z L M q a coeff
    (firstTreeWindowSite sites d) gen hgen]

/-- Sum a signed planar expansion over all absolute periods before or
after the finite sum of histories. Absolute summability is needed for each
history on the full period space (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarHistory_tsum_eq_sum_tsum
    {B P : Type*} {H : B → Type*} [Fintype B] [∀ b, Fintype (H b)]
    (term : B → P → ℂ) (entry : (b : B) → H b → P → ℂ)
    (heq : ∀ b p, term b p = ∑ h, entry b h p)
    (hs : ∀ b h, Summable fun p => ‖entry b h p‖) :
    (∀ b, Summable fun p => ‖term b p‖) ∧
      (∑ b, ∑' p, term b p) = ∑ b, ∑ h, ∑' p, entry b h p := by
  refine ⟨fun b => ?_, ?_⟩
  · exact (summable_sum (s := Finset.univ) fun h _ => hs b h).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun p => by rw [heq]; exact norm_sum_le _ _)
  · apply Finset.sum_congr rfl
    intro b _
    simp only [heq]
    exact Summable.tsum_finsetSum fun h _ => (hs b h).of_norm

set_option backward.isDefEq.respectTransparency false in
/-- Sum the signed physical planar term over the regular input fibre and
all its retained exterior lifts. The connected histories can be summed
after the lifts, with the phase evaluated on the absolute support.
There is one label for a free input and two labels for an interaction
input. Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVRegularJointFibre_eq_sum_history_of_patchDet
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
    {n : ℕ} (out : Fin n → HexVertex)
    (hout : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ out))
    (phase : Finset FieldOccurrence → ℂ) :
    let Γ := rgPeriodLattice T.basis
    let V := Fin (i.val.1 + 1)
    let I := (hmsosSampledUVRegularProjection T E a) ⁻¹' {i}
    let O := {S : Finset FieldOccurrence //
      FirstTreePhysicalSupport S ∧ S.card = n ∧
        S.image (quotientHex Γ ∘ hmsosSampledUVOutputVertex) =
          Finset.univ.image (quotientHex Γ ∘ out)}
    let B := {b : V → Bool // ∀ v e, p v = Sum.inr e → b v = false}
    let X (d : Fin n → Γ) := Finset.univ.image (fun j =>
      torusFirstStepImageOutputOccurrence ((out j).1 + (d j).val, (out j).2))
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
    let row (j : I) (S : O) :=
      phase S.val * hmsosMovingFirstStepSourceSummand Q D L M sites z E A S.val j.val.val.val
    (∀ b v, coeff b v ≠ 0 → (selectedPatchMatrix (patch b v) D.weights).det ≠ 0) →
    Summable (fun u : I × O => ‖row u.1 u.2‖) →
    (∀ b h, Summable (fun d => ‖entry b h d‖)) →
    (∑' j : I, ∑' S : O, row j S) = ∑ b : B, ∑ h : H b, ∑' d, entry b h d := by
  intro Γ V I O B X w gen hgen himage q coeff patch words label idx colour H
    lift embedded prefactor entry row hdet hrow hentry
  let f j S := phase S * hmsosMovingFirstStepSourceSummand Q D L M sites z E A S j
  obtain ⟨_, hsum⟩ := hmsosSampledUVRegularJointFibre_tsum hT E a i p hi hproj hsmall out hout f hrow
  let term (b : B) (d : (V → Γ) × (Fin n → Γ)) :=
    if h : (∀ v, hmsosSampledUVFiniteInputEligible E ((lift d.1 v).combined (b.val v))) ∧
        embedded d.1 then
      f ⟨i.val.1, fun v => hmsosSampledUVFiniteInput E ((lift d.1 v).combined (b.val v)) (h.1 v)⟩ (X d.2)
    else 0
  have hterm (b : B) (d : (V → Γ) × (Fin n → Γ)) :
      term b d = ∑ h : H b, entry b h d := by
    by_cases hemb : embedded d.1
    · by_cases helig : ∀ v, hmsosSampledUVFiniteInputEligible E ((lift d.1 v).combined (b.val v))
      · let output := hmsosSampledUVPhysicalOutputFibre T out hout d.2
        have hX : FirstTreePhysicalSupport (X d.2) := by
          have hval : output.val = X d.2 := by
            change (Finset.univ.image (fun j => ((out j).1 + (d.2 j).val, (out j).2))).image
              torusFirstStepImageOutputOccurrence = _
            rw [Finset.image_image]
            rfl
          exact hval ▸ output.property.1
        rw [show term b d = _ from dite_eq_left ⟨helig, hemb⟩]
        unfold f
        rw [hmsosSampledUVRegularPlanarOutputRow_eq_sum_permEntry_of_patchDet Q D z L M sites E A
          (X d.2) hX _ p b.val (fun v => (d.1 v).val)
          (fun v => sampledUVFiniteInputMap_input E _ (helig v)) (gen d.2) (hgen d.2)
          (himage d.2) (hdet b)]
        simp only [sampledUVBBF_sum_permEntry_eq_sum_history, entry, ite_eq_left hemb,
          ← Finset.mul_sum, prefactor, lift, patch, coeff, q, words, label, idx, colour, w, mul_assoc]
        rfl
      · rw [show term b d = 0 from dite_eq_right (fun h => helig h.1)]
        simp only [entry, ite_eq_left hemb,
          hmsosSampledUVPlanarSourceIncrement_zero_of_ineligible E A (lift d.1) b.val helig,
          mul_zero, zero_mul, Finset.sum_const_zero]
    · rw [show term b d = 0 from dite_eq_right (fun h => hemb h.2)]
      simp only [entry, ite_eq_right hemb, Finset.sum_const_zero]
  exact hsum.trans (hmsosSampledUVPlanarHistory_tsum_eq_sum_tsum term entry hterm hentry).2

end TiltedIsing.Impl.Transfer

end
