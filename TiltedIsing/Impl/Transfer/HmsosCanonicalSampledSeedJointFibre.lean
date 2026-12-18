-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedOutputFibre
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPlanarLift
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularSummation
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularFibre
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSampledRootedFibre

/-! # Labelled planar fibres with absolute exterior periods -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Reindex the regular planar fibre jointly with the independent output
periods. Thin and fat labels are retained on the interaction branch.
Each free edge has one label and must lie in the physical source set
after translation. The embedding test uses the actual input lifts.
The signed function is evaluated on the absolute input and output supports
before either sum (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularJointFibre_tsum
    {F : RGAdmissible (ℝ × ℝ)} {T : RGTorusShape} (hT : T ∈ F.tori)
    (E : Finset CoefficientRgEdge) (a : ℝ) (i : hmsosSampledUVRegularTorusSet T E a)
    (p : Fin (i.val.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hproj : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.val.2 v))
    (hsmall : ∀ v P, p v = Sum.inl P →
      (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    {n : ℕ} (out : Fin n → HexVertex)
    (hout : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ out))
    (f : FirstTreeInputTupleIndex (FirstSourceFiniteInput E) → Finset FieldOccurrence → ℂ) :
    let Γ := rgPeriodLattice T.basis
    let V := Fin (i.val.1 + 1)
    let I := (hmsosSampledUVRegularProjection T E a) ⁻¹' {i}
    let O := {S : Finset FieldOccurrence //
      FirstTreePhysicalSupport S ∧ S.card = n ∧
      S.image (quotientHex Γ ∘ hmsosSampledUVOutputVertex) =
        Finset.univ.image (quotientHex Γ ∘ out)}
    let B := {b : V → Bool // ∀ v e, p v = Sum.inr e → b v = false}
    let lift (d : V → Γ) v := hmsosSampledUVTranslateInput (d v).val (p v)
    let raw (b : B) (d : V → Γ) v := (lift d v).combined (b.val v)
    let eligible (b : B) (d : V → Γ) :=
      ∀ v, hmsosSampledUVFiniteInputEligible E (raw b d v)
    let embedded (d : V → Γ) := Set.InjOn (QuotientAddGroup.mk' Γ)
      ((Finset.univ.biUnion fun v => (lift d v).support).image Prod.fst : Set HexCoord)
    let S (z : Fin n → Γ) := Finset.univ.image (fun j =>
      torusFirstStepImageOutputOccurrence ((out j).1 + (z j).val, (out j).2))
    let term (b : B) (d : (V → Γ) × (Fin n → Γ)) :=
      if h : eligible b d.1 ∧ embedded d.1 then
        f ⟨i.val.1, fun v => hmsosSampledUVFiniteInput E (raw b d.1 v) (h.1 v)⟩ (S d.2)
      else 0
    Summable (fun j : I × O => ‖f j.1.val.val.val j.2.val‖) →
    Summable (fun q : B × ((V → Γ) × (Fin n → Γ)) => ‖term q.1 q.2‖) ∧
    (∑' j : I, ∑' X : O, f j.val.val.val X.val) = ∑ b : B, ∑' d, term b d := by
  intro Γ V I O B lift raw eligible embedded S term hs
  obtain ⟨e, he⟩ := hmsosSampledUVRegularFibre_periodEquiv hT E a i p hi hproj hsmall
  let outEquiv : (Fin n → Γ) ≃ O := hmsosSampledUVPhysicalOutputFibre T out hout
  have houtEquiv (z : Fin n → Γ) : (outEquiv z).val = S z := by
    change (Finset.univ.image (fun j => ((out j).1 + (z j).val, (out j).2))).image
      torusFirstStepImageOutputOccurrence = _
    rw [Finset.image_image]
    rfl
  let good : Set (B × ((V → Γ) × (Fin n → Γ))) :=
    {u | eligible u.1 u.2.1 ∧ embedded u.2.1}
  let index := {u : (V → Γ) × (V → Bool) //
    (∀ v, hmsosSampledUVFiniteInputEligible E ((lift u.1 v).combined (u.2 v))) ∧
      embedded u.1 ∧ (∀ v e, p v = Sum.inr e → u.2 v = false)}
  let reorder : good ≃ index × (Fin n → Γ) :=
    { toFun := fun u =>
        (⟨(u.val.2.1, u.val.1.val), u.property.1, u.property.2, u.val.1.property⟩, u.val.2.2)
      invFun := fun u =>
        ⟨(⟨u.1.val.2, u.1.property.2.2⟩, (u.1.val.1, u.2)),
          u.1.property.1, u.1.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let joint := reorder.trans (e.prodCongr outEquiv)
  let signed (j : I × O) := f j.1.val.val.val j.2.val
  let masked (u : B × ((V → Γ) × (Fin n → Γ))) := term u.1 u.2
  have hj (u : good) : signed (joint u) = masked u.val := by
    change f (e (reorder u).1).val.val.val (outEquiv u.val.2.2).val = _
    rw [he, houtEquiv]
    simp only [masked, term, dite_eq_left (show eligible u.val.1 u.val.2.1 ∧
      embedded u.val.2.1 from u.property)]
    rfl
  have hzero (u : B × ((V → Γ) × (Fin n → Γ))) (hu : u ∉ good) :
      masked u = 0 := dite_eq_right hu
  obtain ⟨hm, ht⟩ := tsum_masked_prod good joint signed masked hs hj hzero
  exact ⟨hm, hs.of_norm.tsum_prod.symm.trans ht⟩

/-- A free edge outside the physical source support kills the entire
centred multiplier. Thus when reindexing the planar row the eligibility
test can be dropped from the signed expression (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarSourceIncrement_zero_of_ineligible
    {n : ℕ} (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (p : Fin n → TorusFirstTreesPlanarInput) (b : Fin n → Bool)
    (h : ¬ ∀ v, hmsosSampledUVFiniteInputEligible E ((p v).combined (b v))) :
    hmsosSampledUVPlanarSourceIncrement E A p = 0 := by
  obtain ⟨v, hv⟩ := not_forall.mp h
  have hz (B : CoefficientRgFiniteSource E) :
      (∏ w, (p w).sourceFactor (E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding)
        (B ∘ (Finset.equivMap _ E).symm)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [← hmsosSampledUVPlanarSource_combined E B (p v) (b v)]
    exact sampledUVPlanarSource_zero_of_ineligible E B _ hv
  dsimp only [hmsosSampledUVPlanarSourceIncrement]
  rw [hz A, hz 0, sub_self]

set_option backward.isDefEq.respectTransparency false in
/-- Read the physical planar comparison row on its regular mixed fibre.
The source is evaluated on each absolute input lift, with the window sign
and boundary phase on the absolute output lift. The free-edge eligibility
test is absorbed by the centred source factor, leaving exactly the
embedding test used in the per-history comparison
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularJointFibre_eq_selected_of_patchDet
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
    (y : Fin 3 → ℂ) {n : ℕ} (out : Fin n → HexVertex)
    (hout : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ out)) :
    let Γ := rgPeriodLattice T.basis
    let V := Fin (i.val.1 + 1)
    let I := (hmsosSampledUVRegularProjection T E a) ⁻¹' {i}
    let O := {S : Finset FieldOccurrence //
      FirstTreePhysicalSupport S ∧ S.card = n ∧
      S.image (quotientHex Γ ∘ hmsosSampledUVOutputVertex) =
        Finset.univ.image (quotientHex Γ ∘ out)}
    let B := {b : V → Bool // ∀ v e, p v = Sum.inr e → b v = false}
    let q (b : B) v := (p v).combined (b.val v)
    let coeff (b : B) v := hmsosSampledUVPlanarBase Q D.weights (q b v)
    let lift (d : V → Γ) v := hmsosSampledUVTranslateInput (d v).val (p v)
    let embedded (d : V → Γ) := Set.InjOn (QuotientAddGroup.mk' Γ)
      ((Finset.univ.biUnion fun v => (lift d v).support).image Prod.fst : Set HexCoord)
    let phase (d : Fin n → Γ) := ∏ j, torusFirstStepImageBoundaryCharacter T y (out j).2 (d j)
    let S (d : Fin n → Γ) := Finset.univ.image (fun j =>
      torusFirstStepImageOutputOccurrence ((out j).1 + (d j).val, (out j).2))
    let term (b : B) (d : (V → Γ) × (Fin n → Γ)) :=
      let X := S d.2
      let w := firstTreeSupportWindowSize sites X
      if embedded d.1 then
        phase d.2 * (hmsosSampledUVPlanarSourceIncrement E A (lift d.1) *
          (initialEndpoint_supportSign sites X *
            hmsosSampledUVSelectedPlanarCoordinate D z L M (q b)
              (fun v => (d.1 v).val) (coeff b) (firstTreeWindowSite sites w)
              (firstTreeWindowLabels sites w X)))
      else 0
    let row (j : I) (X : O) := hmsosMovingFirstStepSourceSummand Q D L M sites z E A X.val j.val.val.val
    (∀ b v, coeff b v ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (q b v)).2.2 D.weights).det ≠ 0) →
    Summable (fun u : I × O => ‖row u.1 u.2‖) →
    Summable (fun u : B × ((V → Γ) × (Fin n → Γ)) => ‖term u.1 u.2‖) ∧
    (∑' j : I, ∑' X : O, phase ((hmsosSampledUVPhysicalOutputFibre T out hout).symm X) * row j X) =
      ∑ b : B, ∑' d, term b d := by
  intro Γ V I O B q coeff lift embedded phase S term row hdet hs
  let outputEquiv : (Fin n → Γ) ≃ O := hmsosSampledUVPhysicalOutputFibre T out hout
  have houtput (d : Fin n → Γ) : (outputEquiv d).val = S d := by
    change (Finset.univ.image (fun j => ((out j).1 + (d j).val, (out j).2))).image
      torusFirstStepImageOutputOccurrence = _
    rw [Finset.image_image]
    rfl
  let phaseAt (X : Finset FieldOccurrence) :=
    if h : FirstTreePhysicalSupport X ∧ X.card = n ∧
      X.image (quotientHex Γ ∘ hmsosSampledUVOutputVertex) =
        Finset.univ.image (quotientHex Γ ∘ out)
    then phase (outputEquiv.symm ⟨X, h⟩) else 0
  have hphase (X : O) : phaseAt X.val = phase (outputEquiv.symm X) :=
    dite_eq_left X.property
  let f j X := phaseAt X * hmsosMovingFirstStepSourceSummand Q D L M sites z E A X j
  have hn (u : I × O) : ‖f u.1.val.val.val u.2.val‖ = ‖row u.1 u.2‖ := by
    simp only [f, hphase, norm_mul, phase, hmsosSampledUVAbsoluteOutputPhase_norm, one_mul, row]
  obtain ⟨habs, hsum⟩ := hmsosSampledUVRegularJointFibre_tsum hT E a i p hi hproj hsmall
    out hout f (hs.congr fun u => (hn u).symm)
  have hterm (b : B) (u : (V → Γ) × (Fin n → Γ)) :
      (if h : (∀ v, hmsosSampledUVFiniteInputEligible E ((lift u.1 v).combined (b.val v))) ∧
        embedded u.1 then
        f ⟨i.val.1, fun v => hmsosSampledUVFiniteInput E ((lift u.1 v).combined (b.val v)) (h.1 v)⟩
          (S u.2) else 0) = term b u := by
    by_cases hemb : embedded u.1
    · rw [show term b u = _ from ite_eq_left hemb]
      by_cases h : ∀ v, hmsosSampledUVFiniteInputEligible E ((lift u.1 v).combined (b.val v))
      · rw [dite_eq_left ⟨h, hemb⟩]
        have hS : FirstTreePhysicalSupport (S u.2) :=
          houtput u.2 ▸ (outputEquiv u.2).property.1
        have hχ : phaseAt (S u.2) = phase u.2 := by
          rw [← houtput, hphase, outputEquiv.symm_apply_apply]
        unfold f
        rw [hχ, hmsosSampledUVRegularPlanarOutputRow_eq_lifted_selected_of_patchDet
          Q D z L M sites E A (S u.2) hS _ p b.val (fun v => (u.1 v).val)
          (fun v => sampledUVFiniteInputMap_input E _ (h v)) (hdet b)]
      · rw [dite_eq_right (fun hp => h hp.1),
          hmsosSampledUVPlanarSourceIncrement_zero_of_ineligible E A (lift u.1) b.val h,
          zero_mul, mul_zero]
    · rw [dite_eq_right (fun hp => hemb hp.2)]
      exact (ite_eq_right hemb).symm
  refine ⟨habs.congr (fun u => congrArg norm (hterm u.1 u.2)), ?_⟩
  refine (Eq.trans ?_ (Eq.trans hsum ?_))
  · apply tsum_congr
    intro j
    apply tsum_congr
    intro X
    exact congrArg (· * row j X) (hphase X).symm
  · apply Finset.sum_congr rfl
    intro b _
    exact tsum_congr (hterm b)

/-- Resetting the first output's period to zero moves a common period
from the boundary characters into the output representatives. The
signed equality holds for each colour and then for the full output
word (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVOutputGauge_reanchor
    (T : RGTorusShape) (y : Fin 3 → ℂ) {n : ℕ}
    (out : Fin n → HexVertex) (δ : Fin n → rgPeriodLattice T.basis)
    (τ : rgPeriodLattice T.basis) :
    (∏ j, torusFirstStepImageVertexPhase y (out j)) *
        ∏ j, torusFirstStepImageBoundaryCharacter T y (out j).2 (δ j - τ) =
      (∏ j, torusFirstStepImageVertexPhase y ((out j).1 + τ.val, (out j).2)) *
        ∏ j, torusFirstStepImageBoundaryCharacter T y (out j).2 (δ j) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  let w := out j
  have ha := torusFirstStepLocalGauge_add_period T y w.1 w.2 (δ j)
  have hr := torusFirstStepLocalGauge_add_period T y (w.1 + τ.val) w.2 (δ j - τ)
  have hx : w.1 + τ.val + (δ j - τ).val = w.1 + (δ j).val := by
    rw [AddSubgroup.coe_sub]
    abel
  rw [hx] at hr
  change torusFirstStepImageVertexPhase y w * _ =
    torusFirstStepImageVertexPhase y (w.1 + τ.val, w.2) * _
  unfold torusFirstStepImageVertexPhase
  rw [← ha, ← hr]
  ring

end TiltedIsing.Impl.Transfer

end
