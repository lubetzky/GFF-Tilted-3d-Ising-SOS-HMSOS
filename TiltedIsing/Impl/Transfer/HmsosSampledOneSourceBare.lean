-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareDegree
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareGlobal
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialCenteredMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialFlowState
import Mathlib.Tactic

/-! # The free initial one-source remainder at the marked edge -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The bare single-edge kernel in the coordinates centered at the
reflected black endpoint. It uses the same ordered lift and Fermi points
as the interacting initial source (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def movingFirstStepCenteredBareSource
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (p : Fin 2 → ℝ × ℝ) : SourceRGRawKernel :=
  fun n α x => coefficientRgZeroJetRaw
    (coefficientRgTorusFirstStepOrderedBulkKernel (movingFirstStepBareSingleEdge A β ξ K q L M sites E) p)
    n α (fun j => x j + (-(firstTreePlanarOccurrence E.val.1).2))

/-- The centered bare source is purely quadratic as a raw kernel.
The ordering sign kills every repeated occurrence tuple (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem movingFirstStepCenteredBareSource_eq_zero_of_ne_two
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (p : Fin 2 → ℝ × ℝ)
    (n : ℕ) (hn : n ≠ 2) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    movingFirstStepCenteredBareSource A β ξ K q L M sites E p n α x = 0 := by
  classical
  letI occurrenceDecidable : DecidableEq FieldOccurrence := LinearOrder.toDecidableEq
  unfold movingFirstStepCenteredBareSource coefficientRgZeroJetRaw
  split
  · rename_i h
    let v := initialEndpoint_originalTuple (fun i => (α i).1)
      (fun j => -(x j + (-(firstTreePlanarOccurrence E.val.1).2)))
    change initialEndpoint_orderedSupport _ v * _ = 0
    by_cases hv : Function.Injective v
    · have hcard : (Finset.univ.image v).card = n := by
        rw [Finset.card_image_of_injective _ hv, Finset.card_fin]
      have hs : (Finset.univ.image v).Nonempty :=
        ⟨v ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      rw [initialEndpoint_orderedSupport, movingFirstStepBareSingleEdge_eq_zero_of_card
        A β ξ K q L M sites E _ hs (hcard.symm ▸ hn), mul_zero, zero_mul]
    · rw [initialEndpoint_orderedSupport_repeated _ _ hv, zero_mul]
  · rfl

/-- The free source belongs to the centered remainder space at any fixed
degree weight. Its support is entirely quadratic, so increasing the
degree weight costs only its square. The bound uses the first-step
class constants and applies to every member and edge of that class
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem movingFirstStepCenteredBareSource_memLp
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (p : Fin 2 → ℝ × ℝ)
    {κ ρ s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ)
    (hκs : κ * Real.sqrt s ≤ C.externalExponent / 4) :
    let bare := movingFirstStepCenteredBareSource A β ξ K q L M sites E p
    ∃ v : SourceRGRawSourceSpace,
      (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
        bare (2 * i.1 + 2) i.2.1 i.2.2) ∧
      ‖v‖ ≤ (2 * ρ) ^ 2 * ((1 + 2 * (2 / (C.externalExponent / 4) ^ 2)) *
        (Real.exp (2 * C.externalExponent) * (2 * Real.exp C.externalExponent * C.externalMass) ^ 2)) := by
  intro bare
  obtain ⟨v, hv, hbound⟩ := movingFirstStepBareSingleEdge_memLp A β ξ K q L M sites E p
    hs hs₁ hκ (ρ := 1 / 2) (by norm_num) le_rfl hκs
  have hv' (i : SourceRGRawSourceIndex) :
      v i = (sourceRGRawAnchoredRemainderWeight 0 κ (1 / 2) s i : ℂ) *
        bare (2 * i.1 + 2) i.2.1 i.2.2 := hv i
  let scale := (2 * ρ) ^ 2
  refine ⟨(scale : ℂ) • v, ?_, ?_⟩
  · intro i
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hv']
    by_cases hn : i.1 = 0
    · have hw : scale * sourceRGRawAnchoredRemainderWeight 0 κ (1 / 2) s i =
          sourceRGRawAnchoredRemainderWeight 0 κ ρ s i := by
        simp only [scale, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
          sourceRGRawSourceWeight, hn, zero_add]
        ring
      rw [← mul_assoc, ← Complex.ofReal_mul, hw]
    · have hz : bare (2 * i.1 + 2) i.2.1 i.2.2 = 0 :=
        movingFirstStepCenteredBareSource_eq_zero_of_ne_two _ _ _ _ _ _ _ _ _ _
          _ (by omega) _ _
      simp only [hz, mul_zero]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

/-- At a given weighted norm, combine the quadratic free state with the
centered ultraviolet derivative defect of the very same marked edge.
The conclusion uses the actual recorded rate scale instead of the
auxiliary ultraviolet rate (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceCenteredInitialStates_of_defect
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hβeq : O.beta = β) {κ ρ rate B : ℝ}
    (hrate : O.movingExponent ≤ rate) (hB : 0 ≤ B)
    (hs : infraredScale D.shell 0 ≤ 1) (hκ : 0 ≤ κ)
    (hκs : κ * Real.sqrt (infraredScale D.shell 0) ≤ C.externalExponent / 4)
    (defect : SourceRGRawSourceSpace) :
    let w := movingFirstStepBulkKernel Q K L M sites q
    let bare := movingFirstStepCenteredBareSource A β ξ K q L M sites E D.shell.p
    let e := E.toFirstSourceEdge
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    let weight (i : SourceRGRawSourceIndex) :=
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell 0) i : ℂ)
    (∀ i, defect i = weight i *
      (deriv (fun t => coefficientRgFirstStepCenteredSourceField w D.shell.p e t
        (2 * i.1 + 2) i.2.1 i.2.2) 0 - bare (2 * i.1 + 2) i.2.1 i.2.2)) →
    ‖defect‖ ≤ B * Real.exp (-rate * Real.rpow β (2 / 5 : ℝ)) →
    ∃ state free : SourceRGRawSourceSpace,
      (∀ i, free i = weight i * bare (2 * i.1 + 2) i.2.1 i.2.2) ∧
      ‖free‖ ≤ (2 * ρ) ^ 2 * ((1 + 2 * (2 / (C.externalExponent / 4) ^ 2)) *
        (Real.exp (2 * C.externalExponent) * (2 * Real.exp C.externalExponent * C.externalMass) ^ 2)) ∧
      (∀ i, state i = weight i *
        sourceRGRawOneSource (F := {e}) (sourceRGSourceFieldDifference D O.normalizedShells
          O.prescribedHistory O.initialInteraction (coefficientRgFirstStepSourceField w D.shell.p) 0)
          (fun _ => 1) (2 * i.1 + 2) i.2.1 (fun j => i.2.2 j + u)) ∧
      state - free = defect ∧ ‖state - free‖ ≤ (B / O.movingConstant) * O.dBeta := by
  intro w bare e u weight hdefect hbound
  obtain ⟨free, hfree, hfreeNorm⟩ := movingFirstStepCenteredBareSource_memLp
    A β ξ K q L M sites E D.shell.p (div_pos D.shell.dStar.property (by positivity)) hs hκ hκs
    (ρ := ρ)
  have h₀ : O.beta ≥ 0 := hβeq.symm ▸ (A.beta_positive β hβ).le
  have he := congrArg Prod.fst E.toFirstSourceEdge_projects
  change blackVertex e.1 = E.val.1 at he
  have hu : -(firstTreePlanarOccurrence E.val.1).2 = u := by
    change -(firstTreePlanarOccurrence E.val.1).2 =
      -(firstTreePlanarOccurrence (blackVertex e.1)).2
    rw [he]
  have hb (i : SourceRGRawSourceIndex) :
      bare (2 * i.1 + 2) i.2.1 i.2.2 =
        coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
          (movingFirstStepBareSingleEdge A β ξ K q L M sites E) D.shell.p)
          (2 * i.1 + 2) i.2.1 (fun j => i.2.2 j + u) := by
    simp only [bare, movingFirstStepCenteredBareSource, hu]
  obtain ⟨state, hstate, hsub, hnorm⟩ :=
    coefficientRgInitialFlowState_of_endpointDefect O w e
      (movingFirstStepBareSingleEdge A β ξ K q L M sites E) κ ρ h₀ hrate hB
      (fun i => (hfree i).trans (congrArg (fun z => weight i * z) (hb i)))
      (fun i => by simpa only [hb i] using hdefect i) (hβeq.symm ▸ hbound)
  exact ⟨state, free, hfree, hfreeNorm, hstate, hsub, hnorm⟩

/-- Recenter a localized position pairing at the marked source. Moving
the origin in the subtraction gives a contact correction equal to the
zero-momentum readout times the difference of the two contact tests
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawLocalizedPairing_recenter {n : ℕ}
    (K ψ : (Fin n → ℤ × ℤ) → ℂ) (v : Fin n → ℤ × ℤ)
    (hK : Summable fun x => K (x + v))
    (hcenter : Summable fun x => K (x + v) * (ψ (x + v) - ψ v)) :
    (∑' x, K x * (ψ x - ψ 0)) =
      (∑' x, K (x + v) * (ψ (x + v) - ψ v)) + (∑' x, K x) * (ψ v - ψ 0) := by
  calc
    _ = ∑' x, K (x + v) * (ψ (x + v) - ψ 0) :=
      ((Equiv.addRight v).tsum_eq (fun x => K x * (ψ x - ψ 0))).symm
    _ = (∑' x, K (x + v) * (ψ (x + v) - ψ v)) +
        ∑' x, K (x + v) * (ψ v - ψ 0) := by
      rw [← hcenter.tsum_add (hK.mul_right _)]
      apply tsum_congr
      intro x
      ring
    _ = _ := by
      have hshift : (∑' x, K (x + v)) = ∑' x, K x := (Equiv.addRight v).tsum_eq K
      rw [tsum_mul_right, hshift]

end TiltedIsing.Impl.RG
