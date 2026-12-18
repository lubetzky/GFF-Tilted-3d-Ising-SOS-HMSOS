-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionDatumMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRelativeHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRelativeCount
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedReanchor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionOrderedHistory
import Mathlib.Tactic

/-! # The actual relative mass of a retained physical correction datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- Every counted history contributes absolutely to the expanded
colour envelope, for all retained permutations. Reanchoring follows
the original outgoing occurrence and translates all source offsets. -/
theorem vacuumPlanar_colorEnvelope_relativeMass_of_countedRows
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm < ⊤)
    (κ : ℝ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (owner : Fin m → Fin (r+1)) (typ : Fin m → Fin 3) (count : Fin (r+1) → ℕ)
    (labels : ∀ i, Fin (count i) ≃ {j : Fin m // owner j = i}) :
    let s := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let pin : Fin d.external := ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
    let K (z : Fin m → Pt) (i : Fin (r+1)) (α : Fin (d.family.words i).length → JetLeg)
        (x : Fin (d.family.words i).length → Pt) :=
      sourceRGMixedInitialChild w V (d.mask i) α x
        (fun j => (selectedPatchFourierCoord (z (labels i j).val), typ (labels i j).val))
    let history := physicalUVCorrectionColorRow O V w κ d pin owner typ count labels
    (∀ h, Summable (history h)) →
    let row (z : CorrectionRetainedWord pin m) :=
      (s^2)^r * (correctionRetainedWordWeight κ s z *
        vacuumPlanarCorrectionDatumEnvelope d.family g.value (K z.2)
          (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val))
    Summable row ∧ (∑' z, row z) ≤ ∑ h, ∑' v, history h v := by
  intro s g pin K history hHistory row
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  let J := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let mass := correctionRootedHistoryMass d.family g.value K κ s pin
  let a := (s ^ 2) ^ r
  have ha : 0 < a := by unfold a; positivity
  have hMass (u : CorrectionRootedHistories d.family pin m) : a * mass u = history u.2 u.1 := by
    have h := correctionRootedHistoryMass_complete d.family g.value K κ s pin u
    dsimp only at h
    rw [show mass u = _ from h]
    unfold history physicalUVCorrectionColorRow
    change _ = _
    simp only [s, g, K, a, Function.comp_def]
    simp only [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ infraredScale O.shell 0 from hs.le)]
    let z := u.1.1.val
    let out := z ∘ sourceRetainedBlock d.pairs d.external
    let W := Real.exp (κ * Real.sqrt (s * Metric.diam
      (Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ out) ∪
        Set.range (rgIntegerDisplacement ∘ u.1.2))))
    let D := ‖jetKernelOneStepDatumNormalization d.family‖
    let P := ‖jetKernelOneStepInputProduct d.family (K u.1.2) z‖
    let H := ‖renormalizedVertexBBFChannel d.family
      (jetKernelOneStepCovariance g.value (fun k => z (Fin.castAdd d.external k)))
      u.2.1.val u.2.2.val‖
    let X := s ^ jetWordOrder (Prod.fst ∘ out)
    let F := (d.external.factorial : ℝ)
    change a * (X * W / F * (D * (P * H))) = a * W * (D * (X * (P * H)) / F)
    ring
  have hSumScaled : Summable (fun u => a * mass u) := by
    have h : Summable (fun u : J × CorrectionCompleteWord d.pairs pin m => history u.1 u.2) :=
      (summable_prod_of_nonneg (fun u => by
        dsimp only [history, physicalUVCorrectionColorRow]
        positivity)).mpr ⟨hHistory, Summable.of_finite⟩
    exact ((Equiv.prodComm _ _).summable_iff.mpr h).congr fun u => (hMass u).symm
  have hSum : Summable mass := (summable_mul_left_iff ha.ne').mp hSumScaled
  have hK (t : Pt) (marks : Fin m → Pt) (i : Fin (r+1)) (α) (x) :
      ‖K (fun j => marks j + t) i α (fun j => x j + t)‖ = ‖K marks i α x‖ := by
    have hadd (u : Pt) : selectedPatchFourierCoord (u+t) =
        selectedPatchFourierCoord u + selectedPatchFourierCoord t := by
      ext <;> simp [selectedPatchFourierCoord, add_comm]
    simpa only [K, hadd] using vacuumPlanar_mixedInitialChild_norm_translate_of_unsignedSupport
      O V w hw a₀ c ρm hρm hMarked (d.mask i) α x
      (fun j => (selectedPatchFourierCoord (marks (labels i j).val), typ (labels i j).val)) t
  have hcap (pin' : Fin d.external) :
      Summable (correctionRootedHistoryMass d.family g.value K κ s pin') ∧
        (∑' v, correctionRootedHistoryMass d.family g.value K κ s pin' v) ≤ ∑' v, mass v := by
    let e : CorrectionRootedHistories d.family pin m ≃ CorrectionRootedHistories d.family pin' m :=
      Equiv.prodCongr (sourceRGReanchorFieldOffsets
        (sourceRetainedBlock d.pairs d.external pin) (sourceRetainedBlock d.pairs d.external pin'))
        (Equiv.refl _)
    have he : correctionRootedHistoryMass d.family g.value K κ s pin' ∘ e = mass :=
      funext (correctionRootedHistoryMass_reanchor d.family g.value K g.translate hK κ s pin pin')
    refine ⟨e.summable_iff.mp ?_,?_⟩
    · rwa [he]
    · rw [← e.tsum_eq, ← show (fun v =>
        correctionRootedHistoryMass d.family g.value K κ s pin' (e v)) = mass from he]
  have h := vacuumPlanarCorrectionDatumEnvelope_mass_le_of_rootedHistories d.family
    g.value K κ hs pin (∑' v, mass v) hcap
  refine ⟨h.1.mul_left a, ?_⟩
  change (∑' z, a * _) ≤ _
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left h.2 ha.le).trans_eq ?_
  rw [← tsum_mul_left]
  calc
    _ = ∑' u : CorrectionRootedHistories d.family pin m, history u.2 u.1 :=
      tsum_congr hMass
    _ = ∑' u : J × CorrectionCompleteWord d.pairs pin m, history u.1 u.2 :=
      (Equiv.prodComm (CorrectionCompleteWord d.pairs pin m) J).tsum_eq
        (fun u : J × CorrectionCompleteWord d.pairs pin m => history u.1 u.2)
    _ = _ := by
      rw [Summable.tsum_prod, tsum_fintype]
      have H : Summable (fun u : CorrectionRootedHistories d.family pin m => history u.2 u.1) :=
        hSumScaled.congr hMass
      exact (Equiv.prodComm _ _).summable_iff.mp H

private theorem vacuumPlanar_allocatedEnvelope_eq_counted
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ) (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (e : SourceWord)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun u => match u with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let K (owner : Fin e.length → Fin (r+1)) (i : Fin (r+1))
        (a : Fin (d.family.words i).length → JetLeg) (z : Fin (d.family.words i).length → Pt) :=
      sourceRGMixedInitialChild w V (d.mask i) a z
        (fun j => e.get ((Fintype.equivFin {j : Fin e.length // owner j = i}).symm j).val)
    vacuumPlanarAllocatedCorrectionEnvelope g d U e d.external α x =
      ((r+1).factorial : ℝ)⁻¹ * ∑ owner, sourceAllocationFactor owner *
        vacuumPlanarCorrectionDatumEnvelope d.family g.value (K owner) α x := by
  intro g U K
  unfold vacuumPlanarAllocatedCorrectionEnvelope
  rw [norm_inv, Complex.norm_natCast, Finset.mul_sum]
  apply congrArg (((r+1).factorial : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro owner _
  let W (i : Fin (r+1)) := U (subword e owner i)
  have hK : sourceRGRawMaskedInput d.family d.mask W = K owner := by
    funext i a z
    exact (physicalUVCorrection_mixedChild_eq_subword_of_markedNorm O w V _ _ ρ hρ hw
      (d.mask i) a z e owner i _ (Fintype.equivFin _).symm).symm
  have hself (F : (Fin d.external → JetLeg) → (Fin d.external → Pt) → ℂ) :
      sourceRGRawSector F d.external α x = F α x := by
    unfold sourceRGRawSector
    rw [dite_eq_left (rfl : d.external = d.external)]
  have hC : vacuumPlanarCorrectionColorEnvelope g d W d.external α x =
      (vacuumPlanarCorrectionDatumEnvelope d.family g.value (K owner) α x : ℂ) := by
    let F (a : Fin d.external → JetLeg) (z : Fin d.external → Pt) : ℂ :=
      vacuumPlanarCorrectionDatumEnvelope d.family g.value (sourceRGRawMaskedInput d.family d.mask W) a z
    refine (hself F).trans ?_
    unfold F
    rw [hK]
  change ‖(e.length.factorial : ℂ)⁻¹‖ * (‖∏ i, ((subword e owner i).length.factorial : ℂ)‖ *
    ‖vacuumPlanarCorrectionColorEnvelope g d W d.external α x‖) = _
  have hfactor := congrArg norm (sourceAllocationFactor_eq_subword e owner)
  rw [Complex.norm_real, Real.norm_of_nonneg (sourceAllocationFactor_le_one owner).1, norm_mul] at hfactor
  have hnonneg : 0 ≤ vacuumPlanarCorrectionDatumEnvelope d.family g.value (K owner) α x := by
    unfold vacuumPlanarCorrectionDatumEnvelope
    exact tsum_nonneg fun _ => norm_nonneg _
  rw [hC, Complex.norm_real, Real.norm_of_nonneg hnonneg, ← mul_assoc, ← hfactor]

/-- On a concrete labelled offset tuple, the expanded allocation is a
positive sum of the masks and histories used by the retained-profile count. -/
theorem vacuumPlanar_allocatedEnvelope_ofFn_eq_counted
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ) (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (e : Fin m → CoefficientRgEdge)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun u => match u with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let K (owner : Fin m → Fin (r+1)) (i : Fin (r+1))
        (a : Fin (d.family.words i).length → JetLeg) (z : Fin (d.family.words i).length → Pt) :=
      sourceRGMixedInitialChild w V (d.mask i) a z
        (fun j => e ((Fintype.equivFin {j : Fin m // owner j = i}).symm j).val)
    vacuumPlanarAllocatedCorrectionEnvelope g d U (List.ofFn e) d.external α x =
      ((r+1).factorial : ℝ)⁻¹ * ∑ owner, sourceAllocationFactor owner *
        vacuumPlanarCorrectionDatumEnvelope d.family g.value (K owner) α x := by
  generalize he : List.ofFn e = word
  have hm : m = word.length := by simpa only [List.length_ofFn] using congrArg List.length he
  subst m
  have h : e = word.get := List.ofFn_inj.mp (he.trans (List.ofFn_get word).symm)
  subst e
  exact vacuumPlanar_allocatedEnvelope_eq_counted O V w a c ρ hρ hw d word α x

end TiltedIsing.Impl.RG.Packet3

