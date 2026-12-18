-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionDatumCount
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionFixedHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionAllocation
import Mathlib.Tactic

/-! # Absolute correction histories at the original external fields -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- The counted relative colour estimate controls every individual
history series at arbitrary original external positions after a
common translation of all outgoing fields and marks. -/
theorem vacuumPlanar_correctionHistory_summable_of_countedRows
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
    ∀ (marks : Fin m → Pt) (α : Fin d.external → JetLeg) (x : Fin d.external → Pt),
      Summable (fun i => ‖correctionRetainedHistoryRow d.family g.value (K marks) α x i‖) := by
  intro s g pin K history hHistory marks α x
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
  exact vacuumPlanarCorrectionDatum_histories_summable_of_translate_and_rootedMass d.family
    g.value K g.translate hK κ hs pin marks α x hSum

/-- Calculate the actual masked original-child history sum using the
absolute outer inputs and the counted selected chart. The two marked
slots can be allocated either to one child or to different children. -/
theorem vacuumPlanar_correctionHistory_summable_of_outerBudgets
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (u : SourceWord) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (owner : Fin u.length → Fin (r+1)) (α : Fin d.external → JetLeg)
    (x : Fin d.external → Pt) :
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    Summable (fun i => ‖correctionRetainedHistoryRow d.family g.value
      (sourceRGRawMaskedInput d.family d.mask (fun j => U (subword u owner j))) α x i‖) := by
  intro g U
  let m := u.length
  let labels (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) :=
    (Fintype.equivFin {j : Fin m // owner j = i}).symm
  let b : JetKernelOneStepColorFiber d.degree d.retained d.selection :=
    ⟨d.color,d.balanced,d.nonconstant,d.even⟩
  let d' := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d.degree d.retained d.selection b
  have hd : d' = d := by cases d; rfl
  let typ (j : Fin m) := (u.get j).2
  let off (j : Fin m) := selectedPatchFourierCoord (u.get j).1
  have h := (vacuumPlanar_correctionColorRows_allocation_mass_le_of_unsignedOuterBudgets
    O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d.degree d.retained typ labels).1
  have hrow : ∀ i, Summable (physicalUVCorrectionColorRow O V w κ d
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩ owner typ _ (labels owner) i) := by
    have hm := h owner d.selection b
    change (∀ i, Summable (physicalUVCorrectionColorRow O V w κ d'
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two d'.nonconstant⟩ owner typ _ (labels owner) i)) at hm
    rw [hd] at hm
    exact hm
  have hS := vacuumPlanar_correctionHistory_summable_of_countedRows O V w hw a₀ c ρm hρm
    (hMarked.trans_lt hB) κ d owner typ _ (labels owner) hrow off α x
  apply hS.congr
  intro i
  apply congrArg (fun K => ‖correctionRetainedHistoryRow d.family g.value K α x i‖)
  funext j a z
  let tuple (l : Fin (Fintype.card {l : Fin u.length // owner l = j})) := u.get (labels owner j l).val
  have he : (fun l => (selectedPatchFourierCoord (off (labels owner j l).val),
      typ (labels owner j l).val)) = tuple := by
    funext l
    apply Prod.ext
    · change selectedPatchFourierCoord (selectedPatchFourierCoord (u.get (labels owner j l).val).1) =
        (u.get (labels owner j l).val).1
      ext <;> simp [selectedPatchFourierCoord]
    · rfl
  change sourceRGMixedInitialChild w V (d.mask j) a z
    (fun l => (selectedPatchFourierCoord (off (labels owner j l).val),typ (labels owner j l).val)) =
      (if d.mask j a then U (subword u owner j) (d.family.words j).length a z else 0)
  rw [he]
  exact physicalUVCorrection_mixedChild_eq_subword_of_markedNorm O w V a₀ c ρm hρm
    (hMarked.trans_lt hB) (d.mask j) a z u owner j _ (labels owner j)

end TiltedIsing.Impl.RG.Packet3

