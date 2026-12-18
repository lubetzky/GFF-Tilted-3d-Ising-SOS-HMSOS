-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOrdinaryCorrectionProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedNative
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionOrderedHistory
import Mathlib.Tactic

/-! # The joint expanded vacuum estimate from absolute outer budgets -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal NNReal

/-- Translation of the whole absolute outer input, including the
compensated ordinary child and the source slots. -/
theorem vacuumPlanar_absoluteOuterInput_norm_translate
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (hMarked : firstBulkSourceMarkedNorm w a c ρm < ⊤)
    (t : Pt) (e : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (z : Fin n → Pt) :
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    ‖U (e.map (fun a => (a.1+selectedPatchFourierCoord t,a.2))) n α (fun i => z i+t)‖ =
      ‖U e n α z‖ := by
  intro U
  let f (a : CoefficientRgEdge) : CoefficientRgEdge := (a.1+selectedPatchFourierCoord t,a.2)
  have h := vacuumPlanar_mixedInitialChild_norm_translate_of_unsignedSupport
    O V w hw a c ρm hρm hMarked (fun _ => True) α z e.get t
  rw [mixedInitialChild_eq_orderedWord w V (fun _ => True) α (fun i => z i+t)
      (fun i => f (e.get i)) (e.map f) (List.ofFn_getElem_eq_map e f),
    mixedInitialChild_eq_orderedWord w V (fun _ => True) α z e.get e (List.ofFn_get e)] at h
  simp only [ite_true] at h
  change ‖U (e.map f) n α (fun i => z i+t)‖ = ‖U e n α z‖
  exact h

/-- The ordinary smallness reserve is expressed in terms of the
incoming absolute norm and the two shell constants. All original
correction histories and the two-mark contacts remain in the
joint limit envelope on the native row carrier. -/
theorem vacuumPlanar_expandedCorrection_nativeMass_of_outerBudgets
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
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤) (hmax : B ≤ Bmax)
    {Cint' Cgram' Cpoint' H lo : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
    (g : JetKernelOneStepPairingData O.shell.p)
    (Gn : JetKernelTreeShellControl g κ (infraredScale O.shell 0 / 2) Cint' Cgram')
    (hpointn : ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ
      (infraredScale O.shell 0 / 2) (a.2-b.2) ≤
        Cpoint' * (infraredScale O.shell 0 / 2) ^ (1+(a.1.2.order+b.1.2.order)))
    (hp : 0 ≤ Cpoint') (hρg : 8 * Real.sqrt Cgram' ≤ ρ)
    (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H)
    (hsize : lo ≤ (T.scale : ℝ) * (infraredScale O.shell 0 / 2)) (e : CoefficientRgEdge) :
    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let S := (V.normAt κ ρ s).toReal
    let ratio := Cint/Cgram
    let t := ratio*S/2
    let x := 4*S + (4*jetKernelOneStepSelfConstant*τ^2*S + 2*S*t/(1-t))
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 →
    2 * ρ * Real.sqrt s / min 1 c.val < 1 →
    ratio * S ≤ 1/4 →
    2 * max (Cpoint'/Cgram') (Cint'/Cgram') * x < 1 →
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let Γ := torusFirstStepModePeriodLattice T
    let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ e γ).val]
    (∀ u, u.length ≤ 2 → ∀ n α z, Summable (vacuumPlanarCorrectionRootEnvelope gc U u (n+2) α z)) ∧
    Summable (fun j : Γ × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow g (vacuumPlanarCorrectedCoefficientEnvelope gc U) (word j.1) j.2‖) := by
  intro s a τ S ratio t x ha haτ hDegree hsmall hNative gc U Γ word
  have hRatio : 0 ≤ 2 * max (Cpoint'/Cgram') (Cint'/Cgram') :=
    mul_nonneg (by norm_num) ((div_nonneg Gn.line_pos.le Gn.gram_pos.le).trans (le_max_right _ _))
  let q := 2 * max (Cpoint'/Cgram') (Cint'/Cgram')
  let y := x + (1-q*x)/(2*(q+1))
  have hy : x < y := by
    apply lt_add_of_pos_right
    exact div_pos (sub_pos.mpr hNative) (by unfold q at *; positivity)
  have hqy : q*y < 1 := by
    have hpos : 0 < 2*(q+1) := by change 0 ≤ q at hRatio; positivity
    unfold y
    rw [mul_add]
    apply (lt_sub_iff_add_lt').mp
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    have hdiff : 0 < 1-q*x := sub_pos.mpr hNative
    have hq : q < 2*(q+1) := by change 0 ≤ q at hRatio; linarith
    rw [mul_comm (1-q*x)]
    exact mul_lt_mul_of_pos_right hq hdiff
  have ht : t < 1 := by
    change ratio * S / 2 < 1
    linarith
  have hb := (vacuumPlanar_ordinaryCorrectionSectorRoots_total_le_of_outerBudgets
    O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU ha haτ ht).2
  have hRoots {m : ℕ} (typ : Fin m → Fin 3) :
      Summable (fun u : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot =>
        vacuumPlanarCorrectionSectorRoot gc U typ κ ρ (s/2) u.1 u.2) :=
    vacuumPlanar_correctionSectorRoots_summable_of_outerBudgets
    O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU Bmax hBmax hmax
    ha haτ hDegree hsmall typ
  exact vacuumPlanar_expandedCorrection_nativeMass_of_relativeRoots gc g U hκ hH hlo Gn
    hpointn hp hρ hρg (x := y) hqy T hshape hsize e
    (vacuumPlanar_absoluteOuterInput_norm_translate O V w hw a₀ c ρm hρm (hMarked.trans_lt hB))
    (fun _ typ => hRoots typ) (hb.trans_lt hy)

end TiltedIsing.Impl.RG.Packet3

