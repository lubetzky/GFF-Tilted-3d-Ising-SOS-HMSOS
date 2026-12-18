-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedNativeSelected
import Mathlib.Tactic

/-! # Corrected absolute inputs on the pre-temperature native scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- The original outer compensation and the unsigned marked input
give the relative corrected coefficient envelope used by the native
field sum. The ordinary sector leaves a fixed gap below the native degree cap. -/
theorem emittedNative_correctedSectorBudgets_of_outerCaps
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hMarked : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ Ci Cg Co x : ℝ} (hρ : 0 < ρ) (hx : 0 < x)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ (infraredScale O.shell 0) Ci Cg)
    (hpoint : ∀ u v : JetLeg × Pt, ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value u v‖ *
      jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (u.2 - v.2) ≤
      Co * (infraredScale O.shell 0) ^ (1 + (u.1.2.order + v.1.2.order)))
    (hSpatial : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hs : infraredScale O.shell 0 ≤ 1)
    (hV : V.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x)
    (hUnary : 1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5)
    (hBranch : 1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1)
    (hDegree : 2 * ρ * Real.sqrt (infraredScale O.shell 0) / min 1 c.val < 1)
    (hSmall : (Ci/Cg) * x ≤ 1/4) :
    let E : SourceWord → Raw := fun u => match u with
      | [] => V.value
      | f :: fs => firstStepOrderedSourceEndpoint w O.shell.p (f,fs)
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let s := infraredScale O.shell 0 / 2
    let A := vacuumPlanarCorrectedCoefficientEnvelope gc E
    (∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow A typ κ ρ s)) ∧
    (∑' u, correctionSectorRow A (fun i : Fin 0 => i.elim0) κ ρ s u) ≤ 38*x ∧
    (∀ (t : Pt) w n a x,
      ‖A (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖A w n a x‖) := by
  intro E gc s A
  have hF : V.FiniteAt κ ρ (infraredScale O.shell 0) := hV.trans_lt ENNReal.ofReal_lt_top
  let S := (V.normAt κ ρ (infraredScale O.shell 0)).toReal
  have hS₀ : 0 ≤ S := ENNReal.toReal_nonneg
  have hS : S ≤ x := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV).trans_eq
    (ENNReal.toReal_ofReal hx.le)
  have hlam : 0 ≤ Ci/Cg := div_nonneg G.line_pos.le G.gram_pos.le
  have hSmall' : (Ci/Cg)*S ≤ 1/4 := (mul_le_mul_of_nonneg_left hS hlam).trans hSmall
  let t := (Ci/Cg)*S/2
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have ht : t ≤ 1/8 := by unfold t; linarith
  let τ := Real.sqrt Cg / ρ
  have hτ₀ : 0 ≤ τ := by unfold τ; positivity
  have hτ : τ ≤ 1/4 := by linarith [show 0 ≤ 1 / Real.sqrt (2 : ℝ) by positivity]
  have hSelf : jetKernelOneStepSelfConstant ≤ 125 := by
    unfold jetKernelOneStepSelfConstant
    exact ciSup_le jetKernelOneStep_self_sequence_bound
  have hτ₂ := pow_le_pow_left₀ hτ₀ hτ 2
  have hC : 4 * jetKernelOneStepSelfConstant * τ^2 ≤ 125/4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSelf (by norm_num : (0 : ℝ) ≤ 4))
      (sq_nonneg τ)).trans (by nlinarith)
  have hr : 2*t/(1-t) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-t)).2
    linarith
  have hBound : 4*S + (4*jetKernelOneStepSelfConstant*τ^2*S + 2*S*t/(1-t)) ≤ 38*x := by
    have h₁ := mul_le_mul_of_nonneg_right hC hS₀
    have h₂ : 2*S*t/(1-t) ≤ S := calc
      _ = (2*t/(1-t))*S := by ring
      _ ≤ 1*S := mul_le_mul_of_nonneg_right hr hS₀
      _ = S := one_mul _
    linarith only [h₁, h₂, hS, hx]
  have hRoots {m : ℕ} (typ : Fin m → Fin 3) :=
    vacuumPlanar_correctionSectorRoots_summable_of_outerBudgets O V w hw a c σ hσ
      B hB hMarked hρ G hpoint hSpatial hs hF B hB le_rfl hUnary hBranch hDegree hSmall' typ
  have hs₀ : 0 < s := half_pos G.scale_pos
  have hSectors {m : ℕ} (typ : Fin m → Fin 3) :=
    vacuumPlanar_correctionSector_summable_of_expandedRoots gc E typ κ hρ.le hs₀ (hRoots typ)
  refine ⟨fun typ => (hSectors typ).1, ?_, ?_⟩
  · rw [(hSectors (fun i : Fin 0 => i.elim0)).2]
    exact (vacuumPlanar_ordinaryCorrectionSectorRoots_total_le_of_outerBudgets
      O V w hw a c σ hσ B hB hMarked hρ G hpoint hSpatial hs hF hUnary hBranch
        (by linarith : t < 1)).2.trans hBound
  · intro t u n jet z
    have hTrans := vacuumPlanar_absoluteOuterInput_norm_translate O V w hw a c σ hσ
      (hMarked.trans_lt hB) t
    exact congrArg norm (vacuumPlanarCorrectedCoefficientEnvelope_translate_of_input gc E t
      (fun f => (f.1 + selectedPatchFourierCoord t,f.2)) hTrans u n jet z)

end TiltedIsing.Impl.RG.Packet3

