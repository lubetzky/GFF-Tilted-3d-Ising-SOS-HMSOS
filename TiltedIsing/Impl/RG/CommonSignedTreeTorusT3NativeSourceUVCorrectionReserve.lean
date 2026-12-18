-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionWordBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SectorTransfer
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterTranslation
import Mathlib.Tactic

/-! # The shared correction reserve for the signed finite sections and the bulk word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- The same absolute compensated input pays the finite-section mass for
every labelled subword, including the empty one, and the signed bulk
correction at every positive source order. -/
theorem physicalT3_nativeUV_correctionReserve_of_outerCaps
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a c : {u : ℝ // 0 < u}) (σ : NNReal) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hMarked : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ Ci Cg Cp x H lo : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hCp : 0 ≤ Cp)
    (hρg : 8 * Real.sqrt Cg ≤ ρ)
    (hSmall : 2 * max (Cp/Cg) (Ci/Cg) * x < 1)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hSpatial : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hV : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (hGap : (V.normAt κ ρ (infraredScale O.shell 0)).toReal < x)
    (hd : 2 * ρ * Real.sqrt (infraredScale O.shell 0) / min 1 c.val < 1)
    (hH : 0 < H) (hlo : 0 < lo) :
    let s := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let E : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    ∀ (_G : JetKernelTreeShellControl g κ s Ci Cg),
      (∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2-b.2) ≤
        Cp * s^(1+(a.1.2.order+b.1.2.order))) →
      ∃ C > (0 : ℝ), ∀ (T : RGTorusShape) (U : SourceWord → Raw),
      (∀ w n a z, ‖U w n a z‖ ≤ ‖E w n a z‖) →
      (∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
        ‖connectedScalar g U (List.ofFn e)‖ ≤ C^m) ∧
      (rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * s →
        ∀ (V : Finset Pt) (e : SourceWord),
          Summable (fun i => ‖bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) e i‖)) := by
  intro s g E G hPoint
  have hτ : Real.sqrt Cg / ρ ≤ 1/8 := (div_le_iff₀ hρ).mpr (by linarith)
  have hx : 0 ≤ x := ENNReal.toReal_nonneg.trans hGap.le
  have hSmall' : 2*(Ci/Cg)*x < 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hx).trans_lt hSmall
  obtain ⟨A,L,hA,hL,hMass⟩ := physicalT3_nativeUV_correctionEnvelope_of_outerCaps
    O V w hw a c σ hσ B hB hMarked hκ.le hρ hCi hCg hτ hSmall' hs₁ hSpatial hV hGap hd
    (SourceMergerRowBounds.ofRescaled G hPoint)
  refine ⟨max 1 A * L, mul_pos (lt_of_lt_of_le one_pos (le_max_left 1 A)) hL, ?_⟩
  intro T U hDom
  refine ⟨?_, ?_⟩
  · intro m hm e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    refine (physicalT3_nativeUV_connectedScalar_le_of_correctionEnvelope hMass hDom T e).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ((le_max_right 1 A).trans ?_) (pow_nonneg hL.le _)
    simpa only [pow_one] using pow_le_pow_right₀ (le_max_left 1 A) (show 1 ≤ j+1 by omega)
  · intro hShape hSize sectionSites e
    have hOrd : (∑' z, correctionSectorRow E (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) < x :=
      (physicalT2_ordinarySector_of_normAt V κ hρ.le G.scale_pos hV).2.trans_lt hGap
    exact physicalT3_nativeUV_correctionSubwordMass_of_rawSectors g U E sectionSites hκ hH hlo G
      hPoint hCp hρ hρg
      (fun e t n labels z =>
        vacuumPlanar_absoluteOuterInput_norm_translate O V w hw a c σ hσ
          (hMarked.trans_lt hB) t e n labels z)
      (fun _ typ => allWord_outerSector_summable_of_outerCaps O V w a c σ hσ B hB hMarked
        hκ.le hρ hs₁ hSpatial hV hd typ)
      hOrd hSmall hDom hMass T hShape hSize e

end TiltedIsing.Impl.RG.Packet3
