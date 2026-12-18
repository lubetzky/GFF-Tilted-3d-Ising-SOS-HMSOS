-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldPinnedPlacement
public import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingTuple
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTranslation
import TiltedIsing.Impl.RG.JetKernelOneStepWickAnchor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RequestTransportComp

/-! # Moving a matching's common pin on the reciprocal set -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Move the common pin between two actual field occurrences. Every
source follows the same translation as the field word. -/
@[expose] def routeBFieldMatchingRepinEquiv {N m : ℕ} (i j : Fin N) :
    ({z : Fin N → JetLeg × Pt // (z i).2 = 0} × (Fin m → CoefficientRgEdge)) ≃
    ({z : Fin N → JetLeg × Pt // (z j).2 = 0} × (Fin m → CoefficientRgEdge)) where
  toFun z := (jetWickRepinEquiv i j z.1, fun l => item5TranslateSource (-(z.1.val j).2) (z.2 l))
  invFun z := ((jetWickRepinEquiv i j).symm z.1, fun l => item5TranslateSource (-(z.1.val i).2) (z.2 l))
  left_inv z := by
    refine Prod.ext ((jetWickRepinEquiv i j).symm_apply_apply z.1) (funext fun l => ?_)
    change item5TranslateSource (-((z.1.val i).2 - (z.1.val j).2))
      (item5TranslateSource (-(z.1.val j).2) (z.2 l)) = _
    rw [z.1.property, zero_sub, neg_neg, item5TranslateSource_add, neg_add_cancel]
    simp only [item5TranslateSource, add_zero, item5SourceAt_reconstruct]
  right_inv z := by
    refine Prod.ext ((jetWickRepinEquiv i j).apply_symm_apply z.1) (funext fun l => ?_)
    change item5TranslateSource (-((z.1.val j).2 - (z.1.val i).2))
      (item5TranslateSource (-(z.1.val i).2) (z.2 l)) = _
    rw [z.1.property, zero_sub, neg_neg, item5TranslateSource_add, neg_add_cancel]
    simp only [item5TranslateSource, add_zero, item5SourceAt_reconstruct]

/-- A common translation of a tested lattice row contributes its full
reciprocal character. This cancels the Fermi phase even when the
receiving pin is a different slot from the first slot of its child. -/
theorem routeB_fieldMatchingPhase_translate_of_reciprocal {f m : ℕ}
    (F : ℝ × ℝ) (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (x : Fin f → Pt) (y : Fin m → Pt) (a : Pt)
    (hRec : InfraredReciprocalMomentum (F + jetQuasiMomentum α u + ∑ l, η l)) :
    renormalizedLatticeCharacter F a *
      (jetSymbolPhase α u (fun i => x i + a) *
        ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (y l + a))) =
      jetSymbolPhase α u x * ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (y l)) := by
  simp only [jetSymbolPhase_translate, add_comm (y _) a, rgIntegerDisplacement_add']
  rw [o4WardSamplingPhase_prod_translate]
  change renormalizedLatticeCharacter F a *
    (jetSymbolPhase α u x * renormalizedLatticeCharacter (jetQuasiMomentum α u) a *
      (renormalizedLatticeCharacter (∑ l, η l) a * _)) = _
  calc
    _ = renormalizedLatticeCharacter (F + jetQuasiMomentum α u + ∑ l, η l) a *
        (jetSymbolPhase α u x * ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (y l))) := by
      rw [renormalizedLatticeCharacter_add_momentum, renormalizedLatticeCharacter_add_momentum]
      ring
    _ = _ := by rw [renormalizedLatticeCharacter_eq_one_of_reciprocal hRec, one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
