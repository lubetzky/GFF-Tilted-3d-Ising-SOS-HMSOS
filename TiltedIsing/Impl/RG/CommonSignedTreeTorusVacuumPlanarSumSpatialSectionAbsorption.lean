-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionDenominator
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberInverses
import Mathlib.Tactic

/-! # Use the selected spatial reserves on the full jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Matrix

/-- At either cutoff the actual finite section denominator is nonzero under
the selected reserves. The full absorbed zero-jet entries are exactly the
reduced resolvent entries, with cross-flavour entries zero. -/
theorem vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves P O M) (j : Fin 2)
    (hInt : ∀ (f : Fin 2) (a : Option (Fin 2)),
      MeasureTheory.Integrable (fun q => jetLegMultiplier (jetWhiteLabel f)
        (a.elim JetMultiIndex.zero JetMultiIndex.unit) q * vacuumPlanarSectionDiagonal O j f q)
        (MeasureTheory.volume.prod MeasureTheory.volume))
    {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) :
    let C := vacuumPlanarSectionDiagonal O j
    let G : Matrix (Fin m) (Fin m) ℂ := fun b w =>
      (sourceRGShellPairing O C).value ((ix b).1,(ix b).2.val) ((ix w).1,(ix w).2.val)
    let A := 1 + (vacuumPlanarSpatial_windowCompensator P V ix).transpose * G
    let K := G * A⁻¹
    let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1)
    let w (x : V × Fin 2) := ix.symm ((jetWhiteLabel x.2,JetMultiIndex.zero),x.1)
    let f (a : Fin 2) (x : Pt) := shellInverseFourierInterpolation
      (fun q => C a q * vacuumPlanarSectionJet P a q) (rgIntegerDisplacement x)
    let c (a : Fin 2) (x : Pt) := shellInverseFourierInterpolation (C a) (rgIntegerDisplacement x)
    A.det ≠ 0 ∧ ∀ (x y : V × Fin 2),
      K (b x) (w y) = if x.2 = y.2 then
        ((1 + Matrix.of (fun z z' : V => f y.2 (z.val-z'.val)))⁻¹ *ᵥ
          (fun z : V => c y.2 (z.val-y.1.val))) x.1
      else 0 := by
  classical
  intro C G A K b w f c
  have hCol (x y : V) (u v : Fin 2) (a : JetMultiIndex) (h : u ≠ v) :
      G (ix.symm ((jetBlackLabel u,JetMultiIndex.zero),x))
        (ix.symm ((jetWhiteLabel v,a),y)) = 0 := by
    have hb (u : Fin 2) : infraredLabelFlavor (jetBlackLabel u) = u := by fin_cases u <;> decide
    have hw (v : Fin 2) : infraredLabelFlavor (jetWhiteLabel v) = v := by fin_cases v <;> decide
    simp only [G, Equiv.apply_symm_apply, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, hb, hw, h, and_false, ite_false]
  have hc (u : Fin 2) (x y : V) :
      G (b (x,u)) (w (y,u)) = c u (x.val-y.val) := by
    simp only [G, b, w, Equiv.apply_symm_apply]
    rw [show (sourceRGShellPairing O C).value ((jetBlackLabel u,JetMultiIndex.zero),x.val)
        ((jetWhiteLabel u,JetMultiIndex.zero),y.val) =
        (sourceRGShellPairing O C).value ((jetBlackLabel u,JetMultiIndex.zero),x.val-y.val)
        ((jetWhiteLabel u,JetMultiIndex.zero),0) from by
          simpa only [sub_add_cancel, zero_add] using
            (sourceRGShellPairing O C).translate y.val
              ((jetBlackLabel u,JetMultiIndex.zero),x.val-y.val) ((jetWhiteLabel u,JetMultiIndex.zero),0)]
    simpa only [jetLegMultiplier_zero, one_mul] using
      (vacuumPlanarSpatial_line_eq_inverse O C u JetMultiIndex.zero (x.val-y.val))
  let D (u : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun x y =>
    ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P u a *
      G (b (x,u)) (ix.symm ((jetWhiteLabel u,a.elim JetMultiIndex.zero JetMultiIndex.unit),y)))
  have hD (u : Fin 2) : D u = 1 + Matrix.of (fun x y : V => f u (x.val-y.val)) := by
    apply congrArg ((1 : Matrix V V ℂ) + ·)
    ext x y
    simp only [Matrix.of_apply, G, b, Equiv.apply_symm_apply]
    simp_rw [show ∀ a : JetMultiIndex,
      (sourceRGShellPairing O C).value ((jetBlackLabel u,JetMultiIndex.zero),x.val)
        ((jetWhiteLabel u,a),y.val) =
        (sourceRGShellPairing O C).value ((jetBlackLabel u,JetMultiIndex.zero),x.val-y.val)
        ((jetWhiteLabel u,a),0) from fun a => by
          simpa only [sub_add_cancel, zero_add] using
            (sourceRGShellPairing O C).translate y.val
              ((jetBlackLabel u,JetMultiIndex.zero),x.val-y.val) ((jetWhiteLabel u,a),0)]
    exact vacuumPlanarSpatial_compensatedLine_eq_inverse O C P u (x.val-y.val) (hInt u)
  have hn (u : Fin 2) : (D u).det ≠ 0 := by
    rw [hD]
    exact ((hM j u).2.2.2.2.2.2 V).1
  obtain ⟨ha,hK⟩ := vacuumPlanarSpatial_sectionDenominator_absorbed P V ix G hCol hn
  refine ⟨ha, fun x y => ?_⟩
  refine (hK x y).trans ?_
  split_ifs
  · rw [← hD y.2]
    exact congrArg (fun u : V → ℂ => ((D y.2)⁻¹ *ᵥ u) x.1)
      (funext fun z => hc y.2 z y.1)
  · rfl

end TiltedIsing.Impl.RG.Packet3

