-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartLiftSourceDiameter
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortSignedSelectedMass
import Mathlib.Tactic.Ring

/-! # Selected mass for the short difference on the full source support -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- Divide the common source charge by the support-only diameter cost.
The remaining short-row estimate uses the original selected-line mass
with both factorials and one receiving price per emitted slot. -/
theorem physicalT3_uvSmoothChart_shortFullNorm_le_selectedMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {m n : ℕ}
    (word : Fin (m+1) → E) (i : PhysicalT3UVChartFibre T word)
    (hi : VacuumRegularInputs D i.2.2.1.val) (hn : n+2 = i.2.2.2.degree)
    {κ s t M scale price charge err : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (ht : 0 ≤ t) (hM : 0 ≤ M) (hcharge : 0 ≤ charge) (hprice : 0 ≤ price)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ)
    (activity : Fin (i.1 + 1) → ℝ≥0∞) :
    let P := i.2.2.1.val
    let h : UVNativeTupleHistory P := i.2.2.2
    let src (j : E) := torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge j.val)).1.val.1
    let a := physicalT3_uvSmoothChartRegularHistory D word i hi
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords P)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
    let es := firstTreeRoleExternalSlot role h.1.property
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.1.property
    ∀ u : a.Lifts hT,
      let z (j : Fin (n+2)) : HexCoord ⧸ Γ[T] :=
        torusFirstStepModeCoordinates (a.liftedSlot hT u (es (Fin.cast hn j)))
      let F := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src))
      err ≤ M * (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T]
        (Sum.elim (src ∘ (Fintype.equivFin E).symm) z))) * t^(n+2) / s^2) →
      ENNReal.ofReal (charge * M) ≤ (∏ v, activity v) *
        ENNReal.ofReal (scale * ‖contractionCovarianceProduct (C.submatrix b w) h.2.2.val‖ *
          price^(h.degree + i.1)) / ((i.1+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) →
      ENNReal.ofReal ((charge / F) * err) ≤
        ENNReal.ofReal (scale / s^2) * (ENNReal.ofReal (t^h.degree) *
          (h.selectedMass (κ * Real.sqrt s) C * (ENNReal.ofReal (price^(h.degree + i.1)) *
            ∏ v, ENNReal.ofReal (Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport (P v)).card)) *
              activity v))) / ((i.1+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) := by
  intro P h src a label role es b w u z F hErr hScalar
  let emit (j : Fin h.degree) := torusFirstStepModeQuotientEquiv T (h.emitter j).2.1
  let tested := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim (src ∘ word) emit)))
  have hF : 0 < F := Real.exp_pos _
  have hWeight := physicalT3_uvSmoothChart_liftedSourceWeight_le hT word i hi hn hκ hs.le u
  have hDivide : err / F ≤ tested * M * t^h.degree / s^2 := by
    apply (div_le_iff₀ hF).mpr
    refine hErr.trans ?_
    rw [show t^(n+2) = t^h.degree from congrArg (fun q : ℕ => t^q) hn]
    calc
      _ ≤ M * ((F * tested) * t^h.degree / s^2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hWeight (pow_nonneg ht _))
            (sq_nonneg _)) hM
      _ = _ := by ring
  have hBound := physicalT3_uvSmoothChart_shortSignedNorm_le_selectedMass word i hκ hs ht hM
    hcharge hprice C activity hDivide hScalar
  rw [show (charge / F) * err = charge * (err / F) by ring]
  exact hBound

end TiltedIsing.Impl.RG.Packet3
