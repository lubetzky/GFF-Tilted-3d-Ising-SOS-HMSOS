-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalAllocatedPrice
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePin
import Mathlib.Tactic

/-! # Principal BBF prices at arbitrary emitted degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The principal patch price, with the selected-line weight and the ordered-history
factorial retained at every emitted degree. -/
theorem uvPrincipalTuple_historyPrice_le_of_patchPrice
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {E : Finset CoefficientRgEdge}
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (G : CoefficientRgSampledPhysicalGrid T)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M α : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    {k : ℕ} {p : Fin (k+1) → TorusFirstTreesInput T J[T,E]}
    (h : UVNativeTupleHistory p)
    (hdet : ∀ x tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag x ≠ 0 →
      ‖((chart x tag).patchMatrix w G.twist).det‖ ≠ 0)
    (hpatch : uvPrincipalAllocatedPatchPrice C chart w G.twist η M
      (h.assign (n := 1) (fun _ => 0))) :
    ((k+1).factorial : ℝ≥0∞) *
      (ENNReal.ofReal (h.selectedReserve α) *
        ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
          (Fin.elim0 : Fin 0 → E) (h.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) ≤
      h.selectedMass α C *
        (ENNReal.ofReal ((4*Real.exp 4)^(h.degree/2+k)) *
          ∏ i, ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart (p i))) := by
  classical
  let H := h.assign (n := 1) (fun _ => 0)
  let label := firstTreeInputSlotLabel (physicalTorusOuterWords p)
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
  let bs := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.1.property
  let ws := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.1.property
  let A := uvUnaryTorusPatchActivity Q hT w G.twist η M chart
  let W := (4 * Real.exp 4) ^ (h.degree / 2 + k)
  let u := ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
      (Fin.elim0 : Fin 0 → E) H Fin.elim0‖
  let l := ‖contractionCovarianceProduct (C.submatrix bs ws) h.2.2.val‖
  let r := h.selectedReserve α
  let f := ((k+1).factorial : ℝ)
  have hrow : u ≤ f⁻¹ * l * (W * ∏ i, A (p i)) :=
    physicalT3_uvPrincipalAllocatedBBFFactor_norm_le_of_patchPrices
      Q hT cut w d hd hangle hcut G G.twist C H chart hη hM hdet hpatch
  have hr : 0 ≤ r := h.selectedReserve_nonneg α
  have hf : 0 < f := by dsimp only [f]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hA (i : Fin (k+1)) : 0 ≤ A (p i) := by
    unfold A uvUnaryTorusPatchActivity
    refine Finset.sum_nonneg fun tag _ => ?_
    have hc : 0 ≤ vacuumTorusEndpointSplitMass Q hT w G.twist tag (p i) := by
      cases p i <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
    have hd' : 0 ≤ ‖((chart (p i) tag).patchMatrix w G.twist).det‖ := norm_nonneg _
    positivity
  have hcanc : f * (f⁻¹ * l * (W * ∏ i, A (p i))) = l * (W * ∏ i, A (p i)) := by
    rw [← mul_assoc f, ← mul_assoc f, mul_inv_cancel₀ hf.ne', one_mul]
  have hreal : f * (r * u) ≤ (r * l) * (W * ∏ i, A (p i)) := by
    calc
      f * (r * u) = r * (f * u) := by ac_rfl
      _ ≤ r * (f * (f⁻¹ * l * (W * ∏ i, A (p i)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow hf.le) hr
      _ = _ := by rw [hcanc, mul_assoc]
  have hmass : h.selectedMass α C = ENNReal.ofReal (r * l) := h.selectedMass_eq α C
  rw [← ofReal_norm]
  change (↑(k+1).factorial : ℝ≥0∞) * (ENNReal.ofReal r * ENNReal.ofReal u) ≤ _
  rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hf.le, hmass, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hA i),
    ← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_mul (mul_nonneg hr (norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hreal

end TiltedIsing.Impl.RG.Packet3
