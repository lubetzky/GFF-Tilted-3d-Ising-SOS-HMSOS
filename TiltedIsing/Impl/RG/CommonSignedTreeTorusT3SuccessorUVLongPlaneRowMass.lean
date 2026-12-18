-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlaneWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlaneBudget
import TiltedIsing.Impl.RG.TorusFirstStepImageOutputBudget
import Mathlib.Tactic

/-! # A fixed plane position-window row and its original rooted charge -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- Collect only the outgoing addresses of the plane quartic. The
original balanced choice, tree and residual history remain identical. -/
@[expose] def uvUnaryPlaneQuarticForgetOutput
    {d : ℕ} {P : TorusFirstTreesPlanarInput}
    (h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P) d)
    (h₄ : firstTreeRoleCount (firstTreeChoiceRole
      (fun l => !(firstTreeInputSlotLabel (vacuumBarePlanarWords (fun _ : Fin 1 => P)) l).2)
      h.1.val) .external = 4) : PlaneUnaryQuarticHistoryAt P :=
  ⟨⟨h.1, h.2.1, h.2.2.1, fun _ => 0⟩, h₄, fun _ => rfl⟩

/-- Bound the signed plane readout at its literal position-window
address by the rooted history mass and those same outgoing line norms.
Only the unit signs and the exterior coordinate are bounded by one. -/
theorem physicalT3_planeUnaryUVOrder_windowMass_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    {n d : ℕ} (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput) (U : Finset (Fin (2 * d)))
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (P : ↥inputs) (h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P.val) d)
    (h₄ : firstTreeRoleCount (firstTreeChoiceRole
      (fun l => !(firstTreeInputSlotLabel (vacuumBarePlanarWords (fun _ : Fin 1 => P.val)) l).2)
      h.1.val) .external = 4) :
    let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
    let f := K.externalKernel S.member
    let u : ℂ := Real.sqrt C.scale
    let emit := uvUnaryPlaneWindowEmit site sites u f
    let R := physicalT3PlaneOuterOrderRows D β ξ K.weights
      (fun a b => fast (site a - site b)) loc emit inputs 0 [] U
    let label := firstTreeInputSlotLabel (vacuumBarePlanarWords (fun _ : Fin 1 => P.val))
    let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
    let source i := label (firstTreeRoleExternalSlot role h.1.property i)
    let target i := firstTreeWindowOutput sites d (h.2.2.2 i)
    let δ i := torusFirstStepModeCoordinates
      (if (source i).2 then (target i).2 - (source i).1 else (source i).1 - (target i).2)
    let balance i := if (source i).2 then ‖u⁻¹‖ else ‖u‖
    ENNReal.ofReal ‖R.amplitude ⟨(fun _ : Fin 1 => P), Fin.elim0, h⟩‖ ≤
      uvUnaryPlaneQuarticMass D β ξ K.weights fast P.val (uvUnaryPlaneQuarticForgetOutput h h₄) *
        ENNReal.ofReal (∏ i, balance i * ‖f (δ i)‖) := by
  intro fast f u emit R label role source target δ balance
  let word := vacuumBarePlanarWords (fun _ : Fin 1 => P.val)
  let g := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.1.property)
  let wave (a : HexVertex) (j : Fin (2 * d)) :=
    let p := torusFirstStepModeCoordinates a.1
    let x := torusFirstStepModeCoordinates (firstTreeWindowOutput sites d j).2
    if a.2 = decide (d ≤ j.val) then
      if a.2 then u⁻¹ * f (x - p) else u * f (p - x)
    else 0
  let H : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun l k =>
    fast
      (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role h.1.property l)).1 -
        torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role h.1.property k)).1)
  let B := outerResidualIntegral h.2.1.val g.blackVertex g.whiteVertex h.2.2.1.val H
  let V := (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ _ (fun i => Pi.single (h.2.2.2 i) 1))
  let s := g.wickSign * (contractionHistorySign h.2.2.1.val : ℂ)
  let a := vacuumPlanarAllocatedAmplitude D β ξ K.weights P.val []
  have hrow :
      R.amplitude ⟨(fun _ : Fin 1 => P), Fin.elim0, h⟩ =
        a * ((s * B) * (∏ i, wave (source i) (h.2.2.2 i)) * V) := by
    rw [physicalT3_planeUnaryUVOrder_amplitude_of_windowKernel D β ξ S O K site loc sites
      inputs U hsite P h]
    exact congrArg (a * ·) (uvUnaryPlane_BBF_eq_residual_mul_outgoing
      (fun _ : Fin 1 => P.val) h fast wave U)
  have hg : ‖g.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := g.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  have hsign : ‖s * V‖ ≤ 1 :=
    torusFirstStep_signedOutputFactor_norm_le_one h.2.2.2 U g.wickSign hg
      (contractionHistorySign h.2.2.1.val)
  have hline (i : Fin (firstTreeRoleCount role .external)) :
      ‖wave (source i) (h.2.2.2 i)‖ ≤ balance i * ‖f (δ i)‖ := by
    dsimp only [wave, δ, target, balance]
    split_ifs <;> simp only [norm_mul, norm_zero, map_sub] <;> first | exact le_rfl | positivity
  have hfactor : ‖R.amplitude ⟨(fun _ : Fin 1 => P), Fin.elim0, h⟩‖ ≤
      (‖a‖ * ‖B‖) * ∏ i, balance i * ‖f (δ i)‖ := by
    rw [hrow, show a * ((s * B) * (∏ i, wave (source i) (h.2.2.2 i)) * V) =
      ((a * B) * ((∏ i, wave (source i) (h.2.2.2 i)) * (s * V))) by ring]
    simp only [norm_mul, norm_prod]
    have hsign' : ‖s‖ * ‖V‖ ≤ 1 := by simpa only [norm_mul] using hsign
    have hprod : (∏ i, ‖wave (source i) (h.2.2.2 i)‖) ≤
        ∏ i, balance i * ‖f (δ i)‖ :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg (wave (source i) (h.2.2.2 i)))
        (fun i _ => hline i)
    calc
      _ = (‖a‖ * ‖B‖) * ((∏ i, ‖wave (source i) (h.2.2.2 i)‖) * (‖s‖ * ‖V‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hsign' (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans
          (by simpa only [mul_one] using hprod))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ENNReal.ofReal ‖R.amplitude ⟨(fun _ : Fin 1 => P), Fin.elim0, h⟩‖ ≤
    ENNReal.ofReal (‖a‖ * ‖B‖) * ENNReal.ofReal (∏ i, balance i * ‖f (δ i)‖)
  rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hfactor

end TiltedIsing.Impl.RG.Packet3
