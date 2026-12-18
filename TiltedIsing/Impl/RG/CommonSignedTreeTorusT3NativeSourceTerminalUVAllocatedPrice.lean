-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVRootSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalAllocatedPrice
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalAllocatedPrice
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusEndpointSplit

/-! # Sourced price of an original shell-zero BBF history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Charge the source radius and the residual patch at an original
allocated field history. Each free endpoint uses one radius factor.
Both original factorials and all selected line norms are retained. -/
theorem physicalT3_uvSourcedAllocatedBBF_norm_le_of_patchPrice
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin m → E)
    (h : PhysicalTorusOuterHistory J[T,E] (k + 1) 1) (owner : Fin m → Fin (k + 1))
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M a : ℝ} (hη : 0 < η) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights y tag p ≠ 0 →
      ‖((chart p tag).patchMatrix cut.cutoff.weights y).det‖ ≠ 0)
    (hpatch : uvPrincipalAllocatedPatchPrice C chart cut.cutoff.weights y η M h) :
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let hist := h.2.2.2.1.val
    let A (p : TorusFirstTreesInput T J[T,E]) :=
      (if p.isRight then a else 1) * uvUnaryTorusPatchActivity Q hT cut.cutoff.weights y η M chart p
    a^m * ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C e h owner‖ ≤
      ((m.factorial : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹ *
        ‖contractionCovarianceProduct (C.submatrix b v) hist‖) *
      ((4*Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k) * ∏ i, A (h.1 i)) := by
  intro label role b v hist A
  let field := physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C e h owner
  let w := cut.cutoff.weights
  let coeff (i : Fin (k+1)) (tag : Bool) := vacuumTorusEndpointSplitMass Q hT w y tag (h.1 i)
  let det (i : Fin (k+1)) (tag : Bool) := ‖((chart (h.1 i) tag).patchMatrix w y).det‖
  let cost (i : Fin (k+1)) (tag : Bool) :=
    Real.exp (η * (chart (h.1 i) tag).n) *
      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)) ^
        (Fintype.card (chart (h.1 i) tag).selected.Residual)
  let charge (i : Fin (k+1)) := if (h.1 i).isRight then a else 1
  let endpoint (i : Fin (k+1)) :=
    sourceDirectionalDerivative (sourceAllocatedDirections owner (fun j => Pi.single (e j) 1) i)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) (h.1 i)) 0
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let B := ‖outerResidualIntegral h.2.2.1.val f.blackVertex f.whiteVertex hist (C.submatrix b v)‖
  let K := (4*Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k)
  let lines := (m.factorial : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹ *
    ‖contractionCovarianceProduct (C.submatrix b v) hist‖
  have hCoeff (i : Fin (k+1)) (tag : Bool) : 0 ≤ coeff i tag := by
    unfold coeff
    cases h.1 i <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
  have hCost (i : Fin (k+1)) (tag : Bool) : 0 ≤ cost i tag := by
    dsimp only [cost]
    positivity
  have hCharge (i : Fin (k+1)) : 0 ≤ charge i := by
    dsimp only [charge]
    split <;> positivity
  by_cases hzero : field = 0
  · change a^m * ‖field‖ ≤ lines * (K * ∏ i, A (h.1 i))
    rw [hzero, norm_zero, mul_zero]
    apply mul_nonneg (by dsimp only [lines]; positivity)
    apply mul_nonneg (by dsimp only [K]; positivity)
    exact Finset.prod_nonneg fun i _ => mul_nonneg (hCharge i)
      (Finset.sum_nonneg fun tag _ => mul_nonneg (div_nonneg (hCoeff i tag) (norm_nonneg _)) (hCost i tag))
  have hins := physicalT3_outerAllocatedBBFFactor_incident D β ξ hT cut y C e h owner hzero
  have hAmp := physicalVacuumAllocatedAmplitude_prod_le_split_of_freeReserve
    Q hT cut y e owner h.1 hins ha ha₁
  change a^m * (∏ i, ‖endpoint i‖) ≤ ∏ i, charge i * ∑ tag, coeff i tag at hAmp
  have hPatch := prod_mul_residual_le_of_patchPrices
    (fun i tag => charge i * coeff i tag) det cost (b := B) (K := K)
    (norm_nonneg _) (by dsimp only [K]; positivity)
    (fun i tag => mul_nonneg (hCharge i) (hCoeff i tag)) (fun _ _ => norm_nonneg _) hCost
    (fun i tag hne => hdet (h.1 i) tag (fun hz => hne (mul_eq_zero.mpr (Or.inr hz)))) hpatch
  simp only [← Finset.mul_sum, mul_div_assoc, mul_assoc] at hPatch
  have hmass : (a^m * ∏ i, ‖endpoint i‖) * B ≤ K * ∏ i, A (h.1 i) :=
    (mul_le_mul_of_nonneg_right hAmp (norm_nonneg _)).trans hPatch
  have hf : ‖f.wickSign‖ = 1 := by
    obtain ⟨ε,hε⟩ := f.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm _
  have hsign : ‖(contractionHistorySign hist : ℂ)‖ = 1 := firstTree_unitSign_norm _
  have hn : ‖field‖ = lines * ((∏ i, ‖endpoint i‖) * B) := by
    change ‖outerBBFProduct h.2.2.1.val f.blackVertex f.whiteVertex hist
      ((m.factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * f.wickSign *
        (contractionHistorySign hist : ℂ)) endpoint (C.submatrix b v)‖ = _
    simp only [outerBBFProduct, norm_mul, norm_prod, norm_inv, Complex.norm_natCast, hf, hsign,
      mul_one, lines, B]
    ac_rfl
  change a^m * ‖field‖ ≤ lines * (K * ∏ i, A (h.1 i))
  rw [hn, show a^m * (lines * ((∏ i, ‖endpoint i‖) * B)) =
      lines * ((a^m * ∏ i, ‖endpoint i‖) * B) by ac_rfl]
  exact mul_le_mul_of_nonneg_left hmass (by dsimp only [lines]; positivity)

end TiltedIsing.Impl.RG.Packet3
