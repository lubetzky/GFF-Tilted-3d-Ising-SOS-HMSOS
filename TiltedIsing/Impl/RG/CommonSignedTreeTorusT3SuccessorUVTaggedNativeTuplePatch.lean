-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativePatch
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePatch
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePatch
import Mathlib.Tactic

/-! # Patch prices of original native BBF rows at a tagged compensator value -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 PhysicalT3Successor

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Charge the tagged determinant to the original thin and fat endpoint
coefficients. The selected covariance product and arity factorial remain
on the original history, including when a tuple repeats an endpoint. -/
theorem uvTaggedNativeTuple_BBF_norm_le_of_spectralMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights)
    (hw : cut.cutoff.weights = w) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    {E : Finset CoefficientRgEdge} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J[T,E] (k+1) n)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M) :
    let C := uvTaggedSiteCovariance G S O cut r G.sites z
    let symbol := uvTaggedNativeFastSample G S O z
    let χs := AddChar (HexCoord ⧸ Γ[T]) ℂ
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M →
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
        symbol χ - 1‖) ≤ A₀ →
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let hist := h.2.2.2.1.val
    (∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) →
    ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
        (Fin.elim0 : Fin 0 → E) h Fin.elim0‖ ≤
      ((k+1).factorial : ℝ)⁻¹ * ‖contractionCovarianceProduct (C.submatrix b v) hist‖ *
        ((4 * Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k) *
          ∏ i, uvUnaryTorusPatchActivity Q hT w G.twist η M chart (h.1 i)) := by
  intro C symbol χs hSpec hStencil label role b v hist hdet
  let tree := h.2.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let A := C.submatrix b v
  let B := ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist A‖
  let K := (4 * Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k)
  let det (i : Fin (k+1)) (tag : Bool) := ‖((chart (h.1 i) tag).patchMatrix w G.twist).det‖
  let coeff (i : Fin (k+1)) (tag : Bool) := vacuumTorusEndpointSplitMass Q hT w G.twist tag (h.1 i)
  let cost (i : Fin (k+1)) (tag : Bool) :=
    Real.exp (η * (chart (h.1 i) tag).n) *
      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (chart (h.1 i) tag).selected.Residual)
  let endpoint (i : Fin (k+1)) :=
    physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E 0) (h.1 i)
  have ht : tree.toList.length = k := by
    rw [Finset.length_toList]
    apply Nat.add_right_cancel (m := 1)
    simpa only [tree, Fintype.card_fin] using wickSpanningTrees_card h.2.2.1.property
  have hpatch (tag : Fin (k+1) → Bool) : B * (∏ i, det i (tag i)) ≤ K * ∏ i, cost i (tag i) := by
    have H := uvTaggedNativeTreeResidual_mul_patch_le_of_spectralMass
      G cut S O w r hr hsep z hslow h.1 (fun i => chart (h.1 i) (tag i)) h.2
      hy₀ hy₁ hy₂ hη hA₀ hA₀η hM hSpec hStencil
    let pairs := ∑ i, (chart (h.1 i) (tag i)).n
    let left := firstTreeRoleCount role .fastBlack
    have hcount : 2 * (pairs-left) = physicalT3OuterEmittedDegree h := H.2
    have hremoved : pairs-left = physicalT3OuterEmittedDegree h / 2 := by omega
    have hlocal : B * (∏ i, det i (tag i)) ≤
        (Real.exp (η * (pairs : ℝ)) *
          (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)) ^
            (∑ i, Fintype.card (chart (h.1 i) (tag i)).selected.Residual)) *
          (4 * Real.exp 4)^(pairs-left + tree.toList.length) := H.1
    have hprod : (∏ i, cost i (tag i)) =
        Real.exp (η * (pairs : ℝ)) *
          (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)) ^
            (∑ i, Fintype.card (chart (h.1 i) (tag i)).selected.Residual) := by
      simp only [cost, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum,
        pairs, Nat.cast_sum, Finset.mul_sum]
    rw [hremoved, ht, ← hprod] at hlocal
    exact hlocal.trans_eq (mul_comm _ _)
  have hcoeff (i : Fin (k+1)) (tag : Bool) : 0 ≤ coeff i tag := by
    unfold coeff
    cases h.1 i <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
  have hcost (i : Fin (k+1)) (tag : Bool) : 0 ≤ cost i tag := by
    dsimp only [cost]
    positivity
  have hAmp (i : Fin (k+1)) : ‖endpoint i‖ ≤ ∑ tag, coeff i tag := by
    simpa only [endpoint, coeff, hw] using physicalT3_uvAmplitude_zero_norm_le_split Q hT cut G.twist (h.1 i)
  have hmass : (∏ i, ‖endpoint i‖) * B ≤ K * ∏ i, uvUnaryTorusPatchActivity Q hT w G.twist η M chart (h.1 i) :=
    (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hAmp i))
      (norm_nonneg _)).trans (prod_mul_residual_le_of_patchPrices coeff det cost
        (norm_nonneg _) (by dsimp only [K]; positivity) hcoeff (fun _ _ => norm_nonneg _)
        hcost (fun i => hdet (h.1 i)) hpatch)
  have hf : ‖f.wickSign‖ = 1 := by
    obtain ⟨ε,hε⟩ := f.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm _
  have hsign : ‖(contractionHistorySign hist : ℂ)‖ = 1 := firstTree_unitSign_norm _
  have hrow :
      ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
        (Fin.elim0 : Fin 0 → E) h Fin.elim0‖ =
      (((k+1).factorial : ℝ)⁻¹ * ‖contractionCovarianceProduct A hist‖) *
        ((∏ i, ‖endpoint i‖) * B) := by
    unfold physicalT3OuterAllocatedBBFFactor
    change ‖outerBBFProduct tree f.blackVertex f.whiteVertex hist
      ((Nat.factorial 0 : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * f.wickSign *
        (contractionHistorySign hist : ℂ)) _ A‖ = _
    simp only [outerBBFProduct, sourceAllocatedDirections, List.ofFn_zero, List.filterMap_nil,
      sourceDirectionalDerivative, norm_mul, norm_prod, norm_inv, Complex.norm_natCast,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, hf, hsign, mul_one, endpoint, B]
    ac_rfl
  rw [hrow]
  exact mul_le_mul_of_nonneg_left hmass (by positivity)

end TiltedIsing.Impl.RG.Packet3
