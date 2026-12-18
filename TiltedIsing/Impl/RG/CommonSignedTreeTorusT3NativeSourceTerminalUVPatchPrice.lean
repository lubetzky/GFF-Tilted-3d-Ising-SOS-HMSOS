-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalAllocatedPrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedCovarianceFourier
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativePatch

/-! # Residual patch price of the actual shell-zero covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 PhysicalT3Successor

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The spectral patch estimate at parameter one prices every original
shell-zero history, including all retained degrees. -/
theorem physicalT3_uvShellZero_allocatedPatchPrice_of_spectralMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (w : LiquidHoneycombWeights) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {E : Finset CoefficientRgEdge} {k : ℕ}
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 1)
    (chart : ∀ p : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)), Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η A₀ M : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M) :
    let symbol := uvTaggedNativeFastSample G S O 1
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card Q[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M →
    (Fintype.card Q[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) * symbol χ - 1‖) ≤ A₀ →
    uvPrincipalAllocatedPatchPrice (E := E) (k := k) (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
      chart w G.twist η M h := by
  intro symbol χs hSpec hStencil
  unfold uvPrincipalAllocatedPatchPrice
  dsimp only
  intro tag
  let tree := h.2.2.1.val
  let pairs := ∑ i, (chart (h.1 i) (tag i)).n
  let role := firstTreeChoiceRole
    (fun l => (firstTreeInputSlotLabel (physicalTorusOuterWords h.1) l).2 != 0) h.2.1.val
  let fast := firstTreeRoleCount role .fastBlack
  have hres := uvTaggedNativeTreeResidual_mul_patch_le_of_spectralMass
    G cut S O w r hr hsep (1 : ℂ) hslow (k := k) (n := 1) h.1 (fun i => chart (h.1 i) (tag i)) h.2
    hy₀ hy₁ hy₂ hη hA₀ hA₀η hM hSpec hStencil
  have hdeg : pairs - fast = physicalT3OuterEmittedDegree h / 2 := by
    have hcount : 2 * (pairs - fast) = physicalT3OuterEmittedDegree h := hres.2
    omega
  have ht : tree.toList.length = k := by
    rw [Finset.length_toList]
    apply Nat.add_right_cancel (m := 1)
    simpa only [tree, Fintype.card_fin] using wickSpanningTrees_card h.2.2.1.property
  have hcost :
      (∏ i : Fin (k+1), Real.exp (η * ((chart (h.1 i) (tag i)).n : ℝ)) *
        (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^
          (Fintype.card (chart (h.1 i) (tag i)).selected.Residual)) =
      Real.exp (η * pairs) *
        (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^
          (∑ i : Fin (k+1), Fintype.card (chart (h.1 i) (tag i)).selected.Residual) := by
    simp only [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum,
      pairs, Nat.cast_sum, Finset.mul_sum]
  have hRhs :
      (Real.exp (η * pairs) *
        (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^
          (∑ i : Fin (k+1), Fintype.card (chart (h.1 i) (tag i)).selected.Residual)) *
        (4*Real.exp 4)^(pairs - fast + tree.toList.length) =
      (4*Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k) *
        (∏ i : Fin (k+1), Real.exp (η * ((chart (h.1 i) (tag i)).n : ℝ)) *
          (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^
            (Fintype.card (chart (h.1 i) (tag i)).selected.Residual)) := by
    rw [← hcost, hdeg, ht, mul_comm]
  have hC := (uvTaggedImageData_one G S O cut r G.sites).1
  simpa only [hC] using hres.1.trans_eq hRhs

end TiltedIsing.Impl.RG.Packet3
