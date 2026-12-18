-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRoot
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly
import Mathlib.Tactic

/-! # Root apportionment on the native UV contraction histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

noncomputable section

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The unmarked native UV order as a rooted sum of the original signed
BBF histories. Each history at an ordinary tuple receives the same
footprint divisor as the tuple. The connected factorial, Wick sign
and interpolation are those of the original contraction. -/
theorem physicalT3_nativeUVVacuumOrder_eq_rootedRows_on_member
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
    (hy : hf ▸ frame.member = y) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    let O := P.O i y
    let cut := P.cut i
    let C := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    let inputs (p : Fin (k+1) → RGTorusPattern T) (v : Fin (k+1)) :
        TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) := .inl (p v)
    let footprint p := witnessFirstStepVacuumCells (T := T) ⟨k, inputs p⟩
    physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 (k+1) =
      (rgTorusVolume T : ℂ) * ∑ p : Fin (k+1) → RGTorusPattern T,
        ∑ h : TorusFirstStepBBFCoordinateIndex (d := 0)
          (firstTreeInputWordFamily (physicalTorusOuterWords (inputs p)))
          (fun j => (firstTreeInputSlotLabel (physicalTorusOuterWords (inputs p)) j).2 != 0),
          if (0 : Q[T]) ∈ footprint p then
            physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ ⟨inputs p, h⟩ /
              ((footprint p).card : ℂ)
          else 0 := by
  intro O cut C inputs footprint
  let n := Fintype.card Q[T]
  let L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0 := 0
  let Y := physicalTorusOuterSiteInput F β ξ hT cut G.twist
    (J := (∅ : Finset (RGTorusEdgeOrbit T))) 0
  have hmap : referenceUV_externalSubstitution L = ExteriorAlgebra.map (LinearMap.id.prod L) := by
    unfold referenceUV_externalSubstitution
    congr 1
    apply LinearMap.ext
    intro x
    exact Prod.ext (add_zero _) (zero_add _)
  have hRoot := physicalT3_nativeUVVacuumOrder_eq_rooted_on_member P i y F β hβ ξ hξ hT G
    frame hf hy r hr k
  dsimp only at hRoot
  rw [hRoot]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases hm : (0 : Q[T]) ∈ footprint p
  · simp only [footprint, inputs, hm, ite_true]
    rw [← Finset.sum_div]
    congr 1
    let word := physicalTorusOuterWords (inputs p)
    let label := firstTreeInputSlotLabel word
    change (((k+1).factorial : ℂ)⁻¹) * (monomialBasis 0).coord ∅
      (gaussianCovarianceJointCumulant C (fun v => referenceUV_externalSubstitution L (Y (inputs p v)))) =
        ∑ h, physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ ⟨inputs p, h⟩
    rw [hmap, outerSiteInput_cumulant_coord F β ξ hT cut G.twist 0 C L ∅ (inputs p),
      torusFirstStep_bbfCoordinateSum_eq_tsum, tsum_fintype, ← mul_assoc, Finset.mul_sum]
    rfl
  · have hn : (0 : Q[T]) ∉ witnessFirstStepVacuumCells (T := T) ⟨k, fun v => .inl (p v)⟩ :=
      hm
    simp only [footprint, inputs, hn, ite_false, Finset.sum_const_zero]

end

end TiltedIsing.Impl.RG.Packet3
