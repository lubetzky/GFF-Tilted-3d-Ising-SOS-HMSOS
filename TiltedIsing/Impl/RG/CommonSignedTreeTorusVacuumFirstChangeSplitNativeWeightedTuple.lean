-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeResidual
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusHistory
import Mathlib.Tactic

/-! # Weighted tuples on arbitrary native torus patches -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Matrix Transfer
open scoped ENNReal Classical

/-- Sum the original vacuum histories on arbitrary torus patches. The selected
line bound uses the native supports and also applies to exceptional endpoints. -/
theorem physicalVacuumNativeTorusWeightedTuple_mul_patch_le_of_stencilMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d₀ : ℝ) (hd : 0 < d₀)
    (hangle : d₀ ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d₀)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d₀ + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d₀ hd hangle)
    (hsep : 6*d₀ < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T J) (j : Fin 2) (α : ℝ)
    (chart : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {M : ℝ} (hM₀ : 0 ≤ M) :
    let words := physicalTorusOuterWords p
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let colour t := (label t).2 != 0
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let K := C.submatrix (Prod.fst ∘ label) (Prod.fst ∘ label)
    let q t := rgBerezinCoordinateIndex T (label t).1
    let d t v := torusFirstStepModeCoordinates (q t).out - torusFirstStepModeCoordinates (q v).out
    let w t v := firstIntegrationSpatialWeight α (d t v +
      (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) (d t v)).val)
    let Kdet := ∏ v, ‖((chart v).patchMatrix weight G.twist).det‖
    let missing := ∑ v, Fintype.card (chart v).selected.Residual
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    let support v := torusFirstTreesInputSupport (p v)
    let line := vacuumTorusSelectedSupportLine T α C
    let GramPrice := Real.exp (η * ∑ v, ((chart v).n : ℝ)) *
      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing
    ENNReal.ofReal ((∑' h : VacuumTorusTupleHistory p,
      vacuumCoordinateLineWeight a colour w h *
        ‖torusFirstStepBBFCoordinateEntry K a colour id id (fun _ => 0) ∅ h‖) * Kdet) ≤
      ENNReal.ofReal (GramPrice * (4*Real.exp 4)^k) *
        ∑ t : {t : Finset (ForestPair (Fin (k+1))) // t ∈ wickSpanningTrees},
          ∏ b : Fin k, firstTreeSupportEdge (fun x y => 2*line x y)
            (support (firstTreeLabelledParent t b)) (support b.succ) := by
  intro words a label colour C K q d w Kdet missing symbol χs hSpec hmass support line GramPrice
  by_cases hn : Nonempty (VacuumTorusTupleHistory p)
  swap
  · let noHistory : IsEmpty (VacuumTorusTupleHistory p) := not_nonempty_iff.mp hn
    simp
  obtain ⟨i₀⟩ := hn
  let role := firstTreeChoiceRole colour i₀.1.val
  let b := firstTreeRoleBlackSlot role i₀.1.property
  let w₀ := firstTreeRoleWhiteSlot role i₀.1.property
  let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role i₀.1.property)
  have hq : (firstTreeRoleCount role .fastBlack : ℝ) = ∑ v, ((chart v).n : ℝ) := by
    obtain ⟨B,W,hB,hW⟩ := vacuumTorus_nativeBBFPairedSlots p chart i₀
    have he := Fintype.card_congr B
    simp only [Fintype.card_fin, Fintype.card_sigma] at he
    exact_mod_cast he
  have hsym (x y : QuotientHexVertex (rgPeriodLattice T.basis)) : line x y = line y x := by
    dsimp only [line, vacuumTorusSelectedSupportLine]
    rw [add_comm]
  have hprice : 0 ≤ GramPrice * (4*Real.exp 4)^k := by
    unfold GramPrice
    positivity
  apply vacuumNativeWeightedCoordinateMass_mul_patch_le_of_residualBound
    a colour K w (fun _ _ => Real.exp_nonneg _) support line hsym Kdet _ hprice i₀
  · intro tree htree hist hhist
    let i : VacuumTorusTupleHistory p := ⟨i₀.1,⟨tree,htree⟩,⟨hist,hhist⟩,i₀.2.2.2⟩
    have h := physicalVacuumNativeTorusTreeResidual_mul_patch_le_of_stencilMass G cut S O
      weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr p chart i j hy₀ hy₁ hy₂
      hη hA₀ hA₀η hM₀ hSpec hmass
    change ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist (K.submatrix b w₀)‖ * Kdet ≤
      (Real.exp (η * (firstTreeRoleCount role .fastBlack)) *
        (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
        (4 * Real.exp 4)^tree.toList.length at h
    rw [hq, wickSpanningTrees_toList_length tree htree] at h
    exact h
  · exact vacuumTorus_nativeOrientedEndpointWeight_le_support p α C
      ⟨b, firstTreeRoleBlackSlot_injective _ _⟩ ⟨w₀, firstTreeRoleWhiteSlot_injective _ _⟩

end TiltedIsing.Impl.RG.Packet3

