-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportLine
import Mathlib.Tactic

/-! # The rooted line majorant on the actual selected-line marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- Every selected-line mark is bounded by the product of the same
short quotient line masses. The marked line additionally spends
the nonprincipal-image winding factor. -/
theorem physicalVacuumRegularShortTreeRow_line_le_of_fibreMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (u : a.Lifts hT) (hu : a.treeLength hT u < vacuumTreeSystole T / 4)
    {η : ℝ} (hη : 0 ≤ η) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let _slot := firstTreeInputSlotEnum word
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
    let xB b := x (bs b) + (u.val.1 (f.blackVertex b)).val
    let xW w := x (ws w) + (u.val.1 (f.whiteVertex w)).val
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let full (l : a.Line) := C (jetKernelOneStepHistoryBlackEmbedding hist l)
      (jetKernelOneStepHistoryWhiteEmbedding hist l)
    let _principal (l : a.Line) := physicalVacuumNativeSiteImage S O j
      (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)) 0
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (d : HexCoord) := firstIntegrationSpatialWeight η d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
    let M (l : a.Line) := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (torusFirstStepModeCoordinates (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
        torusFirstStepModeCoordinates (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)))
    Summable mass →
    (∀ b w, HasSum (physicalVacuumNativeSiteImage S O j (xB b) (xW w)) (C b w)) →
    ∀ l : a.Line,
      ‖physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a u (.inr (.inl l))‖ ≤
        Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (‖physicalVacuumOrderSign (m+1) i * (∏ v, alloc v)‖ *
            (∏ l', M l') * ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖) := by
  intro i word slot slots role f bs ws tree hist x xB xW C full principal alloc mass M hf hC l
  have hm (t : a.Line) :
      ‖full t‖ ≤ M t ∧ ‖principal t‖ ≤ M t ∧
      ‖full t - principal t‖ ≤ Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) * M t := by
    let b := jetKernelOneStepHistoryBlackEmbedding hist t
    let w := jetKernelOneStepHistoryWhiteEmbedding hist t
    have hb : jetShellSite (xB b) ∈ a.liftedSupport hT u := a.liftedSlot_mem hT u (bs b)
    have hw : jetShellSite (xW w) ∈ a.liftedSupport hT u := a.liftedSlot_mem hT u (ws w)
    have hshort := (a.shortLift_pair_lt hT u hu (xB b) (xW w) hb hw).le
    exact physicalVacuumNativeSite_shortLine_le_of_fibreMass S O j
      (xB b) (xW w) (C b w) hη hshort hf (hC b w)
  let decay := Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4))
  have hM (t : a.Line) : 0 ≤ M t := (norm_nonneg _).trans (hm t).1
  have hline := vacuumShortSelectedLine_norm_le_of_imageMass l full principal (hm l).2.2
  have hprod :
      (∏ t ∈ Finset.univ.erase l, ‖if t < l then principal t else full t‖) ≤
        ∏ t ∈ Finset.univ.erase l, M t := by
    apply Finset.prod_le_prod₀ (fun t _ => norm_nonneg _)
    intro t _
    split_ifs
    · exact (hm t).2.1
    · exact (hm t).1
  have h := hline.trans (mul_le_mul_of_nonneg_left hprod (mul_nonneg (Real.exp_nonneg _) (hM l)))
  rw [mul_assoc, Finset.mul_prod_erase Finset.univ M (Finset.mem_univ l)] at h
  let L (t : a.Line) := physicalVacuumNativeSiteImage S O j
    (x (bs (jetKernelOneStepHistoryBlackEmbedding hist t)))
    (x (ws (jetKernelOneStepHistoryWhiteEmbedding hist t)))
    (torusFirstStep_periodModeEquiv T
      (u.val.1 (f.blackVertex (jetKernelOneStepHistoryBlackEmbedding hist t)) -
        u.val.1 (f.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding hist t))))
  have hL : L = principal := by
    funext t
    exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j
      (x (bs (jetKernelOneStepHistoryBlackEmbedding hist t)))
      (x (ws (jetKernelOneStepHistoryWhiteEmbedding hist t))) _ _
  let amp := physicalVacuumOrderSign (m+1) i * (∏ v, alloc v)
  let residual := outerResidualIntegral tree f.blackVertex f.whiteVertex hist C
  change ‖amp * outerFirstChangedFactor full L l * residual‖ ≤ _
  rw [hL, norm_mul, norm_mul]
  calc
    _ ≤ ‖amp‖ * (decay * ∏ t, M t) * ‖residual‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (norm_nonneg amp)) (norm_nonneg residual)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3

