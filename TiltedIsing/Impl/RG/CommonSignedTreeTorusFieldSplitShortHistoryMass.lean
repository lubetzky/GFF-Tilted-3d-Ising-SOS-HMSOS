-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortMarkMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortHistoryMass
import Mathlib.Tactic

/-! # Count the disjoint short field marks at an original history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical

/-- At one compatible short history, endpoint marks vanish and the
selected lines and residual entries have the same product of fibre
masses. The residual count is the square of the number of surviving
pairs. The two supplied patch caps apply to the intact determinant
and the grouped cofactor, respectively. -/
theorem physicalFieldRegularShortTreeRow_mass_le_of_patchCaps
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (out : Finset (Fin (2*G.modes)))
    (a : PhysicalFieldRegularAllocatedHistory D T e k G.modes)
    (u : a.Lifts hT) (hu : a.treeLength hT u < vacuumTreeSystole T / 4)
    {η P₀ Gl Gr : ℝ} (hη : 0 ≤ η) (hP₀ : 0 ≤ P₀) (_hGl₀ : 0 ≤ Gl) (_hGr₀ : 0 ≤ Gr) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let x := a.referenceSlot hT
    let xB b := x (bs b) + (u.val.1 (f.blackVertex b)).val
    let xW w := x (ws w) + (u.val.1 (f.whiteVertex w)).val
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)

    let q := firstTreeRoleCount role .fastBlack
    let Γ := rgPeriodLattice T.basis
    let P : Matrix (Fin q) (Fin q) ℂ := fun b w => physicalVacuumNativeSiteImage S O j (xB b) (xW w) 0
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
    ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ * P₀ ≤ Gl →
    (∀ b w : Fin (q-tree.toList.length),
      ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P w (Pi.single b 1)‖ * P₀ ≤ Gr) →
    let row := physicalFieldRegularShortTreeRow D β ξ hT G cut S O r j out a u
    Summable (fun u => ‖row u‖) ∧
      (∑' u, ‖row u‖) * P₀ ≤
        Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (‖physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * ∏ v, alloc v‖ * ∏ l, M l) *
          ((tree.toList.length : ℝ) * Gl +
            ((q-tree.toList.length : ℕ) : ℝ)^2 * ((∑' d, mass d) * Gr)) := by
  intro i word slots role f bs ws tree hist x xB xW C q Γ P alloc mass M hf hC hGl hGr row
  let E₀ := Fin (k+1)
  let L := a.Line
  let R := Fin (q-tree.toList.length)
  let Z := {g : Γ // g ≠ 0}
  let b := Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
    (‖physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * ∏ v, alloc v‖ * ∏ l, M l)
  let fr (u : E₀ ⊕ L ⊕ (R × R) × Z) : ℝ := ‖row u‖
  let image (b w : Fin q) (γ : Γ) :=
    physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w)) (torusFirstStep_periodModeEquiv T γ)
  have hv (v : E₀) : fr (.inl v) = 0 := by
    change ‖vacuumShortLiftChanges tree f.blackVertex f.whiteVertex hist
      (physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i) alloc C image u.val.1 (.inl v)‖ = 0
    rw [vacuumShortLiftChanges_endpoint_eq_zero, norm_zero]
  have hl := physicalFieldRegularShortTreeRow_line_le_of_fibreMass D β ξ hT G cut S O r e j out a u hu hη hf hC
  have hr := physicalFieldRegularShortTreeRow_residualMass_le_of_fibreMass
    D β ξ hT G cut S O r e j out a u hu hη hf
  have hMass (x : HexCoord) : 0 ≤ mass x := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hb : 0 ≤ b := mul_nonneg (Real.exp_nonneg _) (mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun l _ => tsum_nonneg fun _ => hMass _))
  have hLine (l : L) : fr (.inr (.inl l)) ≤
      b * ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ := by
    exact (hl l).trans_eq (mul_assoc _ _ _).symm
  have hRes (mark : R × R) : Summable (fun z : Z => fr (.inr (.inr (mark,z)))) ∧
      (∑' z : Z, fr (.inr (.inr (mark,z)))) ≤
        b * ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P mark.2 (Pi.single mark.1 1)‖ *
          ∑' d, mass d := by
    let d := Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4))
    let f₀ := ‖physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * ∏ v, alloc v‖ * ∏ l, M l
    let c₀ := ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P mark.2 (Pi.single mark.1 1)‖
    have he : d * (f₀ * c₀ * ∑' t, mass t) = b * c₀ * ∑' t, mass t := by
      change d * (f₀ * c₀ * ∑' t, mass t) = ((d*f₀)*c₀) * ∑' t, mass t
      rw [← mul_assoc d, ← mul_assoc d]
    exact ⟨(hr mark.1 mark.2).1,(hr mark.1 mark.2).2.trans_eq he⟩
  have hs : Summable (fun z : (R × R) × Z => fr (.inr (.inr z))) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun r => (hRes r).1,Summable.of_finite⟩
  have hLine' (l : L) : fr (.inr (.inl l)) * P₀ ≤ b * Gl :=
    (mul_le_mul_of_nonneg_right (hLine l) hP₀).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGl hb)
  have hRes' (r : R × R) :
      Summable (fun z : Z => fr (.inr (.inr (r,z))) * P₀) ∧
      (∑' z : Z, fr (.inr (.inr (r,z))) * P₀) ≤ b * ((∑' d, mass d) * Gr) := by
    let t := ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P r.2 (Pi.single r.1 1)‖
    refine ⟨(hRes r).1.mul_right P₀,?_⟩
    rw [tsum_mul_right]
    calc
      _ ≤ (b * t * ∑' d, mass d) * P₀ := mul_le_mul_of_nonneg_right (hRes r).2 hP₀
      _ = b * ((∑' d, mass d) * (t * P₀)) := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hGr r.1 r.2) (tsum_nonneg hMass)) hb
  have h := sum_short_marks (fun v => fr v * P₀) (fun _ => mul_nonneg (norm_nonneg _) hP₀)
    (fun v => by rw [hv v,zero_mul]) hLine' hRes'
  rw [tsum_mul_right] at h
  refine ⟨Summable.sum _ Summable.of_finite (Summable.sum _ Summable.of_finite hs), h.2.trans_eq ?_⟩
  change (Fintype.card L : ℝ) * (b * Gl) +
    (Fintype.card R : ℝ)^2 * (b * ((∑' d, mass d) * Gr)) =
      b * ((tree.toList.length : ℝ) * Gl +
        ((q-tree.toList.length : ℕ) : ℝ)^2 * ((∑' d, mass d) * Gr))
  simp only [L,R,PhysicalFieldRegularAllocatedHistory.Line,Fintype.card_fin,mul_add]
  congr 1 <;> ac_rfl
end TiltedIsing.Impl.RG.Packet3

