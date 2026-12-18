-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortHistoryMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusPatch
import Mathlib.Tactic

/-! # The full endpoint patch price for the short matched rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped InnerProductSpace

/-- The full projected patch determinant is retained while summing
the short marks at one history. The torus determinant controls the
selected-line marks. The torus/plane cofactor controls the residual
entry marks. Both have the same product of quotient line masses. -/
theorem physicalVacuumRegularShortTreeRow_mass_mul_patch_le_of_stencilMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (u : a.Lifts hT) (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ)
    (hshort : a.treeLength hT u < vacuumTreeSystole T / 4) :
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
    let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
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
    let mass (d : HexCoord) := firstIntegrationSpatialWeight μ d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
    let massLine (l : a.Line) := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (torusFirstStepModeCoordinates (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
        torusFirstStepModeCoordinates (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)))
    let reference := vacuumRegularLiftReference D T hT e a.1 a.2.1
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (reference.endpoint v)
    let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (reference.endpoint v) (reference.embedded v)
    let Kdet := ∏ v, ‖(rgTorusPatchMatrix (patchT v)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let missing := ∑ v, Fintype.card (patch v).2.2.Residual
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable mass → (∑' x, mass x) ≤ M →
    (∀ b w, HasSum (physicalVacuumNativeSiteImage S O j (xB b) (xW w)) (C b w)) →
    let price := 4 * Real.exp 4
    let cap := (Real.exp (2*η*q) * (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
      price^tree.toList.length
    let row := physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a u
    Summable (fun u => ‖row u‖) ∧
      (∑' u, ‖row u‖) * Kdet ≤
        Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (‖physicalVacuumOrderSign (m+1) i * ∏ v, alloc v‖ * ∏ l, massLine l) *
          (((tree.toList.length : ℝ) + ((q-tree.toList.length : ℕ) : ℝ)^2 * (M * price)) * cap) := by
  intro i word slots role f bs ws tree hist x xB xW C q Γ P alloc mass massLine reference patch patchT
    Kdet missing symbol χs hSpec hmass hf hM hC price cap row
  have hdet₀ : 0 ≤ Kdet := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hprice : 0 ≤ price := by unfold price; positivity
  have hcap : 0 ≤ cap := by unfold cap; positivity
  have hle (x : HexCoord) : ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖ ≤ mass x :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hμ.le (Real.sqrt_nonneg _)))
  have hs := hf.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hPlane := (hs.tsum_le_tsum hle hf).trans hM
  have hUnmixed := physicalVacuumRegularTorusTreeResidual_mul_patch_le_of_stencilMass
    D hT G cut S O weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j a L Pmatch fat
    hy₀ hy₁ hy₂ hη hA₀ hA₀η hM₀ hSpec hmass
  have hG : ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ * Kdet ≤ cap := by
    have hExp : Real.exp (η*q) ≤ Real.exp (2*η*q) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hη.le (Nat.cast_nonneg q)]
    have hPower : 1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M) ≤
        1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg M]) hη.le) (by positivity)
    refine hUnmixed.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hprice _))
    exact mul_le_mul hExp (pow_le_pow_left₀ (by positivity) hPower _) (by positivity) (Real.exp_nonneg _)
  have hCof (b w : Fin (q-tree.toList.length)) :
      ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P w (Pi.single b 1)‖ * Kdet ≤ cap*price := by
    let n := q-tree.toList.length-1
    have hn : n+1 = q-tree.toList.length := by have := b.isLt; dsimp only [n]; omega
    let b' := b.cast hn.symm
    let w' := w.cast hn.symm
    have hb : b'.cast hn = b := Fin.ext rfl
    have hw : w'.cast hn = w := Fin.ext rfl
    let P' : Matrix (Fin q) (Fin q) ℂ := fun b w =>
      physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w))
        (torusFirstStep_periodModeEquiv T (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex w)))
    have he : P' = P := by
      ext b w
      exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j (x (bs b)) (x (ws w)) _ _
    have hc := physicalVacuumFirstChange_regularResidual_patchCofactor_of_stencilMass
      D hT G cut S O weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j a u L Pmatch fat
      hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hSpec hs hPlane hmass hn b' w'
    change ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P'
      (w'.cast hn) (Pi.single (b'.cast hn) 1)‖ * Kdet ≤ _ at hc
    rw [he,hb,hw] at hc
    exact hc.trans_eq (by simp only [cap, price, pow_succ, mul_assoc] <;> rfl)
  obtain ⟨hS,hbound⟩ := physicalVacuumRegularShortTreeRow_mass_le_of_patchCaps
    D β ξ hT G cut S O r e j a u hshort hμ.le hdet₀ hcap (mul_nonneg hcap hprice) hf hC hG hCof
  have hline (l : a.Line) : 0 ≤ massLine l := tsum_nonneg fun _ =>
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hFactor : 0 ≤ Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      (‖physicalVacuumOrderSign (m+1) i * ∏ v, alloc v‖ * ∏ l, massLine l) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun l _ => hline l))
  refine ⟨hS,hbound.trans (mul_le_mul_of_nonneg_left ?_ hFactor)⟩
  calc
    _ ≤ (tree.toList.length : ℝ) * cap +
        ((q-tree.toList.length : ℕ) : ℝ)^2 * (M * (cap*price)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (mul_nonneg hcap hprice))
        (sq_nonneg _))
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3

