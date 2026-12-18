-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalExternalFields
public import TiltedIsing.Impl.RG.TorusFirstTreesMarkedProfile
import Mathlib.Tactic

/-! # Reserved external costs for the actual marked torus cumulants -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge Dimers Grassmann

/-- Cost of the original white row or the selected black stencil,
including the increase from the unit in the stretched distance. -/
@[expose] noncomputable def torusFirstTreesPhysicalExternalBudget
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW a : ℝ) (x : FirstTreePatchLabel n) : ℝ :=
  let Γ := torusFirstStepModePeriodLattice T
  let τ := (torusFirstStepOrientationCharacter y)⁻¹
  let f := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0
  let g := firstBalanceBlackKernel (S x.1.1) D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) x.1.2
  if x.2 then rW * Real.exp a * firstStepTorusWeightedNorm Γ a
    (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype) f)
  else rB * Real.exp a * firstStepTorusWeightedNorm Γ a
    (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype) g)

/-- The actual selected external vectors satisfy the same budget for the
unpinned sum and the reserved spatial bound for any pinned output. -/
theorem torusFirstTrees_actualExternal_markedBudgets
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (D : TorusFirstStepCutoff) (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (hcharts : ∀ v (p : Fin (t v)), ∃ V₀ : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V₀ : Set HexCoord) ∪ (V₀.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, (S v).patch i = some p → (S v).black i ∈ V₀ ∧ (S v).white i ∈ V₀)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (rB rW : ℝ) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (s ε : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) :
    let Γ := rgPeriodLattice T.basis
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    let budget (x : FirstTreePatchLabel n) := torusFirstTreesPhysicalExternalBudget (T := T) S D y
      rB rW (2*s + ε) x
    let cost (x : FirstTreePatchLabel n) (j : Fin (2*d)) :=
      torusFirstTreesQuotientEdgeCost Γ (torusFirstTreesSelectedSite Γ S x).1 (out j).1
    (∀ x, 0 ≤ budget x) ∧
      (∀ x, (∑ j, ‖torusFirstTreesTransformExternal K e x j‖ * Real.exp (2*s*cost x j)) ≤ budget x) ∧
      ∀ x j, ‖torusFirstTreesTransformExternal K e x j‖ * Real.exp (2*s*cost x j) ≤
        budget x * Real.exp (-ε * cost x j) := by
  classical
  intro Γ ST K e budget cost
  let q := 2*s+ε
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hrow (x : FirstTreePatchLabel n) :
      (∑ j, ‖torusFirstTreesTransformExternal K e x j‖ * Real.exp (q * cost x j)) ≤ budget x := by
    by_cases hx : x.2 = true
    · have hc : (torusFirstTreesSelectedSite Γ S x).1 = ((ST x.1.1).white x.1.2).val.1 := by
        unfold torusFirstTreesSelectedSite firstTreePatchLabelPosition
        rw [if_pos hx]
        simp [Γ, ST, firstTreePatchWhitePosition, firstTreePatchVertexEquiv,
          selectedPatchFourierCoord, whiteVertex, torusEntropyPatches_quotientPatchSupport]
      simpa only [cost, hc, budget, torusFirstTreesPhysicalExternalBudget, hx, ite_true]
        using torusFirstTrees_actualWhiteExternalRow ST D y rB rW hrW out K x hx q hq
    · have hx' : x.2 = false := Bool.eq_false_iff.mpr hx
      have hb (V₀ : Finset HexCoord)
          (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
            ((V₀ : Set HexCoord) ∪ (V₀.biUnion (fun x => Finset.univ.image
              (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
          (hmem : ∀ p, (S x.1.1).patch x.1.2 = some p → ∀ i, (S x.1.1).patch i = some p →
            (S x.1.1).black i ∈ V₀ ∧ (S x.1.1).white i ∈ V₀) :
          (∑ j, ‖torusFirstTreesTransformExternal K e x j‖ * Real.exp (q * cost x j)) ≤ budget x := by
        simpa only [cost, budget, torusFirstTreesPhysicalExternalBudget, hx', ite_false, Bool.false_eq_true]
          using torusFirstTrees_actualBlackExternalRow D a b P S hB hW y hy0 hy1 hy2 rB rW hrB out x hx'
            q hq V₀ hchart hmem
      cases hp : (S x.1.1).patch x.1.2 with
      | none => exact hb ∅ (by simp) (by simp [hp])
      | some p =>
        obtain ⟨V₀, hchart, hmem⟩ := hcharts x.1.1 p
        exact hb V₀ hchart (fun p' hp' i hi => by
          have he : p = p' := Option.some.inj (hp.symm.trans hp')
          subst p'
          exact hmem i hi)
  refine ⟨fun x => (Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hrow x), ?_, ?_⟩
  · intro x
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hrow x)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by dsimp [q]; linarith)
      (Real.sqrt_nonneg _)
  · intro x j
    exact torusFirstTrees_pin_le_of_reservedExternalRow (cost x)
      (torusFirstTreesTransformExternal K e x) (2*s) ε (budget x) (hrow x) j

/-- Regroup the actual physical leg and Gram budgets by input. The
factor from the stretched distance is absorbed by the degree weight. -/
theorem torusFirstTrees_actualBudgets_product
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (D : TorusFirstStepCutoff) (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (y : Fin 3 → ℂ) (a c : ℝ) (hc : 0 ≤ c)
    (coef det : V → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let d := D.cutoff.d.1
    ∀ (W : HexCoord → TorusFirstStepCorrectGramSpace Γ τ)
      (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ),
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let f (x : FirstTreePatchLabel n) :=
      torusFirstTreesPhysicalExternalBudget (T := T) S D y (c / Real.sqrt d) (c * Real.sqrt d) a x +
        if x.2 then max 1 ‖W (torusFirstStepModeCoordinates (-(S x.1.1).white x.1.2))‖
        else max 1 ‖B (firstNodePatchForm (S x.1.1) D.cutoff.weights x.1.2)‖
    (∏ i, ‖coef i / det i‖) * (∏ j, f (label j)) =
      ∏ i, torusFirstTrees_fatChartEnvelope D.cutoff Γ τ D.profile d a
        (c * Real.exp a) (S i) (coef i) (det i) W B := by
  intro Γ τ d W B label f
  let θ := τ.compAddMonoidHom Γ.subtype
  let whiteCost := torusFirstTrees_fatWhiteCost Γ θ D.cutoff.weights D.profile d a (c * Real.exp a)
  let blackCost (i : V) := torusFirstTrees_fatBlackCost Γ θ D.cutoff.weights D.profile d a
    (c * Real.exp a) (S i)
  have hw : 0 ≤ whiteCost := by
    unfold whiteCost torusFirstTrees_fatWhiteCost firstStepTorusWeightedNorm
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hb (i : V) (j : Fin (n i)) : 0 ≤ blackCost i j := by
    unfold blackCost torusFirstTrees_fatBlackCost firstStepTorusWeightedNorm
    exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) (Real.sqrt_nonneg _)
  have hfw (i : V) (j : Fin (n i)) : f (⟨i,j⟩,true) =
      whiteCost + max 1 ‖W (selectedPatchFourierCoord (-(S i).white j))‖ := by
    let E := firstStepTorusWeightedNorm Γ a (infraredTwistedPeriodization Γ θ
      (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*d) 0))
    let N := max 1 ‖W (selectedPatchFourierCoord (-(S i).white j))‖
    change c * Real.sqrt d * Real.exp a * E + N = c * Real.exp a * Real.sqrt d * E + N
    ring
  have hfb (i : V) (j : Fin (n i)) : f (⟨i,j⟩,false) =
      blackCost i j + max 1 ‖B (firstNodePatchForm (S i) D.cutoff.weights j)‖ := by
    let E := firstStepTorusWeightedNorm Γ a (infraredTwistedPeriodization Γ θ
      (firstBalanceBlackKernel (S i) D.cutoff.weights D.profile.toFun (2*d) j))
    let N := max 1 ‖B (firstNodePatchForm (S i) D.cutoff.weights j)‖
    change c / Real.sqrt d * Real.exp a * E + N = (c * Real.exp a * E) / Real.sqrt d + N
    ring
  change (∏ i, ‖coef i / det i‖) * (∏ j, f (firstTreeInputSlotLabel (firstTreePatchWord n) j)) = _
  rw [firstTreeSlotProduct_labels, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [firstTreePatchWord, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, hfw, hfb, torusFirstTrees_fatChartEnvelope, firstNodeCompletedEnvelope]
  congr 1
  change (∏ j, (whiteCost + max 1 ‖W (selectedPatchFourierCoord (-(S i).white j))‖)) *
    (∏ j, (blackCost i j + max 1 ‖B (firstNodePatchForm (S i) D.cutoff.weights j)‖)) =
      (∏ j, max 1 (whiteCost + max 1 ‖W (selectedPatchFourierCoord (-(S i).white j))‖)) *
      (∏ j, max 1 (blackCost i j + max 1 ‖B (firstNodePatchForm (S i) D.cutoff.weights j)‖))
  have hmax (b k : ℝ) (hb : 0 ≤ b) : max 1 (b + max 1 k) = b + max 1 k :=
    max_eq_right ((le_max_left 1 k).trans (le_add_of_nonneg_left hb))
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => (hmax whiteCost _ hw).symm)
    (Finset.prod_congr rfl fun j _ => (hmax (blackCost i j) _ (hb i j)).symm)

end TiltedIsing.Impl.RG
