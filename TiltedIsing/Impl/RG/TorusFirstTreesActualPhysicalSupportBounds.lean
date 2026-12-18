-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalExternalBudgets
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalSourceComparison
import TiltedIsing.Impl.RG.TorusFirstTreesSelectedPinSlots
import Mathlib.Tactic

/-! # The actual finite torus connected coefficients and positive tree sum -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Dimers Grassmann

/-- The actual physical quotient cumulant has the selected chart
support-tree majorant for both kinds of roots. The source marks can
retain every input site, so the same inequality controls the full
footprint for the spatial tail. -/
theorem torusFirstTrees_actualPhysicalSupportBounds
    {r d : ℕ} {n t : Fin (r+1) → ℕ}
    (T : RGTorusShape) (D : TorusFirstStepCutoff)
    (a b : Fin (r+1) → ℝ) (P : Fin (r+1) → RGTorusPattern T)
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
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (coef : Fin (r+1) → ℂ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (Cg u : ℝ) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let support v := rgTorusPatternSupport (P v)
    let g := torusFirstStepActualFastPhysicalValue D.cutoff y
    let C := torusFirstTreesPhysicalPatchCovariance ST D.cutoff y
    let rB := c / Real.sqrt D.cutoff.d.1
    let rW := c * Real.sqrt D.cutoff.d.1
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant C (fun v => coef v • firstTreePatchFullInput e v))‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    let q := 2*s + ε
    let profile (root : Fin (2*d)) (x : FirstTreePatchLabel n) :=
      Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ (torusFirstTreesSelectedSite Γ S x).1 (out root).1)
    (∀ v, coef v ≠ 0 → (K v).det ≠ 0) →
    ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff Γm τ Cg u W B →
    let activity (v : Fin (r+1)) :=
      ENNReal.ofReal (torusFirstTrees_fatChartEnvelope D.cutoff Γm τ D.profile D.cutoff.d.1 q
        (c * Real.exp q) (S v) (coef v) (K v).det W B *
          Real.exp (2*s*(3*(support v).card)))
    let trees := ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge (fun x z => 2*torusFirstTreesStencilEdge Γ (2*s) g x z)
        (support (firstTreeLabelledParent F j)) (support j.succ)
    (∑ U, ENNReal.ofReal (wt U)) ≤ (∏ v, activity v) * trees ∧
      ∀ root : Fin (2*d), (∑ U, ENNReal.ofReal (if root ∈ U then wt U else 0)) ≤
        (∏ v, activity v) * trees *
          ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support v,
            Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1)) := by
  intro Γ Γm τ ST K support g C rB rW e label wt q profile hdet W B hrep activity trees
  let ext := torusFirstTreesPhysicalExternalBudget (T := T) S D y rB rW q
  let cost (x : FirstTreePatchLabel n) := ext x +
    if x.2 then max 1 ‖W (torusFirstStepModeCoordinates (-(S x.1.1).white x.1.2))‖
    else max 1 ‖B (firstNodePatchForm (S x.1.1) D.cutoff.weights x.1.2)‖
  obtain ⟨hext, hleg, hmark⟩ :=
    torusFirstTrees_actualExternal_markedBudgets D a b P S hB hW hcharts y hy0 hy1 hy2 rB rW
      (by dsimp [rB]; positivity) (by dsimp [rW]; positivity) out s ε hs hε
  let X := ∏ v, ‖coef v / (K v).det‖
  let Y := ∏ j, cost (label j)
  let Z := Real.exp (2*s*(3*∑ i, ((support i).card : ℝ)))
  have hX : 0 ≤ X := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hY : 0 ≤ Y := by
    apply Finset.prod_nonneg
    intro i _
    dsimp only [cost]
    split <;> exact add_nonneg (hext _) (by positivity)
  have hZ : 0 ≤ Z := (Real.exp_pos _).le
  have hgroup : ENNReal.ofReal X * ENNReal.ofReal (Y * Z) = ∏ v, activity v := by
    rw [← ENNReal.ofReal_mul hX, ← mul_assoc]
    let env (v : Fin (r+1)) := torusFirstTrees_fatChartEnvelope D.cutoff Γm τ D.profile D.cutoff.d.1 q
      (c * Real.exp q) (S v) (coef v) (K v).det W B
    change ENNReal.ofReal ((X * Y) * Z) = _
    have hXY : X * Y = ∏ v, env v :=
      torusFirstTrees_actualBudgets_product (T := T) D S y q c hc coef (fun v => (K v).det) W B
    rw [hXY]
    have hZ' : Z = ∏ v, Real.exp (2*s*(3*(support v).card)) := by
      rw [← Real.exp_sum]
      unfold Z
      congr 1
      simp only [Finset.mul_sum]
    rw [hZ', ← Finset.prod_mul_distrib]
    apply ENNReal.ofReal_prod_of_nonneg
    intro v _
    unfold env torusFirstTrees_fatChartEnvelope firstNodeCompletedEnvelope
    positivity
  constructor
  · have h := torusFirstTrees_physicalCumulant_sourceInput_le_of_budgets T D a b P S hB hW hcharts
      y hy0 hy1 hy2 s hs coef e out marks hmarks ext hext Cg u hdet hleg W B hrep
    change _ ≤ ENNReal.ofReal X * (ENNReal.ofReal (Y * Z) * trees) at h
    rwa [← mul_assoc, hgroup] at h
  · intro root
    have hp j : 0 ≤ profile root j := (Real.exp_pos _).le
    have h := torusFirstTrees_physicalCumulant_output_le_with_source_marks_of_budgets T D a b P S
      hB hW hcharts y hy0 hy1 hy2 s hs coef e out root marks hmarks ext hext (profile root) hp Cg u
      hdet hleg (fun j => hmark j root) W B hrep
    let L := ∑ j, profile root (label j)
    change _ ≤ ENNReal.ofReal X * (ENNReal.ofReal ((Y * Z) * L) * trees) at h
    rw [ENNReal.ofReal_mul (mul_nonneg hY hZ)] at h
    have hmove :
        ENNReal.ofReal X * ((ENNReal.ofReal (Y * Z) * ENNReal.ofReal L) * trees) =
          (ENNReal.ofReal X * ENNReal.ofReal (Y * Z)) * trees * ENNReal.ofReal L := by
      ac_rfl
    rw [hmove, hgroup] at h
    refine h.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le)
    have hV v := torusFirstTrees_physicalPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    exact torusFirstTrees_selectedPin_sum_le Γ S support (fun v => (hV v).1) (fun v => (hV v).2)
      (fun x => Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1))
      (fun _ => (Real.exp_pos _).le)

end TiltedIsing.Impl.RG
