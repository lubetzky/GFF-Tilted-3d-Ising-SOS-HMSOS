-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualPhysicalSupportBounds
public import TiltedIsing.Impl.RG.TorusFirstTreesActualSpatialWords
import TiltedIsing.Impl.RG.FirstTreesPatternRooting
import Mathlib.Tactic

/-! # Spatial coefficient norms of original ordered torus inputs -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The norms of the original torus spatial coefficients have the
positive support-tree majorant of any chosen selected charts. The
conclusion includes the source-root and output-root estimates, with
all source locations present in both. -/
theorem torusFirstTrees_physicalSiteTuple_le
    {r d : ℕ} (T : RGTorusShape) (D : TorusFirstStepCutoff)
    (P : Fin (r+1) → RGTorusPattern T) (ch : ∀ v, TorusFirstTreesInputChart (P v))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (coef : Fin (r+1) → ℂ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (hdet : ∀ v, coef v ≠ 0 → ((ch v).patchMatrix D.cutoff.weights y).det ≠ 0)
    (Cg u : ℝ) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let support v := rgTorusPatternSupport (P v)
    let q := 2*s + ε
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (torusFirstStepActualFastPhysicalValue D.cutoff y) x z
    let input v := torusFirstTreesPhysicalSiteInput D y (c/Real.sqrt D.cutoff.d.1) (c*Real.sqrt D.cutoff.d.1)
      out (P v) (coef v)
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y) input)‖ *
        Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff Γm τ Cg u W B →
    let activity v := ENNReal.ofReal ((ch v).activity D y q (c * Real.exp q) (coef v) W B *
      Real.exp (2*s*(3*(support v).card)))
    let bound := firstTreePatternTupleWeight support activity k id
    (∑ U, ENNReal.ofReal (wt U)) ≤ bound ∧
      ∀ root : Fin (2*d), (∑ U, ENNReal.ofReal (if root ∈ U then wt U else 0)) ≤
        bound * ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support v,
          Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1)) := by
  intro Γ Γm τ support q k input wt W B hrep activity bound
  let ST v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b (P v)
    (ch v).selected (ch v).black_range (ch v).white_range
  let e := torusFirstTreesPhysicalExternalVector ST D y (c/Real.sqrt D.cutoff.d.1)
    (c*Real.sqrt D.cutoff.d.1) out
  let wt' (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
    (gaussianCovarianceJointCumulant (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
      (fun v => coef v • firstTreePatchFullInput e v))‖ *
        Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
  have he : wt = wt' := by
    funext U
    exact congrArg (· * Real.exp (s*torusFirstTreesQuotientTreeLength Γ Prod.fst
      (marks ∪ U.image out))) (torusFirstTrees_physicalSiteCumulant_norm_eq D y (c/Real.sqrt D.cutoff.d.1)
        (c*Real.sqrt D.cutoff.d.1) out P ch coef U)
  rw [he]
  have h := torusFirstTrees_actualPhysicalSupportBounds T D (fun v => (ch v).a)
    (fun v => (ch v).b) P (fun v => (ch v).selected) (fun v => (ch v).black_range)
    (fun v => (ch v).white_range) (fun v => (ch v).patch_chart) y hy0 hy1 hy2 s ε c hs hε hc
    coef out marks hmarks Cg u hdet W B hrep
  let trees := ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge k (support (firstTreeLabelledParent F j)) (support j.succ)
  have hb : bound = (∏ v, activity v) * trees := by
    unfold bound firstTreePatternTupleWeight firstTreePatternUnrootedTerm trees
    rw [Finset.mul_sum]
    rfl
  rw [hb]
  exact h

end TiltedIsing.Impl.RG
