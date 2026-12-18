-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedSiteTuples
public import TiltedIsing.Impl.RG.TorusFirstTreesSourceSaturation
import Mathlib.Tactic

/-! # The actual interaction and free-source torus tuple bound -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Dimers Grassmann

/-- Exact original connected coefficient at a chosen source value. The
same labelled tuple and exterior output are used in the Taylor series. -/
@[expose] noncomputable def torusFirstTreesActualSiteTupleCoefficient
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2*d))) : ℂ :=
  (monomialBasis d).coord U (gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
    (fun v => torusFirstTreesPhysicalSiteInput D y (c/Real.sqrt D.cutoff.d.1)
      (c*Real.sqrt D.cutoff.d.1) out (torusFirstTreesInputPattern (p v))
      (base (p v) * torusFirstTreesInputSourceFactor A (p v))))

/-- For every original connected tuple, the thin and fat charts give
the interaction budget and the ordinary chart handles each free-source
edge with its own scalar increment. -/
theorem torusFirstTrees_actualCombinedSiteTuple_le
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    {r d : ℕ} (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ)
    (hξ : ξ ∈ D.parameterRange) (hT : T ∈ D.tori) (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (cut : TorusFirstStepCutoff)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (A : RGTorusEdgeOrbit T → ℂ) (L : ℝ) (hL : 1 ≤ L)
    (p : Fin (r+1) → TorusFirstTreesInput T F)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ torusFirstTreesInputSupport (p i))
    (Cg u : ℝ) :
    let w := cut.cutoff.weights
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    let q := 2*s + ε
    let ordinary P := TorusFirstTreesInputChart.ordinary P
    let thinCoef P := rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P *
      rgTorusPatternSourceMultiplier P A
    let fatCoef P := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
      rgTorusPatternSourceMultiplier P A
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (torusFirstStepActualFastPhysicalValue cut.cutoff y) x z
    let wt (U : Finset (Fin (2*d))) := ‖torusFirstTreesActualSiteTupleCoefficient cut y c out p
        (torusFirstTreesInputBaseScalar D β ξ hT w y) A U‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    (∀ P, ((fatChart P).patchMatrix w y).det ≠ 0) →
    ∀ W B, TorusFirstStepCorrectGramRepresentation cut.cutoff Γm τ Cg u W B →
    (∀ (P : RGTorusPattern T) (z : ℂ), (ordinary P).activity cut y q (c * Real.exp q) z W B ≤
      ‖z‖ * L^(2*rgTorusPatternSize P)) →
    let thin P := ENNReal.ofReal ((ordinary P).activity cut y q (c*Real.exp q) (thinCoef P) W B)
    let fat P := ENNReal.ofReal ((fatChart P).activity cut y q (c*Real.exp q) (fatCoef P) W B)
    let interaction P := (thin P + fat P) *
      ENNReal.ofReal (Real.exp (2*s*(3*(rgTorusPatternSupport P).card)))
    let free := ENNReal.ofReal (L^2 * Real.exp (12*s))
    let bound := firstTreePatternTupleWeight support (torusFirstTreesCombinedActivity w y A interaction free) k p
    (∑ U, ENNReal.ofReal (wt U)) ≤ bound ∧
      ∀ root : Fin (2*d), (∑ U, ENNReal.ofReal (if root ∈ U then wt U else 0)) ≤
        bound * ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support (p v),
          Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1)) := by
  intro w Γ Γm τ support q ordinary thinCoef fatCoef k wt hdet W B hrep ho thin fat interaction free bound
  let pat (v : Fin (r+1)) := torusFirstTreesInputPattern (p v)
  let choose (b : Bool) (x : TorusFirstTreesInput T F) : TorusFirstTreesInputChart
      (torusFirstTreesInputPattern x) :=
    match x with
    | .inl P => if b then ordinary P else fatChart P
    | .inr e => ordinary (torusFirstTreesFreeSourcePattern e.val)
  let ch (b : Bool) (v : Fin (r+1)) := choose b (p v)
  let coefChoice (b : Bool) (x : TorusFirstTreesInput T F) : ℂ :=
    match x with
    | .inl P => if b then thinCoef P else fatCoef P
    | .inr e => if b then rgBerezinEdgeCoefficient T w y e.val * (Complex.exp (A e.val)-1) else 0
  let coef (b : Bool) (v : Fin (r+1)) := coefChoice b (p v)
  have hscalar (v : Fin (r+1)) : coef true v + coef false v =
      torusFirstTreesInputBaseScalar D β ξ hT w y (p v) * torusFirstTreesInputSourceFactor A (p v) := by
    cases hp : p v with
    | inl P =>
      simp only [coef, coefChoice, hp, ite_true, Bool.false_eq_true, ite_false, thinCoef, fatCoef,
        torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor, ← add_mul]
      congr 1
      unfold rgTorusLabelledCoefficient rgTorusLabelledThinCoefficient rgTorusLabelledFatCoefficient
      rw [C.torus_fat_part_definition T hT P, C.torus_thin_part_definition T hT P]
      simp [rgSplitFatCoefficient]
      ring
    | inr e => simp [coef, coefChoice, hp, torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor]
  have hsub v : rgTorusPatternSupport (pat v) = support (p v) := torusFirstTrees_inputPattern_support (p v)
  have hdet' b v (_ : coef b v ≠ 0) : ((ch b v).patchMatrix w y).det ≠ 0 := by
    have ho' (P : RGTorusPattern T) : ((ordinary P).patchMatrix w y).det ≠ 0 := by
      dsimp only [ordinary]
      rw [TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact one_ne_zero
    have hd (a : TorusFirstTreesInput T F) : ((choose b a).patchMatrix w y).det ≠ 0 := by
      cases b <;> cases a with
      | inl P => first | exact hdet P | exact ho' P
      | inr e => exact ho' (torusFirstTreesFreeSourcePattern e.val)
    exact hd (p v)
  have h := torusFirstTrees_physicalSiteTuple_split_le T cut pat ch coef y hy0 hy1 hy2 s ε c hs hε hc
    out marks (fun x hx => by
      obtain ⟨i, hi⟩ := hmarks x hx
      exact ⟨i, (hsub i).symm ▸ hi⟩) hdet' Cg u W B hrep
  dsimp only at h
  simp_rw [hscalar, hsub] at h
  let cost (b : Bool) (v : Fin (r+1)) := ENNReal.ofReal
    ((ch b v).activity cut y q (c*Real.exp q) (coef b v) W B *
      Real.exp (2*s*(3*(support (p v)).card)))
  let costAt (b : Bool) (x : TorusFirstTreesInput T F) := ENNReal.ofReal
    ((choose b x).activity cut y q (c*Real.exp q) (coefChoice b x) W B *
      Real.exp (2*s*(3*(support x).card)))
  have hlocal' (x : TorusFirstTreesInput T F) : costAt true x + costAt false x ≤
      torusFirstTreesCombinedActivity w y A interaction free x := by
    cases x with
    | inl P =>
      let f := (ordinary P).activity cut y q (c*Real.exp q) (thinCoef P) W B
      let g := (fatChart P).activity cut y q (c*Real.exp q) (fatCoef P) W B
      let E := Real.exp (2*s*(3*(rgTorusPatternSupport P).card))
      change ENNReal.ofReal (f*E) + ENNReal.ofReal (g*E) ≤
        (ENNReal.ofReal f + ENNReal.ofReal g) * ENNReal.ofReal E
      have hf : 0 ≤ f := by
        unfold f TorusFirstTreesInputChart.activity torusFirstTrees_fatChartEnvelope firstNodeCompletedEnvelope
        positivity
      have hg : 0 ≤ g := by
        unfold g TorusFirstTreesInputChart.activity torusFirstTrees_fatChartEnvelope firstNodeCompletedEnvelope
        positivity
      rw [ENNReal.ofReal_mul hf, ENNReal.ofReal_mul hg, add_mul]
    | inr e =>
      let P := torusFirstTreesFreeSourcePattern e.val
      let z := rgBerezinEdgeCoefficient T w y e.val * (Complex.exp (A e.val)-1)
      let E := Real.exp (2*s*(3*(rgTorusEdgeOrbitSupport e.val).card))
      change ENNReal.ofReal ((ordinary P).activity cut y q (c*Real.exp q) z W B * E) +
        ENNReal.ofReal ((ordinary P).activity cut y q (c*Real.exp q) 0 W B * E) ≤
          free * ENNReal.ofReal ‖z‖
      have hz : (ordinary P).activity cut y q (c*Real.exp q) 0 W B = 0 := by
        simp [TorusFirstTreesInputChart.activity, torusFirstTrees_fatChartEnvelope]
      rw [hz, zero_mul, ENNReal.ofReal_zero, add_zero]
      apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (ho P z) (Real.exp_pos _).le)).trans_eq
      dsimp only [P, E]
      rw [torusFirstTrees_freeSourcePattern_size, show 2*1 = 2 by decide]
      have hcard : (rgTorusEdgeOrbitSupport e.val).card = 2 := by
        rw [← torusFirstTrees_freeSourcePattern_support, rgTorusPatternSupport_card,
          torusFirstTrees_freeSourcePattern_size]
      rw [hcard]
      unfold free
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ L^2 * Real.exp (12*s))]
      congr 1
      push_cast
      ring
  have hlocal v : cost true v + cost false v ≤
      torusFirstTreesCombinedActivity w y A interaction free (p v) := hlocal' (p v)
  have hb : firstTreePatternTupleWeight (fun v => support (p v))
      (fun v => cost true v + cost false v) k id ≤ bound := by
    unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm bound
    apply Finset.sum_le_sum
    intro T _
    apply mul_le_mul_of_nonneg_right _ bot_le
    exact Finset.prod_le_prod' (fun v _ => hlocal v)
  refine ⟨h.1.trans hb, fun root => (h.2 root).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hb bot_le

end TiltedIsing.Impl.RG
