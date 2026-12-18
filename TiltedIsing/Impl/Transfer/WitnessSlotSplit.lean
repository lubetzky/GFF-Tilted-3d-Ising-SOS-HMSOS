-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedTorusExpansion
public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedSiteTuples
import Mathlib.Tactic

/-! # Thin/fat slot splits and the per-tuple Gram/patch bound with marked slots

The proof of `prop:witness-first-integration` (the proof of Proposition 5.46 [`prop:witness-first-integration`]): "`it:rg-marked,rem:rg-sources` give its `thin` and `fat` envelopes and their rooted counts. The patch and Gram bounds of `eq:node-envelope,thm:torus-first-step`, using the original Kasteleyn operator at the moving cutoff, thus give `Ce^{-pm}` after summing marked nodes of size `m`"

* `WitnessSlotSplit`: the thin/fat split of the ordinary and of the marked coefficient of every torus
  pattern, with the chart used for each fat part (the thin parts use the ordinary chart), as in the
  first step (`TorusFirstTreesSpatialChartRates`); the marked parts vanish off the root `x`
  (`envelopes_vanish` of (W));
* `witnessChartPlace`: the positive activity of one slot, the completed leg-and-Gram product
  (`TorusFirstTreesInputChart.activity`) with the internal traversal reserve `e^{6s|S(P)|}`;
* `witnessSelectedTuple_le`: for a tuple `p` of patterns and a set `S` of marked slots, the weighted sum of
  the coordinates of the joint cumulant with coefficients `b` on `S` and `a` off `S` is at most the
  support-tree weight with the marked activities on `S` — the per-tuple bound
  `torusFirstTrees_physicalSiteTuple_split_le`, applied per slot;
* `markedTupleWeight_eq_sum_slots`, `witnessSlotCumulant_zero_of_not_mem`: algebra for the one-marked
  kernel.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

/-- The thin/fat split of the ordinary and marked coefficients of every torus pattern, with the charts
of the fat parts. -/
structure WitnessSlotSplit {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) where
  /-- Thin part of the ordinary coefficient. -/
  ordT : RGTorusPattern T → ℂ
  /-- Fat part of the ordinary coefficient. -/
  ordF : RGTorusPattern T → ℂ
  /-- Thin part of the marked coefficient. -/
  mkT : RGTorusPattern T → ℂ
  /-- Fat part of the marked coefficient. -/
  mkF : RGTorusPattern T → ℂ
  /-- Chart of the ordinary fat part. -/
  ordChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P
  /-- Chart of the marked fat part. -/
  mkChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P
  ord_eq : ∀ P, ordT P + ordF P = witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P
  mk_eq : ∀ P, mkT P + mkF P = witnessMarkedCoef D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y P
  mk_root : ∀ P, x ∉ rgTorusPatternSupport P → mkT P = 0 ∧ mkF P = 0
  ord_det : ∀ P, ordF P ≠ 0 → ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0
  mk_det : ∀ P, mkF P ≠ 0 → ((mkChart P).patchMatrix cut.cutoff.weights y).det ≠ 0

/-- The positive activity of one slot with chart `ch` and coefficient `z`: the completed
leg-and-Gram product at exponent `q = 2s + ε`, times the internal traversal reserve. -/
def witnessChartPlace {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s ε c : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    {P : RGTorusPattern T} (ch : TorusFirstTreesInputChart P) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (ch.activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε)) z W B *
    Real.exp (2 * s * (3 * (rgTorusPatternSupport P).card)))

namespace WitnessSlotSplit

variable {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds D}
  {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} {T : RGTorusShape}
  {hT : T ∈ D.tori} {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s' : ℕ} {hs' : 1 ≤ s'}
  {cut : TorusFirstStepCutoff} {y : Fin 3 → ℂ}

/-- The ordinary activity of a pattern: thin part on the ordinary chart plus fat part on its chart. -/
def ordPlace (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y) (s ε c : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (P : RGTorusPattern T) : ℝ≥0∞ :=
  witnessChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P) (sp.ordT P) +
    witnessChartPlace cut y s ε c W B (sp.ordChart P) (sp.ordF P)

/-- The marked activity of a pattern: thin part on the ordinary chart plus fat part on its chart. -/
def markPlace (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y) (s ε c : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (P : RGTorusPattern T) : ℝ≥0∞ :=
  witnessChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P) (sp.mkT P) +
    witnessChartPlace cut y s ε c W B (sp.mkChart P) (sp.mkF P)

end WitnessSlotSplit

/-- The pattern support is nonempty. -/
theorem rgTorusPatternSupport_nonempty' {T : RGTorusShape} (P : RGTorusPattern T) :
    (rgTorusPatternSupport P).Nonempty := by
  obtain ⟨⟨z, hz⟩⟩ := (isConnectedRGPartialMatching_of_pattern P).2.nonempty
  exact ⟨z, Finset.mem_coe.mp hz⟩

/-- The one-marked tuple weight is the sum over the marked slot. -/
theorem markedTupleWeight_eq_sum_slots {m : ℕ} (α β : Fin m → ℂ) :
    markedTupleWeight α β = ∑ j, ∏ v, (if v ∈ ({j} : Finset (Fin m)) then β v else α v) := by
  unfold markedTupleWeight
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.coeFn_mk, markedSubsetTerm, Finset.prod_singleton,
    Finset.mem_singleton]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_pos rfl,
    Finset.sdiff_singleton_eq_erase]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [if_neg (Finset.ne_of_mem_erase hv)]

/-- A tuple whose marked slot misses the root has zero cumulant. -/
theorem witnessSlotCumulant_zero_of_not_mem {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds D}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} {T : RGTorusShape}
    {hT : T ∈ D.tori} {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s' : ℕ} {hs' : 1 ≤ s'}
    {cut : TorusFirstStepCutoff} {y : Fin 3 → ℂ}
    (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y) (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {r : ℕ} (p : Fin (r + 1) → RGTorusPattern T) (j : Fin (r + 1))
    (hx : x ∉ rgTorusPatternSupport (p j)) :
    gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
      (fun v => (if v ∈ ({j} : Finset (Fin (r + 1))) then
          witnessMarkedCoef D marked β hβ ξ hξ T hT x s' hs' cut.cutoff.weights y (p v)
        else witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (p v)) •
        witnessPatternInput cut y c out (p v)) = 0 := by
  rw [firstTreeCovarianceCumulant_smul_inputs]
  have h0 : (if j ∈ ({j} : Finset (Fin (r + 1))) then
      witnessMarkedCoef D marked β hβ ξ hξ T hT x s' hs' cut.cutoff.weights y (p j)
    else witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (p j)) = 0 := by
    rw [if_pos (Finset.mem_singleton_self j), ← sp.mk_eq, (sp.mk_root _ hx).1, (sp.mk_root _ hx).2,
      add_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_smul]

/-- The per-tuple Gram/patch bound with marked slots `S` (the `torusFirstTrees_physicalSiteTuple_split_le`, one chart per thin and fat part of every slot). -/
theorem witnessSelectedTuple_le {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds D}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} {T : RGTorusShape}
    {hT : T ∈ D.tori} {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s' : ℕ} {hs' : 1 ≤ s'}
    {cut : TorusFirstStepCutoff} {y : Fin 3 → ℂ}
    (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (Cg u₀ : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation cut.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u₀ W B)
    {r : ℕ} (p : Fin (r + 1) → RGTorusPattern T) (S : Finset (Fin (r + 1)))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ z ∈ marks, ∃ i, z ∈ rgTorusPatternSupport (p i)) :
    (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal (‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
        (fun v => (if v ∈ S then
            witnessMarkedCoef D marked β hβ ξ hξ T hT x s' hs' cut.cutoff.weights y (p v)
          else witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (p v)) •
          witnessPatternInput cut y c out (p v)))‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst
        (marks ∪ U.image out)))) ≤
    firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (p v))
      (fun v => if v ∈ S then sp.markPlace s ε c W B (p v) else sp.ordPlace s ε c W B (p v))
      (fun a b => 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * s)
        (torusFirstStepActualFastPhysicalValue cut.cutoff y) a b) id := by
  let ch : Bool → ∀ v, TorusFirstTreesInputChart (p v) := fun b v =>
    cond b (TorusFirstTreesInputChart.ordinary (p v))
      (if v ∈ S then sp.mkChart (p v) else sp.ordChart (p v))
  let coef : Bool → Fin (r + 1) → ℂ := fun b v =>
    cond b (if v ∈ S then sp.mkT (p v) else sp.ordT (p v))
      (if v ∈ S then sp.mkF (p v) else sp.ordF (p v))
  have hdet : ∀ b v, coef b v ≠ 0 → ((ch b v).patchMatrix cut.cutoff.weights y).det ≠ 0 := by
    intro b v hb
    cases b
    · by_cases hv : v ∈ S
      · have e1 : ch false v = sp.mkChart (p v) := if_pos hv
        have e2 : coef false v = sp.mkF (p v) := if_pos hv
        rw [e1]
        rw [e2] at hb
        exact sp.mk_det _ hb
      · have e1 : ch false v = sp.ordChart (p v) := if_neg hv
        have e2 : coef false v = sp.ordF (p v) := if_neg hv
        rw [e1]
        rw [e2] at hb
        exact sp.ord_det _ hb
    · have e0 : ch true v = TorusFirstTreesInputChart.ordinary (p v) := rfl
      rw [e0, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact one_ne_zero
  have h := torusFirstTrees_physicalSiteTuple_split_le T cut p ch coef y hy0 hy1 hy2 s ε c hs hε hc
    out marks hmarks hdet Cg u₀ W B hrep
  have hin : (fun v => (if v ∈ S then
        witnessMarkedCoef D marked β hβ ξ hξ T hT x s' hs' cut.cutoff.weights y (p v)
      else witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (p v)) •
        witnessPatternInput cut y c out (p v)) =
      fun v => torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out (p v) (coef true v + coef false v) := by
    funext v
    rw [torusFirstTreesPhysicalSiteInput_eq_smul]
    by_cases hv : v ∈ S
    · have e2 : coef true v = sp.mkT (p v) := if_pos hv
      have e3 : coef false v = sp.mkF (p v) := if_pos hv
      rw [if_pos hv, e2, e3, sp.mk_eq]
      rfl
    · have e2 : coef true v = sp.ordT (p v) := if_neg hv
      have e3 : coef false v = sp.ordF (p v) := if_neg hv
      rw [if_neg hv, e2, e3, sp.ord_eq]
      rfl
  have hact : (fun v => if v ∈ S then sp.markPlace s ε c W B (p v)
      else sp.ordPlace s ε c W B (p v)) =
      fun v => ENNReal.ofReal ((ch true v).activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
          (coef true v) W B * Real.exp (2 * s * (3 * (rgTorusPatternSupport (p v)).card))) +
        ENNReal.ofReal ((ch false v).activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
          (coef false v) W B * Real.exp (2 * s * (3 * (rgTorusPatternSupport (p v)).card))) := by
    funext v
    have e0 : ch true v = TorusFirstTreesInputChart.ordinary (p v) := rfl
    by_cases hv : v ∈ S
    · have e1 : ch false v = sp.mkChart (p v) := if_pos hv
      have e2 : coef true v = sp.mkT (p v) := if_pos hv
      have e3 : coef false v = sp.mkF (p v) := if_pos hv
      rw [if_pos hv, e0, e1, e2, e3]
      rfl
    · have e1 : ch false v = sp.ordChart (p v) := if_neg hv
      have e2 : coef true v = sp.ordT (p v) := if_neg hv
      have e3 : coef false v = sp.ordF (p v) := if_neg hv
      rw [if_neg hv, e0, e1, e2, e3]
      rfl
  rw [hin, hact]
  exact h.1

end

end TiltedIsing.Impl.Transfer
