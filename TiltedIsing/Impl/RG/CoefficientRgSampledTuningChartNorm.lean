-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedScalarContinuity
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic

/-! # Operator and scalar continuity on a moving chart -/

public section

namespace TiltedIsing.Impl.RG

/-- The two coordinate columns determine a continuous adapted operator
and a continuous inverse in the Euclidean momentum coordinates used sampling (§5.4.3 [`sec:physical-matching`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgSampledChartOperators_continuous_of_joint
    {X : Type*} [TopologicalSpace X] (D : X → AdaptedInfraredCutoffData)
    (hA : Continuous fun p : X × (ℝ × ℝ) => (D p.1).A p.2) :
    (Continuous fun x => (D x).A.toContinuousLinearMap) ∧
    Continuous (fun x => jetAdaptedMomentumInverse (D x)) := by
  let E := ℝ × ℝ
  let fst : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₁ : Continuous fun x => (D x).A (1, 0) := hA.comp (continuous_id.prodMk continuous_const)
  have h₂ : Continuous fun x => (D x).A (0, 1) := hA.comp (continuous_id.prodMk continuous_const)
  have hF : Continuous fun x => (D x).A.toContinuousLinearMap := by
    refine (((ContinuousLinearMap.smulRightL ℝ E E fst).continuous.comp h₁).add
      ((ContinuousLinearMap.smulRightL ℝ E E snd).continuous.comp h₂)).congr ?_
    intro x
    apply ContinuousLinearMap.ext
    intro q
    change q.1 • (D x).A (1, 0) + q.2 • (D x).A (0, 1) = (D x).A q
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hI : Continuous fun x => (D x).A.symm.toContinuousLinearMap := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let u := (ContinuousLinearEquiv.unitsEquiv ℝ E).symm (D x).A
    have h : ContinuousAt (fun y : X => Ring.inverse ((D y).A : E →L[ℝ] E)) x :=
      (NormedRing.inverse_continuousAt u).comp_of_eq (hF.continuousAt (x := x)) rfl
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    change Ring.inverse ((D y).A : E →L[ℝ] E) = _
    rw [ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
  let e := Complex.equivRealProdCLM
  let right := (ContinuousLinearMap.compL ℝ ℂ E E).flip e.toContinuousLinearMap
  let left := ContinuousLinearMap.compL ℝ ℂ E ℂ e.symm.toContinuousLinearMap
  exact ⟨hF, (left.continuous.comp (right.continuous.comp hI)).congr (fun _ => rfl)⟩

/-- One scalar activity radius works for any continuous history family
above the compact physical chart. The domain can carry an arbitrary
finite set of history coordinates. The radius is fixed before that
domain, using continuous normalized sequences on one compact product
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgSampledCanonicalNormalization_continuous_families_of_compactChart
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (D : X → AdaptedInfraredCutoffData) (x₀ : X)
    (hScale : ∀ x, (D x).shell.dStar = (D x₀).shell.dStar)
    (hProfile : ∀ x, (D x).shell.chi = (D x₀).shell.chi)
    (hA : Continuous fun x => (D x).A.toContinuousLinearMap)
    (hKinetic : Continuous fun x => linearDispersion (D x).shell 0 (jetMomentumBasis 0))
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (hShell : ∀ x (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (D x) k C.κ C.c₁ C.cΓ (criticalComplexShells (D x) z true k)) :
    ∃ r : ℝ, 0 < r ∧ ∀ {Y : Type*} [TopologicalSpace Y] (f : Y → X), Continuous f →
      ∀ (l : Y → ℕ → ℝ), (∀ k, Continuous fun y => l y k) → (∀ y k, |l y k| ≤ r) →
      let R y := criticalCausalNormalization (criticalCanonicalNormalizationJet (D (f y)) (l y))
      (∀ j, Continuous fun y => (R y).z j) ∧ ∀ j, Continuous fun y => (R y).Z j := by
  let B := Metric.closedBall (0 : ℝ) 1
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Z := X × (ℕ → B)
  let z₀ : Z := (x₀, fun _ => ⟨0, Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1)⟩)
  let D' (z : Z) := D z.1
  obtain ⟨r, hr, hscalar⟩ := coefficientRgSampledCanonicalNormalization_continuous_of_compactChart
    D' z₀ (fun z => hScale z.1) (fun z => hProfile z.1) (hA.comp continuous_fst)
    (hKinetic.comp continuous_fst) C hC (fun z => hShell z.1)
  let l₀ (z : Z) (k : ℕ) : ℝ := r * (z.2 k).val
  have hℓ (k : ℕ) : Continuous fun z => l₀ z k :=
    have he : Continuous (fun z : Z => (z.2 k).val) :=
      continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd)
    he.const_mul r
  have hSmall (z : Z) (k : ℕ) : |l₀ z k| ≤ r := by
    have hz : |(z.2 k).val| ≤ 1 := by
      have h := (z.2 k).property
      change dist (z.2 k).val 0 ≤ 1 at h
      rwa [Real.dist_eq, sub_zero] at h
    simpa only [l₀, abs_mul, abs_of_pos hr, mul_one] using mul_le_mul_of_nonneg_left hz hr.le
  obtain ⟨hz, hZ⟩ := hscalar l₀ hℓ hSmall
  refine ⟨r, hr, ?_⟩
  intro Y _ f hf l hl hSmall' R
  let b (y : Y) (k : ℕ) : B := ⟨l y k / r, by
    simpa [B, Metric.mem_closedBall, Real.dist_eq, abs_div, abs_of_pos hr,
      div_le_iff₀ hr] using hSmall' y k⟩
  let F (y : Y) : Z := (f y, b y)
  have hF : Continuous F := hf.prodMk (continuous_pi fun k =>
    continuous_induced_rng.mpr ((hl k).div_const r))
  have hl₀ (y : Y) : l₀ (F y) = l y := by
    funext k
    change r * (l y k / r) = l y k
    field_simp
  refine ⟨fun j => ((hz j).comp hF).congr (fun y => ?_),
    fun j => ((hZ j).comp hF).congr (fun y => ?_)⟩
  · change (criticalCausalNormalization (criticalCanonicalNormalizationJet (D (f y)) (l₀ (F y)))).z j = _
    rw [hl₀ y]
  · change (criticalCausalNormalization (criticalCanonicalNormalizationJet (D (f y)) (l₀ (F y)))).Z j = _
    rw [hl₀ y]

end TiltedIsing.Impl.RG
