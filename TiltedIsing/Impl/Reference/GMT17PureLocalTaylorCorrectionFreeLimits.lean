-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorValueQuarticResponse
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorFirstSlopeResponse
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionFreeOrders
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorFirstSlopeResponse
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredConvergence
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorInitial
import Mathlib.Tactic

/-! # Reduction of the construction to correction-free limits

The finite local correction changes each of the four anchored tests
by a quantity that tends to zero. The fixed-scale correction-free
limits therefore drive the induction for the actual scalar ratios,
local values and vacuum factor. This is an internal reduction in the
method of GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The anchored tests of the correction-free shell log at the
actual incoming ratio and prescribed quartic. -/
@[expose] noncomputable def taylorCorrectionFreeAnchoredShellReadout
    (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) : LocalValues :=
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k))
  let Y := P.taylorCorrectionFreePrefix c0 t L N k + ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N
  finiteLocalValues c0 L (taylorGridAverage c0 L N (taylorJetReadout c0 L N
    (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true (siteLogSum C Y))))

private theorem finiteLocalValues_algebraMap (c0 L : ℝ) (a : ℂ) :
    finiteLocalValues c0 L (algebraMap ℂ (Alg (irDim c0 L)) a) = ⟨0,0,0⟩ := by
  classical
  let A := algebraMap ℂ (Alg (irDim c0 L)) a
  have h2 n w : twoPointKernel c0 L A n w = 0 := by
    by_cases h : n ∈ irModes c0 L
    · rw [twoPointKernel_eq_weighted c0 A h, coord_algebraMap_of_nonempty (pairSet_nonempty _).map,
        mul_zero, neg_zero]
    · simp [twoPointKernel,h]
  have h4 : quarticKernel c0 L A = 0 := by
    by_cases h : ((0,0) : ℤ × ℤ) ∈ irModes c0 L
    · rw [quarticKernel_eq_weighted c0 A h, coord_algebraMap_of_nonempty (quadSet_nonempty _ _).map,
        mul_zero]
    · simp [quarticKernel,h]
  simp only [finiteLocalValues,show algebraMap ℂ (Alg (irDim c0 L)) a = A from rfl,
    h2,h4,add_zero,sub_zero,zero_div,mul_zero]
  rfl

private theorem finiteLocalValues_averagedOrderedLocal_sub_scalar
    (c0 L : ℝ) {N : ℕ} (hN : 0 < N) (k : ℕ) (Y : Algebra (taylorJetDim N)) (a : ℂ) :
    let A := (taylorGridAverage c0 L N).comp ((taylorJetReadout c0 L N).toLinearMap.comp
      (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true))
    finiteLocalValues c0 L (A (Y - algebraMap ℂ (Algebra (taylorJetDim N)) a)) =
      finiteLocalValues c0 L (A Y) := by
  intro A
  have htrim : taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
      (1 : Algebra (taylorJetDim N)) = 1 := by
    have hword : taylorTrimOrderedBasisWord (N := N) taylorTrimLegLexRank ∅ = [] :=
      List.length_eq_zero_iff.mp (by simp [taylorTrimOrderedBasisWord])
    have he := taylorTrimOrderedBasisWord_prod (N := N) taylorTrimLegLexRank ∅
    rw [← monomialBasis_empty,taylorTrimLinearOrdered,Module.Basis.constr_basis]
    simpa only [hword,taylorTrimWord,ite_true,List.map_nil,List.prod_nil,monomialBasis_empty] using he.symm
  have hA : A 1 = 1 := by
    have hg := taylorJetGridAverage_eq_of_invariant hN (1 : Algebra (taylorJetDim N)) (fun _ => map_one _)
    have h := (taylorJetReadout_gridAverage c0 L hN (1 : Algebra (taylorJetDim N))).symm
    rw [hg,map_one] at h
    simpa only [A,LinearMap.comp_apply,AlgHom.toLinearMap_apply,htrim,map_one] using h
  have hscalar : A (algebraMap ℂ (Algebra (taylorJetDim N)) a) =
      algebraMap ℂ (Alg (irDim c0 L)) a := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hA,Algebra.algebraMap_eq_smul_one]
  rw [map_sub,hscalar,finiteLocalValues_sub,finiteLocalValues_algebraMap]
  cases finiteLocalValues c0 L (A Y)
  simp [localValuesDifference]

/-- On one coupling interval, the full correction-free local readout
has the same limit as the actual readout, component by component.
The earlier limits and small ratios are used only through the
incoming scale. -/
theorem taylorActualAnchored_sub_correctionFree_tendsto_zero_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      let F L := P.taylorActualAnchoredShellReadout c0 t L (limitGridSize c0 L) k
      let G L := P.taylorCorrectionFreeAnchoredShellReadout c0 t L (limitGridSize c0 L) k
      (∀ w, Tendsto (fun L => (F L).nu w - (G L).nu w) atTop (𝓝 0)) ∧
      (∀ w, Tendsto (fun L => (F L).grad w - (G L).grad w) atTop (𝓝 0)) ∧
      Tendsto (fun L => (F L).quartic - (G L).quartic) atTop (𝓝 0) := by
  obtain ⟨av,hav,hv⟩ :=
    P.taylorActualAnchoredValueQuartic_sub_correctionFree_tendsto_zero_of_earlierLocalLimits c0 hc
  obtain ⟨a₁,ha₁,h₁⟩ :=
    P.taylorActualAnchoredFirstSlope_sub_correctionFree_tendsto_zero_of_earlierLocalLimits c0 hc
  obtain ⟨a₂,ha₂,h₂⟩ :=
    P.taylorActualAnchoredSecondSlope_sub_correctionFree_tendsto_zero_of_earlierLocalLimits c0 hc
  refine ⟨min av (min a₁ a₂),lt_min hav (lt_min ha₁ ha₂),?_⟩
  intro t ht k hprior F G
  have h₁' := h₁ t (ht.trans ((min_le_right _ _).trans (min_le_left _ _))) k hprior
  have h₂' := h₂ t (ht.trans ((min_le_right _ _).trans (min_le_right _ _))) k hprior
  obtain ⟨hν,h4⟩ := hv t (ht.trans (min_le_left _ _)) k hprior
  have heq (L : ℝ) :
      let N := limitGridSize c0 L
      let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k))
      let Z := siteLogSum C (P.taylorCorrectionFreePrefix c0 t L N k +
        ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N)
      finiteLocalValues c0 L (taylorGridAverage c0 L N (taylorJetReadout c0 L N
        (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
          (Z - algebraMap ℂ (Algebra (taylorJetDim N)) ((monomialBasis (taylorJetDim N)).coord ∅ Z))))) =
        G L := by
    intro N C Z
    exact finiteLocalValues_averagedOrderedLocal_sub_scalar c0 L (limitGridSize_pos c0 L)
      k Z ((monomialBasis (taylorJetDim N)).coord ∅ Z)
  refine ⟨fun w => (hν w).congr (fun L => ?_),fun w => ?_,h4.congr (fun L => ?_)⟩
  · exact congrArg (fun r : LocalValues => (F L).nu w - r.nu w) (heq L)
  · change Tendsto (fun L => (((F L).grad w).1 - ((G L).grad w).1,
        ((F L).grad w).2 - ((G L).grad w).2)) atTop (𝓝 ((0 : ℂ), (0 : ℂ)))
    simpa only [finiteFirstSlope_apply,finiteSecondSlope_apply,G,taylorCorrectionFreeAnchoredShellReadout]
      using (h₁' w).prodMk_nhds (h₂' w)
  · exact congrArg (fun r : LocalValues => (F L).quartic - r.quartic) (heq L)

/-- Existence of the positive-scale correction-free limits closes
the finite-volume construction, including the vacuum clause and
the small-ratio induction on a common coupling interval. -/
theorem pureLocalConstruction_of_positiveScale_correctionFreeLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hlim : ∀ t : ℝ, |t| < a₀ → ∀ k : ℕ, 0 < k →
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∃ r : LocalValues,
        let G L := P.taylorCorrectionFreeAnchoredShellReadout c0 t L (limitGridSize c0 L) k
        (∀ w, Tendsto (fun L => (G L).nu w) atTop (𝓝 (r.nu w))) ∧
        (∀ w, Tendsto (fun L => (G L).grad w) atTop (𝓝 (r.grad w))) ∧
        Tendsto (fun L => (G L).quartic) atTop (𝓝 r.quartic)) :
    P.PureLocalConstruction c0 := by
  obtain ⟨a,ha,hclose⟩ :=
    P.taylorActualAnchored_sub_correctionFree_tendsto_zero_of_earlierLocalLimits c0 hc
  refine P.pureLocalConstruction_of_positiveScale_anchoredLimits c0 hc (lt_min ha₀ ha) ?_
  intro t ht k hk hprior
  obtain ⟨r,hν,hg,h4⟩ := hlim t (ht.trans_le (min_le_left _ _)) k hk hprior
  obtain ⟨hν',hg',h4'⟩ := hclose t (ht.le.trans (min_le_right _ _)) k hprior
  refine ⟨r,fun w => ?_,fun w => ?_,?_⟩
  · simpa only [sub_add_cancel,zero_add] using (hν' w).add (hν w)
  · simpa only [sub_add_cancel,zero_add] using (hg' w).add (hg w)
  · simpa only [sub_add_cancel,zero_add] using h4'.add h4

end TiltedIsing.Impl.Reference.GMT20Parameters
