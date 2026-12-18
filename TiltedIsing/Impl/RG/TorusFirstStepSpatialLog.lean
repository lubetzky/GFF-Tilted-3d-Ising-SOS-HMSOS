-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualKernelTails
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
import Mathlib.Tactic

/-! # Analytic evaluation of the actual torus spatial cumulants -/

public section
open Classical Filter
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped FirstSourceGaussianBanach

/-- Absolute Taylor mass at the saturated real radius on one actual
spatial cumulant coordinate, including a scalar coordinate if selected. -/
theorem torusFirstTrees_actualTaylor_coordinate_eq_saturated
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c ρ : ℝ) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (U : Finset (Fin (2*d))) :
    (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ENNReal.ofReal
      (torusFirstTreesSourceCoefficient p m * ρ^(m.sum (fun _ k => k)) *
        ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out p base U‖)) =
    ENNReal.ofReal ‖torusFirstTreesActualSiteTupleCoefficient cut y c out p base
      (fun _ => (ρ : ℂ)) U‖ := by
  let b := ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out p base U‖
  have hs := (torusFirstTrees_sourceCoefficient_sat_hasSum p ρ hρ).mul_right b
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg
    (mul_nonneg (torusFirstTrees_sourceCoefficient_nonneg _ _) (pow_nonneg hρ _))
    (norm_nonneg _)) hs.summable, hs.tsum_eq, torusFirstTrees_actualSiteTupleCoefficient_eq,
    norm_mul, norm_prod]

set_option backward.isDefEq.respectTransparency false in
/-- Summable physical coefficient coordinates recover the actual finite
Gaussian exponential of the full spatial interaction and the free
source. The constant of the connected action is separated in the
external algebra (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_spatialExpLog_of_absoluteTaylor
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c ρ : ℝ) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ)
    (hfinite : (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
        (torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ k => k)) *
          ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖)) /
        ((i.1+1).factorial : ℝ≥0∞)) ≠ ⊤) :
    let X (p : TorusFirstTreesInput T F) := torusFirstTreesPhysicalSiteInput cut y
      (c/Real.sqrt cut.cutoff.d.1) (c*Real.sqrt cut.cutoff.d.1) out
      (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor A p)
    let C := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X p)
    let W := ∑' n, firstSourceOrdinaryLogCoefficient f n
    let C₀ := (monomialBasis d).coord ∅ W
    let V := W - C₀ • 1
    externalCovarianceFunctional C (NormedSpace.exp (∑ p, X p)) =
      NormedSpace.exp (C₀ • 1 + V) ∧ (monomialBasis d).coord ∅ V = 0 ∧
        ∀ U : Finset (Fin (2*d)),
          let term (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :=
            torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U /
              ((i.1+1).factorial : ℂ)
          Summable (fun i => ‖term i‖) ∧ (monomialBasis d).coord U W = ∑' i, term i := by
  intro X C f W C₀ V
  have hs (U : Finset (Fin (2*d))) :
      Summable (fun i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F) =>
        ‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U /
          ((i.1+1).factorial : ℂ)‖) := by
    have hb : (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
        ENNReal.ofReal ‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U /
          ((i.1+1).factorial : ℂ)‖) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hfinite ?_
      apply ENNReal.tsum_le_tsum
      intro i
      rw [norm_div, Complex.norm_natCast,
        ENNReal.ofReal_div_of_pos (show (0:ℝ) < (i.1+1).factorial by positivity),
        ENNReal.ofReal_natCast]
      apply ENNReal.div_le_div_right
      refine (ENNReal.ofReal_le_ofReal (torusFirstTrees_actualSiteTupleCoefficient_norm_le_saturated
        cut y c ρ hρ out i.2 base A hA U)).trans ?_
      rw [← torusFirstTrees_actualTaylor_coordinate_eq_saturated cut y c ρ hρ out i.2 base U]
      apply ENNReal.tsum_le_tsum
      intro m
      exact Finset.single_le_sum (f := fun V : Finset (Fin (2*d)) =>
        ENNReal.ofReal (torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ k => k)) *
          ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base V‖))
        (fun _ _ => bot_le) (Finset.mem_univ U)
    let g (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) : ℝ≥0 :=
      ⟨_, norm_nonneg (torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U /
        ((i.1+1).factorial : ℂ))⟩
    have hg i : (g i : ℝ≥0∞) = ENNReal.ofReal
        ‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U /
          ((i.1+1).factorial : ℂ)‖ := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := g)).mp (by simpa only [hg] using hb)
  have horder (U : Finset (Fin (2*d))) (r : ℕ) :
      (monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient f (r+1)) =
        ∑ p : Fin (r+1) → TorusFirstTreesInput T F,
          torusFirstTreesActualSiteTupleCoefficient cut y c out p base A U /
            ((r+1).factorial : ℂ) := by
    have he := congrArg ((monomialBasis d).coord U) (firstSourceGaussianTupleCumulant_log_coefficient
      (m := r+1) C X)
    simp only [map_sum, map_smul, smul_eq_mul] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro p _
    change _ = torusFirstTreesActualSiteTupleCoefficient cut y c out p base A U /
      ((r+1).factorial : ℂ)
    unfold torusFirstTreesActualSiteTupleCoefficient
    rw [div_eq_mul_inv, mul_comm]
  have hlog (U : Finset (Fin (2*d))) :
      Summable (fun m => ‖(monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient f m)‖) := by
    have h := firstSource_finite_order_norm_summable _ (hs U)
    apply (summable_nat_add_iff 1).mp
    simpa only [horder] using h
  constructor
  · have h := firstSourceGaussian_exp_log_of_coordinates C (∑ p, X p) hlog
    have hV : C₀ • 1 + V = W := by
      dsimp only [V]
      abel
    rw [hV]
    exact h.symm
  · refine ⟨by simp [V, C₀, ← monomialBasis_empty d],?_⟩
    intro U term
    refine ⟨hs U,?_⟩
    have hsum := (firstSourceExternal_norm_summable_of_coordinates _ hlog).of_norm
    let π : Algebra d →L[ℂ] ℂ := ((monomialBasis d).coord U).toContinuousLinearMap
    have hπ := hsum.hasSum.map π π.continuous
    change HasSum (fun m => (monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient f m))
      ((monomialBasis d).coord U W) at hπ
    rw [← hπ.tsum_eq]
    have hshift := hπ.summable.sum_add_tsum_nat_add 1
    have hzero : firstSourceOrdinaryLogCoefficient f 0 = 0 := by
      simp [firstSourceOrdinaryLogCoefficient]
    simp only [Finset.sum_range_one,hzero,map_zero,zero_add] at hshift
    rw [← hshift]
    simp_rw [horder]
    have hgroup := (hs U).of_norm.tsum_sigma
    simp only [tsum_fintype] at hgroup
    exact hgroup.symm

end TiltedIsing.Impl.RG
