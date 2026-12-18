-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularChartBudget
public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialCovariance
public import TiltedIsing.Impl.Transfer.WitnessMarkedTorusExpansion
import TiltedIsing.Impl.RG.TorusFirstStepImageInputCoefficient
import Mathlib.Tactic

/-! # The actual ordinary moving cumulant on a regular input tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical BigOperators

/-- The neighbour chart of the registered lift is embedded throughout
the regular size range used by the positive-degree comparison. -/
theorem lastMode_movingUltraviolet_regularChart_injOn
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) (P : TorusFirstTreesSmallPattern A T)
    (hsize : (rgTorusPatternSize P.val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    let p := A.planarLift T hT P.val P.property
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset p) : Set HexCoord) := by
  intro p
  have hps : (rgPlanarPatternSize p : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    change (rgPlanarPatternSize (A.planarLift T hT P.val P.property) : ℝ) < _
    rwa [← A.planarLift_size T hT P.val P.property]
  apply torusFirstStep_injOn_of_jetShellSite_lt A hT
  intro x hx y hy
  have hd := torusFirstStep_planarPattern_liftChart_diameter p x y hx hy
  have hp : 1 ≤ (rgPlanarPatternSize p : ℝ) := by
    rw [← rgPlanarPatternEdges_card p]
    obtain ⟨e, he⟩ := p.nonempty
    exact_mod_cast (Finset.card_pos.mpr ⟨e, p.2.1.mem_toFinset.mpr he⟩)
  have hA := A.shapeConstant_pos
  rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity : 0 < 18 * A.shapeConstant)] at hps
  rw [lt_div_iff₀ (by positivity : 0 < 6 * A.shapeConstant)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) hA.le, mul_le_mul_of_nonneg_right hd
    (show 0 ≤ 6 * A.shapeConstant by positivity)]

/-- Thin and fat canonical charts give the actual moving cumulant at
every exterior coordinate, with the same signs and without restricting
to the vacuum coordinate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularCumulant_eq_sum_labels
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori)
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {m d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : Fin (m + 1) → TorusFirstTreesSmallPattern A T)
    (hsize : ∀ v, (rgTorusPatternSize (P v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    let lift v := A.planarLift T hT (P v).val (P v).property
    let coef v b := (-1 : ℂ) ^ rgPlanarPatternSize (lift v) *
      firstTreeCanonicalInputCoefficient Q cut.cutoff.weights y (lift v, b)
    let cov := witnessMovingPhysicalSiteCovariance T F z y
    let X v := witnessPatternInput cut y r out (P v).val
    gaussianCovarianceJointCumulant cov (fun v =>
      witnessOrdinaryCoef A β ξ hT cut.cutoff.weights y (P v).val • X v) =
        ∑ b : Fin (m + 1) → Bool, gaussianCovarianceJointCumulant cov (fun v =>
          torusFirstTreesPhysicalSiteInput cut y (r / Real.sqrt cut.cutoff.d.1)
            (r * Real.sqrt cut.cutoff.d.1) out (P v).val (coef v (b v))) := by
  intro lift coef cov X
  have hcoef (v : Fin (m + 1)) : witnessOrdinaryCoef A β ξ hT cut.cutoff.weights y (P v).val =
      ∑ b : Bool, coef v b := by
    let hi := torusFirstTrees_canonicalLift_injective A T hT (P v)
    have hp := torusFirstTrees_project_canonicalLift A T hT (P v)
    have hc := torusFirstStepImageTorusBase_projected A T hT (hβ := hβ) (hξ := hξ)
      Q cut.cutoff.weights y (lift v) (lastMode_movingUltraviolet_regularChart_injOn A hT (P v) (hsize v))
      hi (by rw [hp]; exact (P v).property)
    dsimp only at hc
    rw [hp] at hc
    simpa only [coef, Finset.mul_sum, witnessOrdinaryCoef, torusFirstStepImageTorusBase,
      torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor,
      rgTorusPatternSourceMultiplier, Pi.zero_apply, Complex.exp_zero, Finset.prod_const_one,
      mul_one] using hc
  have hinput (v : Fin (m + 1)) (b : Bool) :
      torusFirstTreesPhysicalSiteInput cut y (r / Real.sqrt cut.cutoff.d.1)
        (r * Real.sqrt cut.cutoff.d.1) out (P v).val (coef v b) =
          coef v b • X v := by
    exact torusFirstTreesPhysicalSiteInput_eq_smul cut y _ _ out (P v).val (coef v b)
  simp_rw [hinput, firstTreeCovarianceCumulant_smul_inputs]
  rw [← Finset.sum_smul]
  congr 1
  simp only [hcoef]
  exact Fintype.prod_sum coef

end TiltedIsing.Impl.Transfer
