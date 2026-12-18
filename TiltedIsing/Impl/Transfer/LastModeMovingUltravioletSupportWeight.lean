-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFiniteMass
import TiltedIsing.Impl.RG.TorusFirstTreesBulkSpatialTails
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
import Mathlib.Tactic

/-! # Comparison of the ultraviolet chart weight with the physical tree weight -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- The jet diameter in reflected mode coordinates is controlled by the
minimum stretched tree length of the physical output sites. This lets
the physical moving tuple bound control the spatial chart mass. -/
theorem lastMode_outputDiameter_le_physicalTreeLength
    {I : Type*} (T : RGTorusShape)
    (out : I → QuotientHexVertex (rgPeriodLattice T.basis)) (U : Finset I) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let M := torusFirstTreesQuotientTreeLength Γ Prod.fst (U.image out)
    0 ≤ M ∧
      lastModeOutputDiameter Γm (fun i => -torusFirstStepModeQuotientEquiv T (out i).1) U ≤
        4 * M ^ 2 := by
  intro Γ Γm M
  have hM : 0 ≤ M := by
    unfold M torusFirstTreesQuotientTreeLength
    apply Real.sInf_nonneg
    rintro x ⟨G, _, rfl⟩
    unfold torusFirstTreesQuotientTreeCost
    apply Finset.sum_nonneg
    intro e _
    induction e using Sym2.inductionOn
    exact Real.sqrt_nonneg _
  refine ⟨hM, ?_⟩
  unfold lastModeOutputDiameter
  have hb : 0 ≤ 4 * M ^ 2 := by positivity
  rw [← Real.coe_toNNReal _ hb]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro ij hij
  apply Real.toNNReal_mono
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  let p := (out ij.1).1 - (out ij.2).1
  let e := torusFirstStepModeQuotientEquiv T
  have hdist (q : HexCoord ⧸ Γm) :
      finiteVolumeJetDistance Γm q ≤ infraredTorusDistance Γm q := by
    obtain ⟨x, hx, hdx⟩ := infraredTorusDistance_attained Γm q
    calc
      _ ≤ ‖rgIntegerDisplacement x‖ := by
        rw [← hx]
        exact finiteVolumeJetDistance_le_lift Γm x
      _ ≤ momentumNorm (rgIntegerDisplacement x) := infraredExternal_productNorm_le_momentumNorm _
      _ = _ := hdx.symm
  have hmode : -e (out ij.1).1 - -e (out ij.2).1 = -(e p) := by
    dsimp only [p]
    rw [map_sub]
    abel
  change finiteVolumeJetDistance Γm (-e (out ij.1).1 - -e (out ij.2).1) ≤ _
  rw [hmode]
  refine (hdist _).trans ?_
  rw [torusFirstTrees_quotientDistance_neg, torusFirstStep_modeDistance_eq]
  exact torusFirstTrees_quotientDiameter_le_of_treeLength Γ Prod.fst (U.image out)
    (Finset.mem_image_of_mem out hi) (Finset.mem_image_of_mem out hj) M hM le_rfl

/-- Taking the common representative scale at least as large as
(2ρsqrt{s}) leaves only the engineering prefactor (s^{-2}). -/
theorem lastMode_ultravioletDegreeWeight_le
    (s ρ c : ℝ) (hs : 0 < s) (hρ : 0 ≤ ρ) (hc : 0 < c)
    (hscale : 2 * ρ * Real.sqrt s ≤ c) (k : ℕ) :
    (2 * ρ) ^ k * s ^ ((k : ℝ) / 2 - 2) * |c|⁻¹ ^ k ≤ (s ^ 2)⁻¹ := by
  have hroot : s ^ ((k : ℝ) / 2) = (Real.sqrt s) ^ k := by
    rw [show (k : ℝ) / 2 = (1 / 2) * k by ring, Real.rpow_mul hs.le,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [Real.rpow_sub hs, hroot, Real.rpow_ofNat, abs_of_pos hc]
  have hq : 2 * ρ * Real.sqrt s * c⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hc]
    exact hscale
  calc
    _ = (s ^ 2)⁻¹ * (2 * ρ * Real.sqrt s * c⁻¹) ^ k := by
      rw [mul_pow, mul_pow, div_eq_mul_inv]
      ring
    _ ≤ (s ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by positivity) hq) (by positivity)
    _ = _ := mul_one _

end TiltedIsing.Impl.Transfer
