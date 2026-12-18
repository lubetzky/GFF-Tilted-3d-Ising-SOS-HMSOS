-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativeLineMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusSupportLine
import Mathlib.Tactic

/-! # The tagged Fourier mass on the original selected support lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem shortestShift_length_eq_torusDistance (Γ : AddSubgroup HexCoord) (d : HexCoord) :
    momentumNorm (rgIntegerDisplacement (d + (vacuumTreeShortestShift Γ d).val)) =
      infraredTorusDistance Γ (d : HexCoord ⧸ Γ) := by
  let γ := vacuumTreeShortestShift Γ d
  have hp (p : Γ) : ((d + p.val : HexCoord) : HexCoord ⧸ Γ) = (d : HexCoord ⧸ Γ) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (by
      convert p.property using 1
      abel)
  apply le_antisymm
  · obtain ⟨x, hx, hlen⟩ := infraredTorusDistance_attained Γ (d : HexCoord ⧸ Γ)
    let p : Γ := ⟨x - d, QuotientAddGroup.eq_iff_sub_mem.mp hx⟩
    rw [hlen]
    exact (vacuumTreeShortestShift_length_le Γ d p).trans_eq
      (congrArg (fun y : HexCoord => momentumNorm (rgIntegerDisplacement y)) (by
        change d + (x - d) = x
        abel))
  · have h := infraredTorusDistance_le_lift Γ (d + γ.val)
    rw [hp] at h
    exact h

/-- Each directed row of the tagged selected support line costs the two
orientations and two colours on the original site index. Its weight is
evaluated at the shortest displacement used by the native history. -/
theorem uvTaggedSelectedSupportLine_row_le_of_quotientMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (α : ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    let N : ℂ := Fintype.card X[T]
    let f (q : HexCoord ⧸ Γ[T]) := N⁻¹ * ∑ χ, uvTaggedNativeFastSample G S O z χ * χ (-q)
    let C := uvTaggedSiteCovariance G S O cut r G.sites z
    (∑' y, vacuumTorusSelectedSupportLine T α C x y) =
      ENNReal.ofReal (4 * firstStepTorusWeightedNorm Γ[T] α f) := by
  intro N f C
  let M := torusFirstStepModeQuotientEquiv T
  let W (q : HexCoord ⧸ Γ[T]) := Real.exp (α * Real.sqrt (infraredTorusDistance Γ[T] q)) * ‖f q‖
  have hW (q : HexCoord ⧸ Γ[T]) : 0 ≤ W q := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hline (q v : X[T]) : vacuumTorusSelectedLineMass T α C q v = W (M q - M v) := by
    let d := torusFirstStepModeCoordinates q.out - torusFirstStepModeCoordinates v.out
    have hd : (d : HexCoord ⧸ Γ[T]) = M q - M v := by
      change (↑(torusFirstStepModeCoordinates q.out - torusFirstStepModeCoordinates v.out) :
        HexCoord ⧸ Γ[T]) = torusFirstStepModeQuotientEquiv T q - torusFirstStepModeQuotientEquiv T v
      rw [QuotientAddGroup.mk_sub, ← torusFirstStepModeQuotientEquiv_mk T,
        ← torusFirstStepModeQuotientEquiv_mk T,
        show (q.out : X[T]) = q from Quotient.out_eq q,
        show (v.out : X[T]) = v from Quotient.out_eq v]
    have hcov := uvTaggedSiteCovariance_eq_nativeFourier_of_plateau G S O cut r hr hsep z hslow
      ((rgBerezinCoordinateIndex T).symm q) ((rgBerezinCoordinateIndex T).symm v)
    dsimp only at hcov
    rw [(rgBerezinCoordinateIndex T).apply_symm_apply, (rgBerezinCoordinateIndex T).apply_symm_apply,
      map_sub, mul_assoc] at hcov
    have hg : ‖torusFirstStepModeGauge G.twist‖ = 1 := by
      unfold torusFirstStepModeGauge
      simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(G.twist 2).arg)
    unfold vacuumTorusSelectedLineMass firstIntegrationSpatialWeight
    change Real.exp (α * Real.sqrt (momentumNorm
      (rgIntegerDisplacement (d + (vacuumTreeShortestShift Γ[T] d).val)))) *
      ‖C ((rgBerezinCoordinateIndex T).symm q) ((rgBerezinCoordinateIndex T).symm v)‖ = _
    rw [shortestShift_length_eq_torusDistance, hd]
    change _ * ‖uvTaggedSiteCovariance G S O cut r G.sites z
      ((rgBerezinCoordinateIndex T).symm q) ((rgBerezinCoordinateIndex T).symm v)‖ = _
    rw [hcov, norm_mul, hg, one_mul]
  let left : X[T] ≃ HexCoord ⧸ Γ[T] := M.toEquiv.trans (Equiv.subLeft (M x.1))
  let right : X[T] ≃ HexCoord ⧸ Γ[T] := M.toEquiv.trans (Equiv.subRight (M x.1))
  change (∑' y : X[T] × Bool, ENNReal.ofReal
    (vacuumTorusSelectedLineMass T α C x.1 y.1 + vacuumTorusSelectedLineMass T α C y.1 x.1)) = _
  simp_rw [hline]
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Fintype.sum_bool,
    ← ENNReal.ofReal_add (add_nonneg (hW _) (hW _)) (add_nonneg (hW _) (hW _))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ =>
    add_nonneg (add_nonneg (hW _) (hW _)) (add_nonneg (hW _) (hW _)))]
  congr 1
  simp only [Finset.sum_add_distrib]
  change ((∑ q, W (left q)) + (∑ q, W (right q))) +
    ((∑ q, W (left q)) + (∑ q, W (right q))) = 4 * ∑ q, W q
  rw [left.sum_comp, right.sum_comp]
  ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
