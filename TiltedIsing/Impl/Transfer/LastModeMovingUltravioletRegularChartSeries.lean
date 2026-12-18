-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedSeries
import TiltedIsing.Impl.RG.FirstTreesInputWindowRoot
import TiltedIsing.Impl.Transfer.WitnessSlotSplit
import Mathlib.Tactic

/-! # Volume-normalized regular ultraviolet pattern series -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter
open scoped Classical ENNReal Topology

/-- The regular pattern activity and doubled support edge used in the
ultraviolet cumulant comparison sum over all Taylor orders with one
division by the Fourier quotient volume. The two colours contribute a
factor of two in the root count (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingUltraviolet_regularChartSeries_rate_uniform_of_rowMass
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (K pressure : ℝ) (hp : 0 < pressure)
    (rowMass : ℝ) (hMass : 0 < rowMass) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori)
      {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      Cf.rowMass ≤ rowMass →
    let Γ := torusFirstStepModePeriodLattice T
    let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
    let activity (P : TorusFirstTreesSmallPattern A T) :=
      lastMode_movingVacuumActiveActivity Q K pressure (A.planarLift T hT P.val P.property)
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
    let V := Fintype.card (HexCoord ⧸ Γ)
    (V : ℝ≥0∞)⁻¹ *
      (∑' r : ℕ, ∑' p : Fin (r + 1) → TorusFirstTreesSmallPattern A T,
        firstTreePatternTupleWeight support activity edge p / ((r + 1).factorial : ℝ≥0∞)) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5))) := by
  obtain ⟨C, c, hC, hc, hroot⟩ := lastMode_movingVacuum_regularRootedSeries_rate_uniform_of_rowMass
      A K pressure hp rowMass hMass
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  filter_upwards [hroot] with β hroot
  intro hβ ξ hξ Q T hT ι Cf D hRow Γ mode support activity edge V
  let X := QuotientHexVertex Γ
  let δ := ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)))
  have hne (P : TorusFirstTreesSmallPattern A T) : (support P).Nonempty :=
    (rgTorusPatternSupport_nonempty' P.val).image _
  have hwin := firstTreePatternTupleWeight_window_le support activity edge (Finset.univ : Finset X) hne
  simp only [Finset.subset_univ, ite_true] at hwin
  have hcard : Fintype.card X = 2 * V := by
    change Fintype.card ((HexCoord ⧸ Γ) × Bool) = _
    rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  have hmass :
      (∑' r : ℕ, ∑' p : Fin (r + 1) → TorusFirstTreesSmallPattern A T,
        firstTreePatternTupleWeight support activity edge p / ((r + 1).factorial : ℝ≥0∞)) ≤
      (2 * (V : ℝ≥0∞)) * δ := by
    calc
      _ ≤ ∑' r : ℕ, ∑' p : Fin (r + 1) → TorusFirstTreesSmallPattern A T,
          firstTreePatternTupleWeight support activity edge p / (r.factorial : ℝ≥0∞) := by
        apply ENNReal.tsum_le_tsum
        intro r
        apply ENNReal.tsum_le_tsum
        intro p
        exact ENNReal.div_le_div_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ r)) _
      _ ≤ ∑ x : X, firstTreePatternSeries support activity edge x := hwin
      _ ≤ ∑ _x : X, δ := Finset.sum_le_sum (fun x _ => hroot hβ ξ hξ Q T hT D hRow x)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
        Nat.cast_mul, Nat.cast_ofNat]
  have hV : (V : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : V ≠ 0)
  refine (mul_le_mul_of_nonneg_left hmass bot_le).trans_eq ?_
  calc
    _ = ((V : ℝ≥0∞)⁻¹ * V) * (2 * δ) := by ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hV (by simp), one_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      ring

/-- The regular pattern activity and doubled support edge used in the
ultraviolet cumulant comparison sum over all Taylor orders with one
division by the Fourier quotient volume. The two colours contribute a
factor of two in the root count (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularChartSeries_rate_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (K pressure : ℝ) (hp : 0 < pressure)
    (C₁ : FirstStepFamilyConstants) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori)
      {ι : Type*} (D : FirstStepFamilyData ι C₁),
    let Γ := torusFirstStepModePeriodLattice T
    let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
    let activity (P : TorusFirstTreesSmallPattern A T) :=
      lastMode_movingVacuumActiveActivity Q K pressure (A.planarLift T hT P.val P.property)
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
    let V := Fintype.card (HexCoord ⧸ Γ)
    (V : ℝ≥0∞)⁻¹ *
      (∑' r : ℕ, ∑' p : Fin (r + 1) → TorusFirstTreesSmallPattern A T,
        firstTreePatternTupleWeight support activity edge p / ((r + 1).factorial : ℝ≥0∞)) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5))) := by
  obtain ⟨C, c, hC, hc, H⟩ :=
    lastMode_movingUltraviolet_regularChartSeries_rate_uniform_of_rowMass A K pressure hp C₁.rowMass C₁.rowMass_pos
  refine ⟨C, c, hC, hc, H.mono fun _ H hβ ξ hξ Q T hT _ D => H hβ ξ hξ Q T hT D le_rfl⟩

end TiltedIsing.Impl.Transfer
