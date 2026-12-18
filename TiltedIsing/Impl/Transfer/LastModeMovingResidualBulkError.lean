-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUniformResidualGrid
public import TiltedIsing.Impl.Transfer.LastModeMovingResidualDensity
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
import Mathlib.Tactic

/-! # Bulk density of the actual stopped residual -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter Set Lozenge Dimers MeasureTheory

/-- Subtract the infinite-volume bulk density from the full stopped residual
grid sum. Both the prefix error and the omitted tail have order `η` if all
matched normalization ratios have size at most `η` (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The constants precede the torus and twist for a fixed matched dispersion. -/
theorem LastModeMatchedDispersion.residualGrid_bulkError_le_of_smallRatios
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {H b Vcap Scap : ℝ}
    (hH : 0 < H) (hb : 0 < b) (hVcap : 0 ≤ Vcap) :
    ∃ ε K N₀ : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → N₀ ≤ (T.scale : ℝ) →
      (rgTorusVolume T : ℝ) ≤ Vcap * (T.scale : ℝ)^2 →
      ∀ (y : Fin 3 → ℂ) (J : ℕ),
      b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J →
      (T.scale : ℝ) * infraredScale M.infrared.shell J ≤ Scap →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k, |z k| ≤ η) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p
        (torusFirstStepOrientationCharacter y)⁻¹
      let f j ν q := lastModeGridQuadraticLog M.infrared (Z j) (z j) j ν q -
        lastModeGridSmoothLog M.infrared (z j) j q
      let density j := ∑ ν : Fin 2, ∫ k, lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν k
      ‖(∑ j ∈ Finset.range J, ∑ a : FiniteVolumeBBFGrid Γ,
        f j a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
          ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * (∑' j, density j)‖ ≤ K * η := by
  obtain ⟨e₁, K₁, N₀, he₁, hK₁, hpref⟩ := M.residualGrid_prefix_le_of_smallRatios hH hb
  obtain ⟨e₂, K₂, he₂, hK₂, htail⟩ := M.residualGrid_bulkTail_le_of_smallRatios
  let K₃ := Vcap * K₂ / (2 * Real.pi)^2 * Scap^2
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  refine ⟨min e₁ e₂, K₁ + K₃, N₀, lt_min he₁ he₂, add_nonneg hK₁ hK₃, ?_⟩
  intro T hshape hN hlarge hvol y J hlo hhi η hη hηe Z z hz _ Γ τ f density
  let νbulk : ℝ := (rgTorusVolume T : ℝ) / (2 * Real.pi)^2
  have hnubulk : 0 ≤ νbulk := by dsimp [νbulk]; positivity
  let x : FourierTorus → ℝ × ℝ := Function.surjInv rgFourierProjection_surjective
  have hx : ∀ k, rgFourierProjection (x k) = k :=
    Function.rightInverse_surjInv rgFourierProjection_surjective
  have hprefix := hpref T hshape hN hlarge y J hlo η hη
    (hηe.trans (min_le_left _ _)) (fun j _ => hz j) x hx
  obtain ⟨hsum, hrem⟩ := htail η hη (hηe.trans (min_le_right _ _)) hz
  have hsplit : (∑ j ∈ Finset.range J, density j) + (∑' l, density (J + l)) =
      ∑' j, density j := by
    simpa only [add_comm J] using hsum.of_norm.sum_add_tsum_nat_add J
  have hd (j : ℕ) : 0 ≤ infraredScale M.infrared.shell j :=
    div_nonneg M.infrared.shell.dStar.property.le (by positivity)
  have hrem' : ‖(νbulk : ℂ) * (∑' l, density (J + l))‖ ≤ K₃ * η := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnubulk]
    calc
      _ ≤ νbulk * (K₂ * η * (infraredScale M.infrared.shell J)^2) :=
        mul_le_mul_of_nonneg_left (hrem J) hnubulk
      _ ≤ (Vcap * (T.scale : ℝ)^2 / (2 * Real.pi)^2) *
          (K₂ * η * (infraredScale M.infrared.shell J)^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hvol (by positivity)
      _ = (Vcap * K₂ / (2 * Real.pi)^2 * η) *
          ((T.scale : ℝ) * infraredScale M.infrared.shell J)^2 := by ring
      _ ≤ K₃ * η := by
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_nonneg (by positivity) (hd J)) hhi 2) (by positivity)).trans_eq ?_
        dsimp [K₃]
        ring
  change ‖_ - (νbulk : ℂ) * ∑' j, density j‖ ≤ _
  rw [← hsplit, mul_add, ← sub_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hprefix hrem').trans_eq (by ring))

/-- The full residual logarithm has a bulk quadrature error with common
constants for the fixed exact-zero family (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_residualGrid_bulkError_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) {H b Vcap Scap : ℝ}
    (hH : 0 < H) (hb : 0 < b) (hVcap : 0 ≤ Vcap) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      (rgTorusVolume T : ℝ) ≤ Vcap * (T.scale : ℝ)^2 →
      ∀ (y : Fin 3 → ℂ) (J : ℕ),
      b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J →
      (T.scale : ℝ) * infraredScale M.infrared.shell J ≤ Scap →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k, |z k| ≤ η) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p
        (torusFirstStepOrientationCharacter y)⁻¹
      let f j ν q := lastModeGridQuadraticLog M.infrared (Z j) (z j) j ν q -
        lastModeGridSmoothLog M.infrared (z j) j q
      let density j := ∑ ν : Fin 2, ∫ k, lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν k
      ‖(∑ j ∈ Finset.range J, ∑ a : FiniteVolumeBBFGrid Γ,
        f j a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
          ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * (∑' j, density j)‖ ≤ K * η := by
  obtain ⟨e₁, K₁, he₁, hK₁, hpref⟩ := lastMode_residualGrid_prefix_le_of_matchedFamily F hH hb
  obtain ⟨e₂, K₂, he₂, hK₂, htail⟩ := lastMode_residualGrid_bulkTail_le_of_matchedFamily F
  let K₃ := Vcap * K₂ / (2 * Real.pi)^2 * Scap^2
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  refine ⟨min e₁ e₂, K₁ + K₃, lt_min he₁ he₂, add_nonneg hK₁ hK₃, ?_⟩
  intro a β δ w Dk M hphys hchi T hshape hN hvol y J hlo hhi η hη hηe Z z hz _ Γ τ f density
  let νbulk : ℝ := (rgTorusVolume T : ℝ) / (2 * Real.pi)^2
  have hnubulk : 0 ≤ νbulk := by dsimp [νbulk]; positivity
  let x : FourierTorus → ℝ × ℝ := Function.surjInv rgFourierProjection_surjective
  have hx : ∀ k, rgFourierProjection (x k) = k :=
    Function.rightInverse_surjInv rgFourierProjection_surjective
  have hprefix := hpref a M hphys hchi T hshape hN y J hlo η hη
    (hηe.trans (min_le_left _ _)) (fun j _ => hz j) x hx
  obtain ⟨hsum, hrem⟩ := htail a M hphys η hη (hηe.trans (min_le_right _ _)) hz
  have hsplit : (∑ j ∈ Finset.range J, density j) + (∑' l, density (J + l)) =
      ∑' j, density j := by
    simpa only [add_comm J] using hsum.of_norm.sum_add_tsum_nat_add J
  have hd (j : ℕ) : 0 ≤ infraredScale M.infrared.shell j :=
    div_nonneg M.infrared.shell.dStar.property.le (by positivity)
  have hrem' : ‖(νbulk : ℂ) * (∑' l, density (J + l))‖ ≤ K₃ * η := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnubulk]
    calc
      _ ≤ νbulk * (K₂ * η * (infraredScale M.infrared.shell J)^2) :=
        mul_le_mul_of_nonneg_left (hrem J) hnubulk
      _ ≤ (Vcap * (T.scale : ℝ)^2 / (2 * Real.pi)^2) *
          (K₂ * η * (infraredScale M.infrared.shell J)^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hvol (by positivity)
      _ = (Vcap * K₂ / (2 * Real.pi)^2 * η) *
          ((T.scale : ℝ) * infraredScale M.infrared.shell J)^2 := by ring
      _ ≤ K₃ * η := by
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_nonneg (by positivity) (hd J)) hhi 2) (by positivity)).trans_eq ?_
        dsimp [K₃]
        ring
  change ‖_ - (νbulk : ℂ) * ∑' j, density j‖ ≤ _
  rw [← hsplit, mul_add, ← sub_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hprefix hrem').trans_eq (by ring))

end TiltedIsing.Impl.Transfer
