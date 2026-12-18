-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartError
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartNormalization

/-! # The physical support error in the moving grid normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- Transfer a physical support comparison to the moving grid chart.
Only balanced support coefficients contribute to the comparison. If
the reference coefficients have yet to be shown balanced, restrict
their support table to balanced words. The actual torus table is
unchanged by that restriction (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingUltravioletPhysicalChartError_le
    (T : RGTorusShape) (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (raw ref : Finset (Fin (2 * d)) → ℂ)
    (r κ ρ s a : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (hs : 0 < s)
    (hscale : 2 * ρ * Real.sqrt s ≤ r) (ha : κ * Real.sqrt s ≤ a) :
    let Γ := torusFirstStepModePeriodLattice T
    let V := Fintype.card (HexCoord ⧸ Γ)
    let v : ℂ := V
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let b j := (out j).2
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let scale j := if b j then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let balanced (U : Finset (Fin (2 * d))) :=
      (U.filter (fun j => b j = true)).card = (U.filter (fun j => b j = false)).card
    (∀ U, raw U ≠ 0 → balanced U) →
    ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
    let rows (f : Finset (Fin (2 * d)) → ℂ) :=
      lastModeUltravioletRelativeRows Γ τ
        (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x
          (fun U => f U * ∏ i, scale (U.orderEmbOfFin rfl i))))
    let ref' U := if balanced U then ref U else 0
    finiteVolumeJetRowNorm Γ (fun n α z =>
      finiteVolumeBBFAlternatingRow Γ τ (rows raw n) α z -
      finiteVolumeBBFAlternatingRow Γ τ (rows ref' n) α z) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹) * ((V : ℝ≥0∞)⁻¹ *
        ∑ U, if 2 ≤ U.card then
          ENNReal.ofReal (Real.exp (a * Real.sqrt (lastModeOutputDiameter Γ x U)) * ‖raw U - ref U‖)
        else 0) := by
  intro Γ V v nsite fourier x b rB rW scale balanced hbal τ hτ rows ref'
  let factor (U : Finset (Fin (2 * d))) := ∏ i, scale (U.orderEmbOfFin rfl i)
  let error (U : Finset (Fin (2 * d))) := raw U - ref U
  have hcoeff (U : Finset (Fin (2 * d))) (_ : 2 ≤ U.card) :
      ‖raw U * factor U - ref' U * factor U‖ ≤ |r|⁻¹ ^ U.card * ‖error U‖ := by
    by_cases h : balanced U
    · rw [show ref' U = ref U from ite_eq_left h, ← sub_mul, norm_mul]
      have hfactor : ‖factor U‖ = |r|⁻¹ ^ U.card := by
        rw [norm_prod]
        exact lastMode_ultravioletWordScale_norm y cut r out U h
      rw [hfactor, mul_comm]
    · have hzero : raw U = 0 := by
        by_contra hn
        exact h (hbal U hn)
      rw [hzero, show ref' U = 0 from ite_eq_right h, zero_mul, sub_self, norm_zero]
      positivity
  have h := lastMode_ultravioletAlternatingChartError_le_supportMass Γ τ hτ b x
    (fun U => raw U * factor U) (fun U => ref' U * factor U) error r κ ρ s a
    hr hρ hs hscale ha hcoeff
  have hV : 0 < (Fintype.card (HexCoord ⧸ Γ) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [ENNReal.ofReal_inv_of_pos hV, ENNReal.ofReal_natCast] at h
  rw [← mul_assoc, mul_comm (ENNReal.ofReal ((s ^ 2)⁻¹)) ((V : ℝ≥0∞)⁻¹)]
  exact h

end TiltedIsing.Impl.Transfer
