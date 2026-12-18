-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingQuadraticBulkError
import TiltedIsing.Impl.Transfer.LastModeMovingShellHistory
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSupport
import Mathlib.Tactic

/-! # Quadratic bulk error on the stopping history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- Insert the trivial normalization for the bare shell. This record is
used only to reindex the numerical quadrature estimate. The physical
logarithm still uses the original (Z_j) at cutoff (j+1). -/
private noncomputable def lastMode_delayNormalization
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) : LastModeMatchedDispersion β w Dk δ := by
  let Z := M.bulk.referenceNormalization
  let Z' (j : ℕ) := Z (j - 1)
  have hpos (j : ℕ) : 0 < Z' j := M.bulk.referenceNormalization_pos (j - 1)
  have hzero : Z' 0 = 1 := by
    change M.bulk.referenceNormalization 0 = 1
    rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero]
  have hdelay {b : ℝ} (hb : 0 ≤ b) (h : ∀ j, |Z (j + 1) / Z j - 1| ≤ b) :
      ∀ j, |Z' (j + 1) / Z' j - 1| ≤ b := by
    intro j
    cases j with
    | zero =>
      change |Z 0 / Z 0 - 1| ≤ b
      rwa [div_self (M.bulk.referenceNormalization_pos 0).ne', sub_self, abs_zero]
    | succ j => exact h j
  let H := M.bulk.flow
  have hflow : ∃ C : ℝ, 0 < C ∧ ∀ j, |Z' (j + 1) / Z' j - 1| ≤
      C * (|H.t| + (H.delta + infraredScale M.infrared.shell 0 * |H.t| + H.t ^ 2)) ^ 2 := by
    obtain ⟨C, hC, hn⟩ := H.referenceNormalization_ratio
    refine ⟨C, hC, hdelay (by positivity) ?_⟩
    simpa only [Z, M.bulk.referenceNormalization_eq_flow, H] using hn
  let H' := { H with
    referenceNormalization := Z'
    referenceNormalization_pos := hpos
    referenceNormalization_zero := hzero
    referenceNormalization_ratio := hflow }
  have hbulk : ∃ C : ℝ, 0 < C ∧ ∀ j, |Z' (j + 1) / Z' j - 1| ≤ C * M.bulk.dBeta ^ 2 := by
    obtain ⟨C, hC, hn⟩ := M.bulk.referenceNormalizationBound
    exact ⟨C, hC, hdelay (by positivity) hn⟩
  let B' := { M.bulk with
    flow := H'
    referenceNormalization := Z'
    referenceNormalization_pos := hpos
    referenceNormalization_eq_flow := rfl
    referenceNormalizationBound := hbulk }
  exact { M with bulk := B' }

/-- The volume density of the Gaussian logarithms from the causal
absorptions, starting at the first successor cutoff. It is fixed by the
matched dispersion and normalization before the volume and character
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def LastModeMatchedDispersion.causalQuadraticBulkDensity
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) : ℂ :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let Z := M.bulk.referenceNormalization
  let z j := Z (j + 1) / Z j - 1
  let smooth j := ∑ ν : Fin 2, ∫ k : FourierTorus,
    lastModeGridSmoothLog M.infrared (z j) (j + 1)
      (lastModeCenteredMomentum (k - rgFourierProjection (M.infrared.shell.p ν)))
  let residual j := ∑ ν : Fin 2, ∫ k,
    lastModePeriodicLogResidual M.infrared (Z j) (z j) (j + 1) ν k
  ((∑' j, smooth j) + (∑' j, residual j)) / ((2 * Real.pi)^2 : ℝ)

private theorem lastMode_delayNormalization_ratio_zero
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    (lastMode_delayNormalization M).bulk.referenceNormalization 1 /
      (lastMode_delayNormalization M).bulk.referenceNormalization 0 - 1 = 0 := by
  change M.bulk.referenceNormalization 0 / M.bulk.referenceNormalization 0 - 1 = 0
  rw [div_self (M.bulk.referenceNormalization_pos 0).ne', sub_self]

private theorem lastMode_delayNormalization_z_zero
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    (lastMode_delayNormalization M).torusHistory.z 1 = 0 := by
  let Z := (lastMode_delayNormalization M).bulk.referenceNormalization
  change (Z 1 : ℂ) / (Z 0 : ℂ) - 1 = 0
  rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    show Z 1 / Z 0 - 1 = 0 from lastMode_delayNormalization_ratio_zero M, Complex.ofReal_zero]

private theorem lastMode_delayNormalization_absRatio
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ j, ‖M.torusHistory.z (j + 1)‖ ≤ η) :
    ∀ j, |(lastMode_delayNormalization M).bulk.referenceNormalization (j + 1) /
      (lastMode_delayNormalization M).bulk.referenceNormalization j - 1| ≤ η := by
  intro j
  cases j with
  | zero => rwa [lastMode_delayNormalization_ratio_zero M, abs_zero]
  | succ j =>
    let Z := M.bulk.referenceNormalization
    have he : M.torusHistory.z (j + 1) = ((Z (j + 1) / Z j - 1 : ℝ) : ℂ) := by
      change (Z (j + 1) : ℂ) / (Z j : ℂ) - 1 = _
      push_cast
      rfl
    change |Z (j + 1) / Z j - 1| ≤ η
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using h j

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_causalQuadraticBulkDensity_eq_of_summable
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let M' := lastMode_delayNormalization M
    let Z' := M'.bulk.referenceNormalization
    let z' j := Z' (j + 1) / Z' j - 1
    let smooth j := ∑ ν : Fin 2, ∫ k : FourierTorus,
      lastModeGridSmoothLog M.infrared (z' j) j
        (lastModeCenteredMomentum (k - rgFourierProjection (M.infrared.shell.p ν)))
    let residual j := ∑ ν : Fin 2, ∫ k,
      lastModePeriodicLogResidual M.infrared (Z' j) (z' j) j ν k
    Summable smooth → Summable residual →
      M.causalQuadraticBulkDensity = M'.quadraticBulkDensity := by
  intro _ M' Z' z' smooth residual hs hr
  have hz₀ : z' 0 = 0 := lastMode_delayNormalization_ratio_zero M
  have hs₀ : smooth 0 = 0 := by simp [smooth, hz₀, lastModeGridSmoothLog]
  have hr₀ : residual 0 = 0 := by
    simp [residual, hz₀, lastModePeriodicLogResidual, lastModeGridQuadraticLog, lastModeGridSmoothLog]
  have hshift (f : ℕ → ℂ) (h : Summable f) (h₀ : f 0 = 0) :
      (∑' j, f (j + 1)) = ∑' j, f j := by
    simpa only [Finset.sum_range_one, h₀, zero_add] using h.sum_add_tsum_nat_add 1
  change ((∑' j, smooth (j + 1)) + (∑' j, residual (j + 1))) / _ =
    ((∑' j, smooth j) + (∑' j, residual j)) / _
  rw [hshift smooth hs hs₀, hshift residual hr hr₀]

set_option backward.isDefEq.respectTransparency false in
/-- The full retimed discarded quadratic logarithm, including the
effect of mode deletion, differs from its bulk term by (O(Edelta^2)).
The inserted bare step has zero logarithm. Its use in the quadrature
proof shifts the cutoff index by one while preserving the (Z_j) and
the deletion telescope of the physical absorptions (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalDiscardedQuadraticLog_bulkError_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) {H b Vcap Scap : ℝ}
    (hH : 0 < H) (hb : 0 < b) (hVcap : 0 ≤ Vcap) :
    ∃ ε K : ℝ, ∃ N₀ : ℕ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (S : LastModeMovingCoordinates T y) (J : ℕ),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → N₀ ≤ T.scale →
      (rgTorusVolume T : ℝ) ≤ Vcap * (T.scale : ℝ)^2 →
      b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell (J + 1) →
      (T.scale : ℝ) * infraredScale M.infrared.shell (J + 1) ≤ Scap →
      ∀ E : ℝ, 0 ≤ E → E * δ^2 ≤ ε →
      (∀ j, ‖M.torusHistory.z (j + 1)‖ ≤ E * δ^2) →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      (∀ ν, rgFourierProjection (M.infrared.shell.p ν + S.q ν) = S.mode ν) →
      (∀ ν, ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (M.infrared.shell.p ν))) →
      (∀ ν, ‖S.q ν‖ < Real.pi) →
      (∀ j ≤ J + 1, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      ∀ (ω : Fin S.discarded → Fin 2),
      sourceFastSetup S.family S.member = M.physical →
      (∀ i, 0 < adaptedInfraredCutoff M.infrared 0
        (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i)))) →
      let Z := M.bulk.referenceNormalization
      let z j := Z (j + 1) / Z j - 1
      let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      let L ν := linearDispersion M.infrared.shell ν
      let R ν q := localDispersion M.infrared.shell ν q - L ν q
      ‖(∑ j ∈ Finset.range J, ∑ i, Complex.log (1 +
          (z j : ℂ) * (adaptedInfraredCutoff M.infrared (j + 1) (x i) : ℂ) * L (ω i) (x i) /
            (L (ω i) (x i) + R (ω i) (x i) / (Z j : ℂ)))) +
        2 * (∑ j ∈ Finset.range J, Complex.log (1 + M.torusHistory.z (j + 1))) -
        (rgTorusVolume T : ℂ) * M.causalQuadraticBulkDensity‖ ≤ K * E * δ^2 := by
  obtain ⟨ε, K, N₀, he, hK, herr⟩ := lastMode_discardedQuadraticLog_bulkError_le_of_matchedFamily
    F hH hb hVcap
  obtain ⟨eR, _, heR, _, hres⟩ := lastMode_residualGrid_bulkTail_le_of_matchedFamily F
  refine ⟨min ε (min eR (1 / 2)), K, N₀, lt_min he (lt_min heR (by norm_num)), hK, ?_⟩
  intro a β δ w Dk M hM hχ T y S J hs hN hlarge hv hlo hhi E hE he' hz
    hnear hmode hdist hshort hp ω hP hactive Z z x L R
  let M' := lastMode_delayNormalization M
  let S' := { S with J := J + 1 }
  let Z' := M'.bulk.referenceNormalization
  let z' j := Z' (j + 1) / Z' j - 1
  have hz' (j : ℕ) : ‖M'.torusHistory.z (j + 1)‖ ≤ E * δ^2 := by
    cases j with
    | zero => rw [lastMode_delayNormalization_z_zero M, norm_zero]; positivity
    | succ j => exact hz j
  have hgrid₀ (i : Fin S.discarded) :
      lastModeGridQuadraticLog M.infrared (Z' 0) (z' 0) 0 (ω i) (x i) = 0 := by
    have hz₀ : z' 0 = 0 := lastMode_delayNormalization_ratio_zero M
    simp [lastModeGridQuadraticLog, lastModeGridSmoothLog, hz₀]
  have hgrid (j : ℕ) (i : Fin S.discarded) :
      lastModeGridQuadraticLog M.infrared (Z' (j + 1)) (z' (j + 1)) (j + 1) (ω i) (x i) =
        Complex.log (1 + (z j : ℂ) *
          (adaptedInfraredCutoff M.infrared (j + 1) (x i) : ℂ) * L (ω i) (x i) /
            (L (ω i) (x i) + R (ω i) (x i) / (Z j : ℂ))) := by
    have hn : x i ≠ 0 := lastMode_discardedChartDifference_ne_zero M S hnear i (ω i)
    simp only [lastModeGridQuadraticLog, ite_eq_right hn]
    rfl
  have hlog (j : ℕ) :
      Complex.log (1 + M'.torusHistory.z (j + 1 + 1)) =
        Complex.log (1 + M.torusHistory.z (j + 1)) := rfl
  have hη : 0 ≤ E * δ^2 := by positivity
  have hbRatio := lastMode_delayNormalization_absRatio M hη hz
  have hbulk := lastMode_causalQuadraticBulkDensity_eq_of_summable M
    (lastMode_smoothGridLog_bulkTail_le M.infrared z' (E * δ^2) hη
      (he'.trans ((min_le_right _ _).trans (min_le_right _ _))) hbRatio 0).1.of_norm
    (hres a M' hM (E * δ^2) hη
      (he'.trans ((min_le_right _ _).trans (min_le_left _ _))) hbRatio).1.of_norm
  have ht := herr a M' hM hχ T y S' hs hN hlarge hv hlo hhi E hE
    (he'.trans (min_le_left _ _)) hz'
    hnear hmode hdist hshort hp ω hP hactive
  change ‖(∑ j ∈ Finset.range (J + 1), ∑ i,
      lastModeGridQuadraticLog M.infrared (Z' j) (z' j) j (ω i) (x i)) +
    2 * (∑ j ∈ Finset.range (J + 1), Complex.log (1 + M'.torusHistory.z (j + 1))) -
    (rgTorusVolume T : ℂ) * M'.quadraticBulkDensity‖ ≤ _ at ht
  rw [hbulk]
  simpa only [Finset.sum_range_succ', hgrid, hgrid₀, Finset.sum_const_zero, hlog,
    show M'.torusHistory.z (0 + 1) = 0 from lastMode_delayNormalization_z_zero M,
    add_zero, Complex.log_one] using ht

set_option backward.isDefEq.respectTransparency false in
/-- The quadratic density of the absorptions has a common small-ratio
bound set before choosing the torus or the character (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalQuadraticBulkDensity_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      (∀ j, ‖M.torusHistory.z (j + 1)‖ ≤ η) → ‖M.causalQuadraticBulkDensity‖ ≤ K * η := by
  obtain ⟨eB, K, heB, hK, hbound⟩ := lastMode_quadraticBulkDensity_le_of_matchedFamily F
  obtain ⟨eR, _, heR, _, hres⟩ := lastMode_residualGrid_bulkTail_le_of_matchedFamily F
  refine ⟨min eB (min eR (1 / 2)), K, lt_min heB (lt_min heR (by norm_num)), hK, ?_⟩
  intro a β δ w Dk M hM η hη he hz
  let M' := lastMode_delayNormalization M
  let Z' := M'.bulk.referenceNormalization
  let z' j := Z' (j + 1) / Z' j - 1
  have hr := lastMode_delayNormalization_absRatio M hη hz
  have hz' (j : ℕ) : ‖M'.torusHistory.z (j + 1)‖ ≤ η := by
    cases j with
    | zero => rw [lastMode_delayNormalization_z_zero M, norm_zero]; exact hη
    | succ j => exact hz j
  rw [lastMode_causalQuadraticBulkDensity_eq_of_summable M
    (lastMode_smoothGridLog_bulkTail_le M.infrared z' η hη
      (he.trans ((min_le_right _ _).trans (min_le_right _ _))) hr 0).1.of_norm
    (hres a M' hM η hη (he.trans ((min_le_right _ _).trans (min_le_left _ _))) hr).1.of_norm]
  exact hbound a M' hM η hη (he.trans (min_le_left _ _)) hz'

set_option backward.isDefEq.respectTransparency false in
/-- Each discarded terminal covariance is of order (N) at the cutoff
(J+1) with physical normalization (Z_J). The bound also holds in the
output fields of the last retimed shell, with its changed covariance
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalTerminalCovariance_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) {H : ℝ} (hH : 0 < H) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 ≤ B ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (J : ℕ),
      rgTorusShapeNorm T ≤ H →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      let Z := M.bulk.referenceNormalization
      (∀ j ≤ J, |Z (j + 1) / Z j - 1| ≤ ε) →
      ∀ (i : Fin S.discarded) (ν : Fin 2),
        let q := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p ν)
        let L := linearDispersion M.infrared.shell ν q
        let R := localDispersion M.infrared.shell ν q - L
        let c := (Z J : ℂ) * ((adaptedInfraredCutoff M.infrared (J + 1) q : ℂ) /
          ((Z J : ℂ) * L + R))
        ‖c‖ ≤ B * (T.scale : ℝ) ∧
        ‖(M.torusHistory.fieldScale J ^ 2)⁻¹ * c‖ ≤ (1 + ε) * B * (T.scale : ℝ) := by
  obtain ⟨ε, B, he, hB, hbound⟩ := lastMode_terminalCovariance_le_of_matchedFamily F hH
  refine ⟨ε, B, he, hB, ?_⟩
  intro a β δ w Dk M hM T y S J hshape hnear Z hz i ν q L R c
  let M' := lastMode_delayNormalization M
  let S' := { S with J := J + 1 }
  have hratio (j : ℕ) (hj : j < S'.J) :
      |M'.bulk.referenceNormalization (j + 1) / M'.bulk.referenceNormalization j - 1| ≤ ε := by
    cases j with
    | zero =>
      rw [show M'.bulk.referenceNormalization 1 / M'.bulk.referenceNormalization 0 - 1 = 0 from
        lastMode_delayNormalization_ratio_zero M, abs_zero]
      exact he.le
    | succ j =>
      change |Z (j + 1) / Z j - 1| ≤ ε
      exact hz j (by change j + 1 < J + 1 at hj; omega)
  have hC : ‖c‖ ≤ B * (T.scale : ℝ) := hbound a M' hM S' hshape hnear hratio i ν
  refine ⟨hC, ?_⟩
  have hZ₀ : 0 < Z J := M.bulk.referenceNormalization_pos J
  have hZ₁ : 0 < Z (J + 1) := M.bulk.referenceNormalization_pos (J + 1)
  have hs : (M.torusHistory.fieldScale J ^ 2)⁻¹ = ((Z (J + 1) / Z J : ℝ) : ℂ) := by
    change (((Real.sqrt (Z J / Z (J + 1)) : ℝ) : ℂ) ^ 2)⁻¹ = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg hZ₀.le hZ₁.le),
      ← Complex.ofReal_inv, inv_div]
  have hratio' : Z (J + 1) / Z J ≤ 1 + ε := by linarith [(abs_le.mp (hz J le_rfl)).2]
  rw [norm_mul, hs, Complex.norm_of_nonneg (div_nonneg hZ₁.le hZ₀.le), mul_assoc]
  exact mul_le_mul hratio' hC (norm_nonneg _) (by positivity)

end TiltedIsing.Impl.Transfer
