-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSampledShell
import all TiltedIsing.Impl.Reference.C3QuarticSampledShell
public import TiltedIsing.Impl.Reference.C3WardVacuumLine
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import TiltedIsing.Impl.Reference.C3FixedStopGaussian
import TiltedIsing.Impl.RG.InfraredCovarianceShellScaling
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # Transport of a signed occupied shell line to the sampled chart -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

private theorem chart_map_volume (P : GMT20Parameters) :
    (volume : Measure (ℝ × ℝ)).map P.chart = volume := by
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have he := volume_preserving_piFinTwo (fun _ => ℝ)
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![P.sqrtDisc⁻¹ * P.beta1, P.sqrtDisc⁻¹ * P.beta2;
       -(P.sqrtDisc⁻¹ * P.alpha1), -(P.sqrtDisc⁻¹ * P.alpha2)]
  have hd : A.det = 1 := by
    rw [Matrix.det_fin_two]
    change P.sqrtDisc⁻¹ * P.beta1 * (-(P.sqrtDisc⁻¹ * P.alpha2)) -
      P.sqrtDisc⁻¹ * P.beta2 * (-(P.sqrtDisc⁻¹ * P.alpha1)) = 1
    calc
      _ = (P.sqrtDisc⁻¹)^2 * P.discriminant := by
        unfold GMT20Parameters.discriminant
        ring
      _ = 1 := by rw [← P.sqrtDisc_sq]; field_simp [P.sqrtDisc_pos.ne']
  have ha : A.det ≠ 0 := by simp [hd]
  have hA : P.chart = e ∘ (Matrix.toLin' A) ∘ e.symm := by
    funext x
    rcases x with ⟨x,y⟩
    ext <;>
      simp [e, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        GMT20Parameters.chart] <;> ring
  rw [hA, ← Measure.map_map he.measurable
    ((Matrix.toLin' A).continuous_of_finiteDimensional.measurable.comp e.symm.measurable),
    ← Measure.map_map (Matrix.toLin' A).continuous_of_finiteDimensional.measurable e.symm.measurable,
    (he.symm e).map_eq, Real.map_matrix_volume_pi_eq_smul_volume_pi ha, hd]
  rw [inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  exact he.map_eq

/-- The momentum chart has determinant one. Its transpose transports the
position in the inverse Fourier transform. -/
theorem packet7C3_shellInverseFourier_chart (P : GMT20Parameters)
    (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation m x =
      shellInverseFourierInterpolation (m ∘ P.chart) (P.chartTranspose x) := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := P.chart
      invFun := P.chartInv
      left_inv := P.chartInv_chart
      right_inv := P.chart_chartInv
      measurable_toFun := by change Measurable P.chart; unfold GMT20Parameters.chart; fun_prop
      measurable_invFun := by change Measurable P.chartInv; unfold GMT20Parameters.chartInv; fun_prop }
  let F q := m q * Complex.exp (Complex.I * (momentumPairing q x : ℂ))
  have hmap : Measure.map e (volume : Measure (ℝ × ℝ)) = volume := chart_map_volume P
  have hInt : (∫ q, F q) = ∫ q, F (P.chart q) := by
    have h := integral_map_equiv (μ := (volume : Measure (ℝ × ℝ))) e F
    rwa [hmap] at h
  have hPair (q : ℝ × ℝ) :
      momentumPairing (P.chart q) x = momentumPairing q (P.chartTranspose x) :=
    P.dot_chart q x
  unfold shellInverseFourierInterpolation
  change ((2 * Real.pi)^2)⁻¹ • (∫ q, F q ∂(volume : Measure (ℝ × ℝ))) = _
  rw [hInt]
  simp only [F, hPair, Function.comp_apply, Measure.volume_eq_prod]

/-- Transport of the radius-two shell to physical momenta. The sampled
bare shell supplies the numerator, and the native denominator uses the
outgoing cutoff at depth `j+1` (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Selected_scaledShellMultiplier_eq_dressedBare
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s₀ : {x : ℝ // 0 < x}}
    {b : ℝ} (B : VacuumPacketOneMember W support s₀ b)
    (i : W.weights × DressedSourceParameter s₀.val b)
    (j : ℕ) (z : ℂ) (w : Fin 2) (q : ℝ × ℝ) :
    let G := packet7C3SelectedChart B i
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G w)
    packet7C3WardVacuumMultiplier P 2 j z ω q =
      (s : ℂ) * (criticalComplexShells G (fun _ => 0) true j w (P.chart (s • q)) /
        (1 + z * (adaptedInfraredCutoff G (j+1) (P.chart (s • q)) : ℂ))) := by
  intro G P s ω
  have hs : 0 < s := packet7C3PositionScale_pos G
  have hc : packet7InitialRadius G = 2*s := by dsimp only [s]; ring
  have h := packet7C3Selected_shellMultiplier_eq_sampled B i j (fun _ => 0) w (P.chart (s • q))
  change P.shellMultiplier (packet7InitialRadius G) j 0 ω (P.chartInv (P.chart (s • q))) =
    criticalComplexShells G (fun _ => 0) true j w (P.chart (s • q)) at h
  rw [P.chartInv_chart] at h
  have hCut (k : ℕ) : P.irCutoff (packet7InitialRadius G) k (s • q) = P.irCutoff 2 k q := by
    rw [hc]
    unfold irCutoff irProfile
    rw [planeNorm_smul, abs_of_pos hs]
    congr 1
    field_simp [hs.ne']
  have hShell : P.irShell (packet7InitialRadius G) j (s • q) = P.irShell 2 j q := by
    simp only [irShell, hCut]
  have hOutgoing : adaptedInfraredCutoff G (j+1) (P.chart (s • q)) = P.irCutoff 2 (j+1) q := by
    rw [← nativeCutoff_eq_sampled G (packet7C3SelectedChart_profile B i), P.chartInv_chart, hCut]
  rw [← h, hOutgoing, packet7C3WardVacuumMultiplier, GMT20Parameters.shellMultiplier, absorbedShell,
    hShell, dispersion_chart_smul]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  simp only [zero_mul, add_zero, mul_one, div_one, div_eq_mul_inv, mul_inv_rev]
  linear_combination (P.irShell 2 j q : ℂ) * (1 + z * (P.irCutoff 2 (j+1) q : ℂ))⁻¹ *
    (P.dispersion ω (P.chart q))⁻¹ * (inv_mul_cancel₀ hsC).symm

/-- The signed physical plane line for an occupied history. The factor
`-√Δ/s` includes the retained-probe field units and the length dilation. -/
theorem packet7C3Selected_planeShellLine_eq_dressedBare
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s₀ : {x : ℝ // 0 < x}}
    {b : ℝ} (B : VacuumPacketOneMember W support s₀ b)
    (i : W.weights × DressedSourceParameter s₀.val b)
    (j : ℕ) (z : ℂ) (w : Fin 2) (x : ℝ × ℝ) :
    let G := packet7C3SelectedChart B i
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G w)
    let m q := criticalComplexShells G (fun _ => 0) true j w q /
      (1 + z * (adaptedInfraredCutoff G (j+1) q : ℂ))
    (-(P.sqrtDisc : ℂ)) * shellInverseFourierInterpolation
      (packet7C3WardVacuumMultiplier P 2 j z ω)
      (nativeUVC3PositionEquiv P s (packet7C3PositionScale_pos G) x) =
    (-(P.sqrtDisc : ℂ) / (s : ℂ)) * shellInverseFourierInterpolation m x := by
  intro G P s ω m
  have hs : 0 < s := packet7C3PositionScale_pos G
  have hMultiplier : packet7C3WardVacuumMultiplier P 2 j z ω =
      fun q => (s : ℂ) * (m ∘ P.chart) (s • q) :=
    funext (packet7C3Selected_scaledShellMultiplier_eq_dressedBare B i j z w)
  have hPosition : nativeUVC3PositionEquiv P s hs x = s • P.chartTranspose x := rfl
  have hFourier := (packet7C3_shellInverseFourier_chart P m x).trans
    (shellInverseFourierInterpolation_rescale (m ∘ P.chart) s hs (P.chartTranspose x))
  rw [hMultiplier, hPosition, hFourier, ← mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]

/-- On each retained antiperiodic mode, the actual prepared native
covariance is the sampled shell times the Fourier area. Replacing the
prepared input by the unsubtracted interaction also changes the
covariance, by the exact kinetic denominator and the field ratio. -/
theorem packet7C3Selected_shellCovariances_at_retainedMode
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s₀ : {x : ℝ // 0 < x}}
    {b : ℝ} (B : VacuumPacketOneMember W support s₀ b)
    (i : W.weights × DressedSourceParameter s₀.val b)
    (L : ℝ) (hL : 0 < L) (j : ℕ) (z : ℕ → ℂ) (w : Fin 2) (n : ℤ × ℤ)
    (hn : n ∈ irModes (packet7InitialRadius (packet7C3SelectedChart B i)) L)
    (hz : ‖z j‖ < 1) :
    let G := packet7C3SelectedChart B i
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G w)
    let k := irEquiv c L (⟨n,hn⟩,ω)
    let q := P.modeMomentum L n
    let χ h := (adaptedInfraredCutoff G h q : ℂ)
    let M := criticalComplexShells G z true j w q
    P.shellCovariance c L j (z j) k = (L : ℂ)^2 * M ∧
      (1 + z j * χ j) * M = (1 + z j) * (1 + z j * χ (j+1)) *
        (packet7C3WardShellVacuumCovariance P c L j (z j) k / (L : ℂ)^2) := by
  intro G P c ω k q χ M
  have h := packet7C3Selected_shellMultiplier_eq_sampled B i j z w q
  change P.shellMultiplier c j (z j) ω (P.chartInv (P.chart (adaptedMode L n))) = M at h
  rw [P.chartInv_chart] at h
  have hχ (a : ℕ) : χ a = (P.irCutoff c a (adaptedMode L n) : ℂ) := by
    change ((adaptedInfraredCutoff G a (P.chart (adaptedMode L n)) : ℝ) : ℂ) = _
    rw [← nativeCutoff_eq_sampled G (packet7C3SelectedChart_profile B i), P.chartInv_chart]
  constructor
  · rw [← h]
    simp only [k, GMT20Parameters.shellCovariance, Equiv.symm_apply_apply, GMT20Parameters.shellMultiplier, modeMomentum]
    ring
  · rw [← h, hχ j, hχ (j+1)]
    simp only [k, packet7C3WardShellVacuumCovariance, Equiv.symm_apply_apply,
      GMT20Parameters.shellMultiplier, absorbedShell]
    have hIn := packet7C3_ratioGuard P c j (z j) hz (adaptedMode L n)
    have hOut := packet7C3_ratioGuard P c (j+1) (z j) hz (adaptedMode L n)
    have hArea := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')
    have hD := P.dispersion_modeMomentum_ne_zero hL ω n
    rw [modeMomentum]
    rw [modeMomentum] at hD
    field_simp [hIn, hOut, hArea, Complex.ofReal_ne_zero.mpr hL.ne', hD]

end TiltedIsing.Impl.Reference
