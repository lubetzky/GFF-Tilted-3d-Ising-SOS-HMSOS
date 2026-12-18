-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
public import TiltedIsing.Impl.Reference.SelectedCenteredVacuumBudget
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import Mathlib.Tactic

/-! # The actual finite vacuum on the selected centered shell-zero pencil -/

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On the selected shell-zero pencil, the actual finite vacuum is
nonzero throughout the displacement-scaled disc. Its connected vacuum
sum retains the restored area and the signed ordinary and kinetic input. -/
theorem selectedCenteredZeroLog_vacuum_summable
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d C κ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ),
        ‖g‖ < d → ∀ {L : ℝ}, 0 < L → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T := (c/2)*L
        1 ≤ T → ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ 1 x).toReal) ≤ 1 →
        let F n := scalarPart (nativeCenteredLogCoefficient D g w L 0 x τ n)
        (∀ n : ℕ, ‖F (n+1)‖ₑ ≤ ENNReal.ofReal (T^2 * C * ‖g‖) * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
        Summable (fun n => ‖F n‖) ∧
        scalarPart (nativeCenteredOrdinaryWeight D g w L 0 x τ) ≠ 0 := by
  classical
  obtain ⟨Γ, B, κ, hΓ, hB, hκ, H⟩ := selectedCenteredZeroVacuum_arity_sum_le P
  let ρ := 1 + 4 * Real.sqrt Γ
  have hρ : 1 ≤ ρ := le_add_of_nonneg_right (by positivity : 0 ≤ 4 * Real.sqrt Γ)
  obtain ⟨du, C, k, hdu, hC, hk, U, Uplane, hPlane, hU⟩ :=
    selectedCenteredZeroInput_signedBudget P ρ (zero_lt_one.trans_le hρ)
  obtain ⟨dz, C', hdz, hC', hGuard⟩ := selectedNativeUV_kinetic_le P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  let d := min (min du dz) ((2 * θ * C)⁻¹)
  refine ⟨d, C, κ, lt_min (lt_min hdu hdz) (by positivity), hC, hκ, ?_⟩
  intro i g w hg L hL x τ D c T hSide hn hτ F
  let Q := packet7C3Parameters D
  let t := c/2
  letI periodPositive : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  let z := nativeStepRatio D g 0
  let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
  let b₀ := g / (Q.discriminant : ℂ)
  let K := Icc (s.val / (4 * (1+b*s.val))) (1/2)
  let width : K := ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  let side : {T : ℝ // 1 ≤ T} := ⟨T,hSide⟩
  let μ := nativeCenteredC3KineticCoefficient Q t T 0 z a
  let V := nativeCenteredZeroMeasure z b₀ (fun f hf β r => U f hf β width side r) μ
  let J := rescaleEven (1+z)⁻¹
    (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
      nativeCenteredKinetic Q c L 0 z)
  have hgu : ‖g‖ < du := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgz : ‖g‖ < dz := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hz : ‖z‖ ≤ 1/2 := (hGuard i g hgz).2.1
  have hInput := (hU i g hgu).2 L hL hSide
  obtain ⟨hmass, hcoord, hsum⟩ := hInput.2.2.2.2 hρ
  let mass := ∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation univ
  have hm : mass ≤ ENNReal.ofReal (C * ‖g‖) := hmass
  haveI hV (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V l).variation := by
    refine ⟨lt_of_le_of_lt (le_trans ?_ (ENNReal.le_tsum
      (f := fun l => ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation univ) l))
        (hm.trans_lt ENNReal.ofReal_lt_top)⟩
    apply le_mul_of_one_le_left'
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
  have hsmall : ENNReal.ofReal θ * mass ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hcut : ‖g‖ ≤ (2 * θ * C)⁻¹ := hg.le.trans (min_le_right _ _)
    have htwo : 2 * (θ * (C * ‖g‖)) ≤ 1 := by
      have h := (le_div_iff₀ (show 0 < 2 * θ * C by positivity)).mp
        (show ‖g‖ ≤ 1 / (2 * θ * C) by simpa only [one_div] using hcut)
      simpa only [mul_left_comm, mul_assoc, mul_comm] using h
    have hreal : θ * (C * ‖g‖) ≤ 1/2 := by linarith only [htwo]
    refine (mul_le_mul' le_rfl hm).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have he (l : NativeCenteredZeroIndex) : Even (nativeCenteredZeroDegree l) := by
    cases l with
    | inl l => exact l.1.property.2
    | inr l => change Even 2; decide
  have hmesh : planeNorm (adaptedMode L (0,0)) ≤ packet7InitialRadius D / 2^0 := by
    simpa only [pow_zero, div_one] using (Finset.mem_filter.mp hn).2.le
  have hp : ‖adaptedMode L (0,0)‖ ≤ c :=
    (norm_le_planeNorm _).trans ((Finset.mem_filter.mp hn).2.le)
  have hA : 4 * Real.sqrt Γ ≤ ρ := by dsimp [ρ]; linarith
  let Cτ l := nativeReceivingCovariance D g L 0 l * (1 + τ * nativeCenteredCovarianceDirection D g w L 0 x l)
  let A := (volume : Measure (ReferenceUVSquareTorus T)) univ
  have Hf (n : ℕ) : ‖F (n+1)‖ₑ ≤ ENNReal.ofReal (T^2 * C * ‖g‖) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    rw [show F (n+1) = scalarPart (stepLogCoefficient Cτ (substitute J) (n+1)) from
      (nativeCenteredLogCoefficient_eq_localizedKinetic D g w L 0 x τ (n+1) hmesh).1]
    have h := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
      nativeCenteredZeroDegree c L T a nativeCenteredZeroColors V Cτ scalarPart J (n+1) hcoord hsum
    have Hₙ := (H i g w hL x τ hz hp hτ nativeCenteredZeroDegree nativeCenteredZeroColors he V
      ρ hA hsmall).1 n
    refine le_trans ?_ (Hₙ.trans ?_)
    · rw [← ENNReal.tsum_mul_left]
      apply h.enorm_le_of_bounded ENNReal.summable.hasSum
      intro p
      rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
    · change A * mass * (2 : ℝ≥0∞)⁻¹ ^ n ≤ _
      rw [show A = ENNReal.ofReal (T^2) from referenceUV_squareTorus_haarArea T Fact.out]
      refine mul_le_mul' ((mul_le_mul' le_rfl hm).trans_eq ?_) le_rfl
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  have hplus : Summable fun n => ‖F (n+1)‖ := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have h := ENNReal.tsum_le_tsum Hf
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two] at h
    exact (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))).ne
  have hs : Summable fun n => ‖F n‖ := (summable_nat_add_iff 1).mp hplus
  have hUV := hInput.2.1
  let e := substitute (gmt20NativeShellInput Q c L z
    (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L))
  have hzero : scalarPart e = 0 :=
    scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L 0 hUV (by simp)
  have hseries (n : ℕ) :
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick Cτ) e) n =
        F n := by
    rw [vacuumLogCoefficient_eq_cumulant]
    change _ = scalarPart (stepLogCoefficient Cτ e n)
    rw [stepLogCoefficient_eq_cumulant, scalarPart_phiEmbed, map_smul, smul_eq_mul]
  refine ⟨Hf, hs, ?_⟩
  change scalarPart (partialWick Cτ (expTrunc e)) ≠ 0
  apply scalarPart_partialWick_expTrunc_ne_zero_of_summable Cτ hzero
  simpa only [hseries] using hs

end TiltedIsing.Impl.Reference.Packet7R1
