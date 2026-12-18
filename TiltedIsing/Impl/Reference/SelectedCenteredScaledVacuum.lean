-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredVacuumBudget
public import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
public import TiltedIsing.Impl.Reference.ReceivingScalar
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import Mathlib.Tactic

/-! # Vacuum guard from the engineering-scale ordinary input -/

public section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A small engineering-scale ordinary input gives an absolutely
summable connected vacuum and a nonzero finite centered-pencil vacuum.
Low-mode reconstruction of the supplied words suffices, since the
pencil is supported in the incoming shell mask. The bound retains the
shell area factor `T^2 * r^2` (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedCenteredLog_vacuum_summable_of_scaledInputSeries
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ B κ : ℝ, 1 ≤ Γ ∧ 0 < B ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        planeNorm (adaptedMode L (0,0)) ≤ c / 2^j →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal) ≤ 1 →
        (∀ᶠ N : ℤ in atTop, scalarPart
          (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
        (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
        ∀ [Fact (0 < T)] {I : Type*} (f : I → ℕ) (hf : ∀ l, Even (f l))
          (β : ∀ l, Fin (f l) → Bool × Bool)
          (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation],
        ∀ A : ℝ, 4 * Real.sqrt Γ ≤ A →
          let mass := ∑' l, ENNReal.ofReal (A^(f l)) *
            (ENNReal.ofReal (r^(f l/2) / r^2) * (U l).variation Set.univ)
          mass < ⊤ →
          ENNReal.ofReal (B/Γ) * mass ≤ (2 : ℝ≥0∞)⁻¹ →
          ∀ J : Alg (irDim c L),
          nativeReceivingLowModeProjection c L j J =
            nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) →
          let Y l := nativeCenteredPairedWord c L T a (β l) (U l)
          (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)) →
          let F n := scalarPart (nativeCenteredLogCoefficient D g w L j x τ n)
          (∀ n : ℕ, ‖F (n+1)‖ₑ ≤ ENNReal.ofReal (T^2 * r^2) * mass * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
          Summable (fun n => ‖F n‖) ∧
          scalarPart (nativeCenteredOrdinaryWeight D g w L j x τ) ≠ 0 := by
  classical
  obtain ⟨Γ, B, κ, hΓ, hB, hκ, H⟩ := selectedCenteredVacuum_arity_sum_scaled_le P
  refine ⟨Γ, B, κ, hΓ, hB, hκ, ?_⟩
  intro i g w L hL j x τ D Q c t T a r hz hmesh hτ hUV hIR _ I f hf β U _ A hA
    mass hFin hsmall J hMask Y hcoord hsum F
  have hp : ‖adaptedMode L (0,0)‖ ≤ c*r :=
    (norm_le_planeNorm _).trans (by simpa only [div_eq_mul_inv] using hmesh)
  let C l := nativeReceivingCovariance D g L j l *
    (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
  have hcov (l : Fin (irDim c L)) (hl : l ∉ lowShellModes c L j) : C l = 0 := by
    change nativeReceivingCovariance D g L j l *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x l) = 0
    rw [show nativeReceivingCovariance D g L j l = 0 from
      Q.shellCovariance_eq_zero_off_lowShellModes c (packet7Radius_pos D) L j
        (nativeStepRatio D g j) l hl, zero_mul]
  have hRead (n : ℕ) : F n = scalarPart (stepLogCoefficient C (substitute J) n) := by
    have hloc := (nativeCenteredLogCoefficient_eq_localizedKinetic D g w L j x τ n hmesh).1
    change F n = scalarPart (stepLogCoefficient C
      (substitute (nativeCenteredPositionInput D g L j)) n) at hloc
    rw [hloc]
    have he := projectedStepLog_congr C (lowShellModes c L j) hcov ∅ (by simp)
      J (nativeCenteredPositionInput D g L j) hMask n
    have hscalar (Z : Alg (irDim c L)) :
        scalarPart (torus (fun _ => 0) Z) = scalarPart Z := by
      simp [scalarPart, Module.Basis.coord_apply, repr_torus]
    have hm := (congrArg (scalarPart : Alg (irDim c L) →ₗ[ℂ] ℂ) he).symm
    change scalarPart (torus (fun l => if l ∈ (∅ : Finset _) then 1 else 0)
      (stepLogCoefficient C (substitute (nativeCenteredPositionInput D g L j)) n)) =
      scalarPart (torus (fun l => if l ∈ (∅ : Finset _) then 1 else 0)
        (stepLogCoefficient C (substitute J) n)) at hm
    simp only [Finset.notMem_empty, ite_false] at hm
    exact (hscalar _).symm.trans (hm.trans (hscalar _))
  have Hf (n : ℕ) : ‖F (n+1)‖ₑ ≤
      ENNReal.ofReal (T^2 * r^2) * mass * (2 : ℝ≥0∞)⁻¹ ^ n := by
    rw [hRead]
    have h := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
      f c L T a β U C scalarPart J (n+1) hcoord hsum
    have Hn := (H i g w hL j x τ hz hp hτ f β hf U A hA hsmall).1 n
    refine le_trans ?_ (Hn.trans_eq ?_)
    · rw [← ENNReal.tsum_mul_left]
      apply h.enorm_le_of_bounded ENNReal.summable.hasSum
      intro p
      rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
    · rw [referenceUV_squareTorus_haarArea T Fact.out, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hplus : Summable fun n => ‖F (n+1)‖ := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have h := ENNReal.tsum_le_tsum Hf
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two] at h
    exact (h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFin)
      (by norm_num))).ne
  have hs : Summable fun n => ‖F n‖ := (summable_nat_add_iff 1).mp hplus
  let e := substitute (gmt20NativeShellInput Q c L (nativeStepRatio D g j)
    (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L))
  have hzero : scalarPart e = 0 :=
    scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR
  have hseries (n : ℕ) :
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) e) n =
        F n := by
    rw [vacuumLogCoefficient_eq_cumulant]
    change _ = scalarPart (stepLogCoefficient C e n)
    rw [stepLogCoefficient_eq_cumulant, scalarPart_phiEmbed, map_smul, smul_eq_mul]
  refine ⟨Hf, hs, ?_⟩
  change scalarPart (partialWick C (expTrunc e)) ≠ 0
  apply scalarPart_partialWick_expTrunc_ne_zero_of_summable C hzero
  simpa only [hseries] using hs

end TiltedIsing.Impl.Reference.Packet7R1
