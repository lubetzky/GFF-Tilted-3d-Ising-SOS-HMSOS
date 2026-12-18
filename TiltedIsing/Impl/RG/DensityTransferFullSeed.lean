-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferInitialLimit
import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import Mathlib.Tactic

/-! # Uniform marked mass of the untrimmed moving UV seed -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The full calibrated moving UV insertion uses the same positive-order
measures as the trimmed initial row. Restoring its local atom gives
a uniformly bounded family with the signed read at every transfer. -/
theorem selectedNativeUVTransfer_fullWords_mass_and_limit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L), ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
      let T := c/2*L
      let window : Window := ⟨D, L, hL, 0⟩
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      let fullAmplitude := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ * (nativeDivisor D g 0)⁻¹
      let labels := nativeInitialColumnLabels (decide (w = 1))
      ∃ (μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (X₀ : (ℤ × ℤ) → Alg (irDim c L)),
        let U := nativeInitialColumnWords (decide (w = 1)) μ (fullAmplitude * nativeSourceUnitAtomAmplitude D g 0)
        let Utrim := nativeInitialColumnWords (decide (w = 1)) μ
          ((fullAmplitude - nativeFiniteDensity D g w L 0) * nativeSourceUnitAtomAmplitude D g 0)
        nativeJetFamilyMass (labels.degree 1) T κ ρ 1 1 (labels.directions 1) U ≤ ENNReal.ofReal C ∧
        nativeJetFamilyMass (labels.degree 1) T κ ρ 1 1 (labels.directions 1) Utrim ≤ ENNReal.ofReal C ∧
        X₀ 0 = nativeCalibratedInsertion D g w L 0 ∧
        ∀ (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))),
          Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n))
            atTop (𝓝 ((basis _).coord u (X₀ n))) ∧
          HasSum (fun l : NativeUVMarkedIndex ⊕ Unit => (basis _).coord u
            (finiteWindowTransferWord window (labels.colors 1 l) (labels.directions 1 l) (fun _ => n) (U l)))
            ((basis _).coord u (X₀ n)) ∧
          HasSum (fun l : NativeUVMarkedIndex ⊕ Unit => (basis _).coord u
            (finiteWindowTransferWord window (labels.colors 1 l) (labels.directions 1 l)
              (fun _ => n) (Utrim l)))
            ((basis _).coord u (X₀ n - nativeFiniteDensity D g w L 0 •
              nativeSourceUnitAtTransfer D g w L 0 n)) := by
  classical
  obtain ⟨κ, hκ, hSeed⟩ := selectedNativeUVTransfer_initialWords_cutoffLimit P
  obtain ⟨d₁, hd₁, hGuard⟩ := selectedNativeUVRestart_initialColumn_guards P
  let x := s.val / (4*(1 + b*s.val))
  have hx : 0 < x := by dsimp [x]; positivity [s.property, P.hb]
  refine ⟨κ, hκ, ?_⟩
  intro ρ hρ
  obtain ⟨d₀, A, hd₀, hA, hRows⟩ := hSeed ρ hρ
  let B := ρ^2/(x*s.val)
  have hB : 0 ≤ B := div_nonneg (sq_nonneg _) (mul_pos hx s.property).le
  have h2B : 0 ≤ 2*B := by positivity
  refine ⟨min d₀ (min d₁ 1), A + 2*B, lt_min hd₀ (lt_min hd₁ zero_lt_one),
    add_pos_of_pos_of_nonneg hA h2B, ?_⟩
  intro i D c
  filter_upwards [hRows i] with L hRowsL
  intro hL g hg w T window hT hRT fullAmplitude labels
  obtain ⟨μ, X₀, hTrim, -, hZero, hRead⟩ :=
    hRowsL hL g (ball_subset_ball (min_le_left ..) hg) w
  obtain ⟨hdiv, -, hCal⟩ := hGuard i w g
    (ball_subset_ball ((min_le_right ..).trans (min_le_left ..)) hg)
  have hg₁ : ‖g‖ ≤ 1 := (mem_ball_zero_iff.mp (ball_subset_ball
    ((min_le_right ..).trans (min_le_right ..)) hg)).le
  have hA₁ : A*‖g‖ ≤ A := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hg₁ hA.le
  have hTrimBound := hTrim.trans (ENNReal.ofReal_le_ofReal
    (hA₁.trans (le_add_of_nonneg_right h2B)))
  refine ⟨μ, X₀, ?_, hTrimBound, hZero, ?_⟩
  · let cal := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
    let ζ := (nativeDivisor D g 0)⁻¹
    let α := fullAmplitude - nativeFiniteDensity D g w L 0
    let U (γ : ℂ) := nativeInitialColumnWords (decide (w = 1)) μ
      (γ * nativeSourceUnitAtomAmplitude D g 0)
    let mass (γ : ℂ) (l : NativeUVMarkedIndex ⊕ Unit) :=
      nativeJetMass T κ ρ 1 1 (labels.directions 1 l) (U γ l)
    have hSupport : (∑' l : NativeUVMarkedIndex, mass fullAmplitude (.inl l)) ≤ ENNReal.ofReal A := by
      change (∑' l, mass α l) ≤ ENNReal.ofReal (A*‖g‖) at hTrim
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable] at hTrim
      exact le_trans (le_add_right le_rfl) (hTrim.trans (ENNReal.ofReal_le_ofReal hA₁))
    have hUnit : mass fullAmplitude (.inr ()) ≤ ENNReal.ofReal (2*B) := by
      change nativeJetMass T κ ρ 1 1 (fun _ : Fin 2 => [])
        (VectorMeasure.dirac 0 (cal * ζ * nativeSourceUnitAtomAmplitude D g 0)) ≤ _
      rw [mul_assoc, ← vectorMeasure_smul_dirac, nativeJetMass_smul_eq, ← vectorMeasure_smul_dirac]
      have hAtom : nativeJetMass T κ ρ 1 1 (fun _ : Fin 2 => [])
          ((nativeDivisor D g 0)⁻¹ ^ (2/2 : ℕ) • VectorMeasure.dirac
            (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (nativeSourceUnitAtomAmplitude D g 0)) =
          ENNReal.ofReal (ρ^2/(c/2*(packet7C3Parameters D).sqrtDisc)) :=
        nativeSourceUnitAtom_activity D g 0 hdiv T κ ρ 1 zero_lt_one
      rw [show ζ = (nativeDivisor D g 0)⁻¹ ^ (2/2 : ℕ) from (pow_one _).symm, hAtom]
      have hσ : x ≤ c/2 := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
      have hΔ : s.val ≤ (packet7C3Parameters D).sqrtDisc := packet7C3SelectedChart_sqrtDisc_ge P i
      have hSize : ρ^2/(c/2*(packet7C3Parameters D).sqrtDisc) ≤ B :=
        div_le_div_of_nonneg_left (sq_nonneg ρ) (mul_pos hx s.property)
          (mul_le_mul hσ hΔ s.property.le (hx.le.trans hσ))
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      exact mul_le_mul' (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hCal)
        (ENNReal.ofReal_le_ofReal hSize)
    change (∑' l, mass fullAmplitude l) ≤ _
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
      tsum_eq_single () (fun v hv => (hv (Subsingleton.elim v ())).elim),
      ENNReal.ofReal_add hA.le h2B]
    exact add_le_add hSupport hUnit
  · intro n u
    obtain ⟨hLimit, hSum, -⟩ := hRead n u
    refine ⟨hLimit, ?_, hSum⟩
    let unit := nativeSourceUnitAtTransfer D g w L 0 n
    let α := fullAmplitude - nativeFiniteDensity D g w L 0
    let read := (basis (irDim c L)).coord u
    let atom (γ : ℂ) := read (γ • unit)
    let t₀ : NativeUVMarkedIndex ⊕ Unit := .inr ()
    let term (γ : ℂ) (l : NativeUVMarkedIndex ⊕ Unit) := read (finiteWindowTransferWord window
      (labels.colors 1 l) (labels.directions 1 l) (fun _ => n)
      (nativeInitialColumnWords (decide (w = 1)) μ (γ * nativeSourceUnitAtomAmplitude D g 0) l))
    have hAtom (γ : ℂ) : term γ t₀ = atom γ :=
      congrArg read (finiteWindowTransferWord_nativeSourceUnitAtom window g w 0 n γ)
    have h := hSum.update t₀ (term fullAmplitude t₀)
    change HasSum (Function.update (term α) t₀ (term fullAmplitude t₀))
      (term fullAmplitude t₀ - term α t₀ + read (X₀ n - nativeFiniteDensity D g w L 0 • unit)) at h
    have hValue : term fullAmplitude t₀ - term α t₀ + read (X₀ n - nativeFiniteDensity D g w L 0 • unit) =
        read (X₀ n) := by
      rw [hAtom, hAtom]
      simp only [atom, α, map_sub, map_smul, smul_eq_mul]
      ring
    rw [hValue] at h
    refine h.congr_fun fun l => ?_
    cases l with
    | inl l => rw [Function.update_of_ne (by simp [t₀])]; rfl
    | inr l => cases l; exact (Function.update_self t₀ (term fullAmplitude t₀) (term α)).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
