-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticTestLimit
public import TiltedIsing.Impl.Reference.PositionShellGuardedLipschitz
public import TiltedIsing.Impl.Reference.PositionTorusRowsFinite
public import TiltedIsing.Impl.Reference.PositionTorusRunGuards
public import TiltedIsing.Impl.Reference.JointStepGuards
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # The next scalar ratio on the actual torus run

The premises of `selectedPositionOrdinaryKineticTest_tendsto_of_comparison`
are discharged for an incoming torus family that has the receiving rows of
the native targets at physical depth `p = j₀ + j`, converges in the
two-sector comparison mass at weight `ρ` to a plane family of finite plane
mass, and has nonzero receiving vacua below depth `p`. The finite spatial
moments and the readout identity come from the comparison and the rows, the
ultraviolet guard from the coupling disc, and the scalar-logarithm
summability from the rows and the small activity. The plane weight `ρ`
serves both as the tree weight and as the price weight of the kinetic
limit. With `η = 1/201` the conclusion gives the carry guard
`‖nativeCarry D p g - 1‖ ≤ 1/200` of `packet7R1DepthR1State_of_signedRows`. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A small step ratio gives a carry close to one:
`‖z‖ ≤ 1/201` implies `‖(1 + z)⁻¹ - 1‖ ≤ 1/200`. -/
theorem norm_inv_one_add_sub_one_le_of_small {z : ℂ} (hz : ‖z‖ ≤ 1/201) :
    ‖(1 + z)⁻¹ - 1‖ ≤ 1/200 := by
  have h1 : ‖(1 : ℂ)‖ ≤ ‖1 + z‖ + ‖z‖ := by
    calc ‖(1 : ℂ)‖ = ‖(1 + z) - z‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  rw [norm_one] at h1
  have hlow : 200/201 ≤ ‖1 + z‖ := by linarith
  have hne : (1 + z) ≠ 0 := by
    intro h; rw [h, norm_zero] at hlow; norm_num at hlow
  have hEq : (1 + z)⁻¹ - 1 = -z * (1 + z)⁻¹ := by
    field_simp
    ring
  rw [hEq, norm_mul, norm_neg, norm_inv]
  calc ‖z‖ * ‖1 + z‖⁻¹ ≤ (1/201) * (200/201 : ℝ)⁻¹ :=
        mul_le_mul hz (inv_anti₀ (by norm_num) hlow) (by positivity) (by norm_num)
    _ = 1/200 := by norm_num

/-- A word of finite plane family mass has finite variation. -/
theorem isFiniteMeasure_variation_of_planeFamilyMass_lt_top {I : Type*} {m : ℕ}
    (f : I → ℕ) (hf : ∀ l, 0 < f l) (κ ρ s r : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (h : nativeJetPlaneFamilyMass f κ ρ s r dirs U < ⊤) (l : I) :
    IsFiniteMeasure (U l).variation := by
  have : Nonempty (Fin (f l) ⊕ Fin m) := ⟨.inl ⟨0, hf l⟩⟩
  have hc : ENNReal.ofReal (ρ^(f l) * (Real.sqrt s)^(f l) *
      s^(ordinaryJetOrder (dirs l) + m) / s^2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have := Real.sqrt_pos.mpr hs
    positivity
  have hterm := (ENNReal.le_tsum l).trans_lt h
  have hI : (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U l).variation) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right hterm.ne hc
  constructor
  rw [← lintegral_one]
  exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ _).trans_lt hI

/-- **The next scalar ratio on the actual torus run** (conditional helper).
There are constants `θ Γ N κ₀ δ` such that, on the coupling disc `‖g‖ < δ`,
for every incoming torus family `U` at physical depth `p = j₀ + j` with the
receiving rows of the native targets, `‖z_p‖ ≤ 1/2`, nonzero receiving vacua
below depth `p`, and convergence in the two-sector comparison mass at weight
`ρ ≥ 20 √Γ` to a plane family whose ordinary plane mass `M` satisfies
`M ≤ min (1/(8θ)) (min 1 (a² η/(72 (N + 8θ + 1))))` with `a = ρ √(1/2)`:
the second kinetic test of the native potential at depth `p+1` converges to
`sqrtDisc · I · κ_P`, the step ratio at `p+1` is `-I κ_P` and has norm at most
`η`; for `η ≤ 1/201` the carry at step `p` is within `1/200` of one, and for
`η ≤ 1/17` the divisor at `p+1` is nonzero with inverse of norm at most
`17/16`. -/
theorem selectedPositionTorusRun_stepRatio_succ_of_planeComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j₀ j : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (U : ℝ → NativePositionWords (nativePositionTrackLabels base j).2), ‖g‖ < δ →
      let D := packet7C3SelectedChart P i
      let p := j₀ + j
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^p)⁻¹
      let labels := (nativePositionTrackLabels base j).2
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      ‖nativeStepRatio D g p‖ ≤ 1/2 →
      Packet7R1LatticeReceivingRows D (fun j => j₀ + j) (nativePositionTorusTrackRow base D)
        (nativePositionTorusTrackTarget D g w j₀) j U →
      (∀ᶠ L : ℝ in atTop, ∀ k < p, nativeReceivingVacuum D g L k ≠ 0) →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ plane : NativePositionPlaneWords labels κ ρ R,
      Tendsto (fun L => ∑ m : Fin 2, nativeJetFamilyMassAt (labels.degree m) (c/2*L) κ ρ R R
        (labels.directions m) (U L m - (plane m).val)) atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η →
      nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (plane 0).val ≤
        ENNReal.ofReal (min (1/(8*θ))
          (min 1 ((ρ * Real.sqrt (1/2))^2 * η / (72 * (N + 8 * θ + 1))))) →
      let κP := nativePositionKineticContactSeriesP labels D g p (fun n => (plane n).val)
      Tendsto (fun L => nativeKineticTestTwo c L (V (p+1) L)) atTop
          (𝓝 ((Q.sqrtDisc : ℂ) * (Complex.I * κP))) ∧
        nativeStepRatio D g (p+1) = -(Complex.I * κP) ∧
        ‖nativeStepRatio D g (p+1)‖ ≤ η ∧
        (η ≤ 1/201 → ‖nativeCarry D p g - 1‖ ≤ 1/200) ∧
        (η ≤ 1/17 → nativeDivisor D g (p+1) ≠ 0 ∧ ‖(nativeDivisor D g (p+1))⁻¹‖ ≤ 17/16) := by
  classical
  obtain ⟨θ1, Γ1, N, κ1, hθ1, hΓ1, hN, hκ1, H25⟩ :=
    selectedPositionOrdinaryKineticTest_tendsto_of_comparison P
  obtain ⟨Γv, θv, hΓv, hθv, HS⟩ := nativePositionTorus_vacuumLog_summable_of_rows P
  obtain ⟨du, hdu, L₀, HU⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  refine ⟨max θ1 θv, max Γ1 Γv, N, κ1, du, lt_max_of_lt_left hθ1,
    hΓ1.trans (le_max_left _ _), hN, hκ1, hdu, ?_⟩
  intro i g w j₀ j base U hg D p c R labels Q V hBase hz hRows hVac κ ρ hκ hκ₁ hρΓ plane hCmp
    η hη hM κP
  set θ := max θ1 θv with hθdef
  set Γ := max Γ1 Γv with hΓdef
  have hθ : 0 < θ := lt_max_of_lt_left hθ1
  have hΓ1' : 1 ≤ Γ := hΓ1.trans (le_max_left _ _)
  have hsΓ : 0 ≤ Real.sqrt Γ := Real.sqrt_nonneg _
  have hρ : 0 < ρ := by
    have : 1 ≤ Real.sqrt Γ := by
      have h := Real.sqrt_le_sqrt hΓ1'
      rwa [Real.sqrt_one] at h
    linarith
  have hR : 0 < R := by positivity
  have hc2 : 0 < c / 2 := packet7InitialRadius_half_pos D
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase j
  have hSlots (n : Fin 2) (l : (nativePositionTrackLabels base j).1 n) :
      Nonempty (Fin (labels.degree n l) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n l⟩⟩
  -- reserves of the kinetic limit at the weights `ρ` (tree) and `ρ` (price)
  have hroot : Real.sqrt (1/2 : ℝ) ≤ 3/4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hsΓ1 : Real.sqrt Γ1 ≤ Real.sqrt Γ := Real.sqrt_le_sqrt (le_max_left _ _)
  have hsΓv : Real.sqrt Γv ≤ Real.sqrt Γ := Real.sqrt_le_sqrt (le_max_right _ _)
  have hRes4 : ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ1 ≤ ρ := by
    nlinarith [mul_le_mul_of_nonneg_left hroot hρ.le]
  have hRes : ρ * Real.sqrt (1/2) + ρ/4 ≤ ρ := by
    nlinarith [mul_le_mul_of_nonneg_left hroot hρ.le]
  have hGram : Γ1 ≤ (ρ/4)^2 := by
    have h5 : Real.sqrt Γ1 ≤ ρ/4 := by linarith
    have h0 : 0 ≤ Real.sqrt Γ1 := Real.sqrt_nonneg _
    calc Γ1 = Real.sqrt Γ1 ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ (ρ/4)^2 := pow_le_pow_left₀ h0 h5 2
  have hρv : 16 * Real.sqrt Γv ≤ ρ := by linarith
  -- the plane family and its mass
  let Pw : NativePositionWords labels := fun n => (plane n).val
  have hPw : ∀ n l, IsFiniteMeasure (Pw n l).variation := fun n l =>
    isFiniteMeasure_variation_of_planeFamilyMass_lt_top (labels.degree n) (labels.positive n)
      κ ρ R R hκ.le hρ hR (labels.directions n) (plane n).val (plane n).property l
  set M := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (plane 0).val
    with hMdef
  have hMtop : M ≠ ⊤ := (plane 0).property.ne
  set ε : ℝ≥0∞ := ENNReal.ofReal (1/(8*θ)) with hεdef
  have hε : 0 < ε := ENNReal.ofReal_pos.2 (by positivity)
  have hMε : M ≤ ε := hM.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hθε : ENNReal.ofReal θ * ε = 1/8 := by
    rw [hεdef, ← ENNReal.ofReal_mul hθ.le]
    rw [show θ * (1/(8*θ)) = 1/8 by field_simp]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
    norm_num
  have hθM : ENNReal.ofReal θ1 * M ≤ 1/8 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hMε).trans hθε.le
  -- the per-period consequences of the comparison
  have hPer : ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ (hT : 0 < c/2*L),
      haveI : Fact (0 < R*(c/2*L)) := ⟨mul_pos hR hT⟩
      (∀ n, nativeJetFamilyMass (labels.degree n) (c/2*L) κ ρ R R (labels.directions n) (U L n)
          < ⊤) ∧
      nativeJetFamilyMass (labels.degree 0) (c/2*L) κ ρ R R (labels.directions 0) (U L 0) ≤
        ε + ε := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hCmp.eventually (gt_mem_nhds hε)]
      with L hL hCmpL
    refine ⟨hL, fun hT => ?_⟩
    have : Fact (0 < R*(c/2*L)) := ⟨mul_pos hR hT⟩
    have hAt (n : Fin 2) (Y : ∀ l : (nativePositionTrackLabels base j).1 n,
        VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :
        nativeJetFamilyMassAt (labels.degree n) (c/2*L) κ ρ R R
        (labels.directions n) Y =
        nativeJetFamilyMass (labels.degree n) (c/2*L) κ ρ R R (labels.directions n) Y := by
      simp only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)]
    have hCmpN (n : Fin 2) : nativeJetFamilyMass (labels.degree n) (c/2*L) κ ρ R R
        (labels.directions n) (U L n - (plane n).val) < ε := by
      rw [← hAt]
      refine lt_of_le_of_lt ?_ hCmpL
      exact Finset.single_le_sum (f := fun m : Fin 2 => nativeJetFamilyMassAt (labels.degree m)
        (c/2*L) κ ρ R R (labels.directions m) (U L m - (plane m).val))
        (fun _ _ => bot_le) (Finset.mem_univ n)
    have hPlaneN (n : Fin 2) : nativeJetFamilyMass (labels.degree n) (c/2*L) κ ρ R R
        (labels.directions n) (plane n).val ≤
        nativeJetPlaneFamilyMass (labels.degree n) κ ρ R R (labels.directions n) (plane n).val := by
      rw [← hAt]
      exact nativeJetFamilyMassAt_le_plane (labels.degree n) (hSlots n) (c/2*L) κ ρ R R hκ.le
        (labels.directions n) _
    have hTri (n : Fin 2) : nativeJetFamilyMass (labels.degree n) (c/2*L) κ ρ R R
        (labels.directions n) (U L n) ≤
        nativeJetFamilyMass (labels.degree n) (c/2*L) κ ρ R R (labels.directions n)
          (U L n - (plane n).val) +
        nativeJetFamilyMass (labels.degree n) (c/2*L) κ ρ R R (labels.directions n)
          (plane n).val := by
      have h := nativeJetFamilyMass_sub_le (labels.degree n) (c/2*L) κ ρ R R (labels.directions n)
        (U L n) (plane n).val 0
      simp only [Pi.zero_apply, sub_zero] at h
      exact h
    refine ⟨fun n => (hTri n).trans_lt (ENNReal.add_lt_top.2
      ⟨(hCmpN n).trans ENNReal.ofReal_lt_top, (hPlaneN n).trans_lt (plane n).property⟩), ?_⟩
    exact (hTri 0).trans (add_le_add (hCmpN 0).le ((hPlaneN 0).trans hMε))
  -- the modified family: `U` wherever all its words have finite variation
  let good : ℝ → Prop := fun L => ∀ n l, IsFiniteMeasure (U L n l).variation
  let U' : ℝ → NativePositionWords labels := fun L n l => if good L then U L n l else Pw n l
  have hU' : ∀ L n l, IsFiniteMeasure (U' L n l).variation := by
    intro L n l
    by_cases h : good L
    · simp only [U', h, ↓reduceIte]; exact h n l
    · simp only [U', h, ↓reduceIte]; exact hPw n l
  have hGood : ∀ᶠ L : ℝ in atTop, U' L = U L := by
    filter_upwards [hPer] with L hL
    obtain ⟨hL0, hL⟩ := hL
    have hT : 0 < c/2*L := mul_pos hc2 hL0
    have : Fact (0 < R*(c/2*L)) := ⟨mul_pos hR hT⟩
    have hG : good L := fun n l =>
      isFiniteMeasure_variation_of_nativeJetMass_lt_top (c/2*L) κ ρ R R hκ.le hρ hR
        (labels.positive n l) (labels.directions n l) (U L n l)
        ((ENNReal.le_tsum l).trans_lt ((hL hT).1 n))
    funext n l
    simp only [U', hG, ↓reduceIte]
  -- the comparison of the ordinary sector at the price weight `ρ`
  have hCmp0 : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) ((c/2)*L) κ ρ R R
      (labels.directions 0) (U' L 0 - Pw 0)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCmp
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hGood] with L hL
    rw [hL]
    exact Finset.single_le_sum (f := fun m : Fin 2 => nativeJetFamilyMassAt (labels.degree m)
      (c/2*L) κ ρ R R (labels.directions m) (U L m - (plane m).val))
      (fun _ _ => bot_le) (Finset.mem_univ 0)
  -- the run guards and the readout, eventually in the period
  have hEv : ∀ᶠ L in atTop, ∀ [Fact (0 < (c/2)*L)] [Fact (0 < R * ((c/2)*L))],
      (∀ n l, (∫⁻ y, referenceUV_torusSteinerWeight (R * ((c/2)*L)) κ (fun k => R • y k)
        ∂(U' L n l).variation) < ⊤) ∧
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
        packet7Gaussian g L N) ≠ 0) ∧
      (∀ k < p, nativeReceivingVacuum D g L k ≠ 0) ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L p)
        (substitute (gmt20NativeShellInput Q c L (nativeStepRatio D g p) (V p L))) n)‖) ∧
      (∀ v, Summable fun l : (nativePositionTrackLabels base j).1 0 =>
        ‖(basis (irDim c L)).coord v
        (nativeReceivingLowModeProjection c L p (nativeSuccessorPairedJetWord c L ((c/2)*L)
          ((Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹) (labels.colors 0 l)
          (labels.directions 0 l) (U' L 0 l)))‖) ∧
      (∀ v, HasSum (fun l : (nativePositionTrackLabels base j).1 0 =>
        (basis (irDim c L)).coord v
        (nativeReceivingLowModeProjection c L p (nativeSuccessorPairedJetWord c L ((c/2)*L)
          ((Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹) (labels.colors 0 l)
          (labels.directions 0 l) (U' L 0 l))))
        ((basis (irDim c L)).coord v (nativeReceivingLowModeProjection c L p
          (gmt20NativeShellInput Q c L (nativeStepRatio D g p) (V p L))))) := by
    filter_upwards [hPer, hGood, hRows, hVac, eventually_ge_atTop L₀,
      HS i g w j₀ j base U hBase hz hRows] with L hPerL hGoodL hRowsL hVacL hL₀ hSumL
    intro i1 i2
    rw [hGoodL]
    obtain ⟨hL0, hPerL⟩ := hPerL
    have hT : 0 < c/2*L := mul_pos hc2 hL0
    obtain ⟨hMassU, hMassU0⟩ := hPerL hT
    -- spatial moments
    let Uw : NativePositionPeriodWords labels ((c/2)*L) κ ρ R := fun n =>
      ⟨U L n, show nativeJetFamilyMassAt _ _ _ _ _ _ _ _ < ⊤ by
        simp only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)]; exact hMassU n⟩
    have hSpatial (n : Fin 2) (l : (nativePositionTrackLabels base j).1 n) :
        (∫⁻ y, referenceUV_torusSteinerWeight (R * ((c/2)*L)) κ (fun k => R • y k)
          ∂(U L n l).variation) < ⊤ :=
      nativePosition_spatialVariation_lt_top_of_finiteFamily labels ((c/2)*L) κ ρ R hρ hR Uw n l
    -- small activity for the scalar logarithm
    have hSmallV : ENNReal.ofReal θv * nativeJetFamilyMass (labels.degree 0) (c/2*L) κ ρ R R
        (labels.directions 0) (U L 0) ≤ (2 : ℝ≥0∞)⁻¹ := by
      calc _ ≤ ENNReal.ofReal θ * (ε + ε) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hMassU0
        _ = 1/8 + 1/8 := by rw [mul_add, hθε]
        _ ≤ (2 : ℝ≥0∞)⁻¹ := by
          have e8 : (1/8 : ℝ≥0∞) = ENNReal.ofReal (1/8) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
          have e2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
            rw [← one_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
          rw [e8, e2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hLog := hSumL hT κ ρ hκ.le hρv (hMassU 0) hSmallV
    have hTarget : nativePositionTorusTrackTarget D g w j₀ j L 0 =
        gmt20NativeShellInput Q c L (nativeStepRatio D g p) (V p L) := by
      simp only [nativePositionTorusTrackTarget]
      rfl
    refine ⟨hSpatial, HU i g hg.le L hL₀, hVacL, hLog, fun v => ?_, fun v => ?_⟩
    · exact summable_maskedCoord_of_mass (labels.degree 0) (labels.positive 0) c L (c/2*L) κ ρ R p
        hκ.le hρ hR (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹ (labels.colors 0)
        (labels.directions 0) (hDirs 0) (U L 0) (hMassU 0) v
    · have h := hasSum_maskedCoord_of_maskedReads c L p
        (nativePositionTorusTrackRow base D j L hT 0 (U L))
        (nativePositionTorusTrackTarget D g w j₀ j L 0) (hRowsL hT 0) v
      rw [hTarget] at h
      exact h
  obtain ⟨hLim, hRatio, -, hSize⟩ := H25 i g p hz κ hκ hκ₁ labels hDirs hSlots U' Pw ρ ρ hρ hρ
    hRes4 hRes hGram hMtop hθM hCmp0 hEv
  have hηz : ‖nativeStepRatio D g (p+1)‖ ≤ η := by
    refine hSize η hη (hM.trans (ENNReal.ofReal_le_ofReal ?_))
    refine (min_le_right _ _).trans (min_le_min le_rfl ?_)
    have ha : 0 ≤ (ρ * Real.sqrt (1/2))^2 * η := by positivity
    have hθ1le : θ1 ≤ θ := le_max_left _ _
    exact div_le_div_of_nonneg_left ha (by positivity) (by linarith)
  refine ⟨hLim, hRatio, hηz, fun h201 => ?_, fun h17 => ?_⟩
  · rw [nativeCarry, nativeDivisor_eq_one_add_stepRatio]
    exact norm_inv_one_add_sub_one_le_of_small (hηz.trans h201)
  · have hz17 := hηz.trans h17
    rw [nativeDivisor_eq_one_add_stepRatio]
    refine ⟨fun h0 => ?_, norm_inv_one_add_le_of_small hz17⟩
    have h1 : (1 : ℂ) = -nativeStepRatio D g (p+1) := by linear_combination h0
    have : ‖(1 : ℂ)‖ ≤ 1/17 := by rw [h1, norm_neg]; exact hz17
    norm_num at this

/-- The plane-size premise from the X4 bounds
(`selectedPositionPlaneTrack_ordinaryRemainder_le_of_depthState`): if the
irrelevant and relevant ordinary plane masses are at most `A ‖g‖` and
`2 A ‖g‖ ≤ t`, the ordinary plane mass is at most `t`. -/
theorem nativeJetPlaneFamilyMass_le_of_irrelevant_relevant {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (κ ρ R A t : ℝ) (g : ℂ)
    (U : NativePositionWords labels) (hA : 0 ≤ A)
    (h1 : nativePositionPlaneIrrelevantMass labels κ ρ R 0 U ≤ ENNReal.ofReal (A * ‖g‖))
    (h2 : nativePositionPlaneRelevantMass labels κ ρ R 0 U ≤ ENNReal.ofReal (A * ‖g‖))
    (ht : 2 * (A * ‖g‖) ≤ t) :
    nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (U 0) ≤
      ENNReal.ofReal t := by
  rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The R1 component at depth `p` from the signed one-source recursion with
any lag rate `r ≤ 3/5` (for instance the rate `3/5` of the irrelevant plane
carry) in place of `decay (3/4)` of `packet7R1DepthR1State_of_signedRows`. -/
theorem packet7R1DepthR1State_of_signedRows_of_rate (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (K : ℕ → ℕ → ℂ) {ε r : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1/200) (hr : 0 ≤ r)
    (hr' : r ≤ 3/5) (p : ℕ)
    (hOut : ‖packet7C3ComplexOutgoingDensity D g 0 w - 1‖ < 1)
    (hcarry : ∀ k < p, ‖nativeCarry D k g - 1‖ ≤ ε)
    (hlag : ∀ k < p, ∀ l ≤ k, ‖K k l‖ ≤ ε * r ^ l)
    (hrows : ∀ k < p, packet7C3ComplexDensity D g (k + 1) w =
      nativeCarry D k g * packet7C3ComplexDensity D g k w +
        ∑ l ∈ Finset.range (k + 1), K k l * packet7C3ComplexDensity D g (k - l) w) :
    Packet7R1DepthR1State D g w p :=
  ⟨ne_zero_of_norm_sub_one_lt_one hOut,
    norm_le_succ_of_signedRecursion_upTo (fun k => packet7C3ComplexDensity D g k w)
      (fun k => nativeCarry D k g) K hε hε' hr hr' p hcarry hlag hrows⟩

end TiltedIsing.Impl.Reference.Packet7R1
