-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionStepRatioRun
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # The kinetic limit uses the ordinary receiving comparison -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private noncomputable def ordinaryOnly {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (U : (l : I 0) → VectorMeasure ((Fin (labels.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    NativePositionWords labels :=
  Fin.cases (motive := fun m => (l : I m) →
    VectorMeasure ((Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    U (fun _ _ => 0)

/-- The native second kinetic probe depends on the ordinary rows alone.
The signed ordinary comparison and vacuum guards suffice for its volume limit. -/
theorem selectedPositionTorusRun_kinetic_of_ordinaryComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : ℝ → NativePositionWords labels) (Y : NativePositionWords labels),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        (∀ X, read (nativeReceivingLowModeProjection c L j X) = read X) →
        haveI : Fact (0 < T L) := ⟨hT⟩
        HasSum (fun l : I 0 => read (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors 0 l) (labels.directions 0 l) (U L 0 l)))
          (read (nativeReceivingLowModeProjection c L j
            (gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L))))) →
      (∀ᶠ L : ℝ in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U L 0 - Y 0)) atTop (𝓝 0) →
      let M := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (Y 0)
      M ≤ ENNReal.ofReal (1/(8*θ)) →
      let κP := nativePositionKineticContactSeriesP labels D g j Y
      Tendsto (fun L => nativeKineticTestTwo c L (V (j+1) L)) atTop
        (𝓝 ((Q.sqrtDisc : ℂ) * (Complex.I * κP))) ∧
      nativeStepRatio D g (j+1) = -(Complex.I * κP) ∧
      ∀ η : ℝ, 0 < η →
        M ≤ ENNReal.ofReal (min 1 ((ρ * Real.sqrt (1/2))^2 * η / (72 * (N + 8 * θ + 1)))) →
        ‖nativeStepRatio D g (j+1)‖ ≤ η := by
  classical
  obtain ⟨θk, Γk, N, κ₀, hθk, hΓk, hN, hκ₀, hKinetic⟩ :=
    selectedPositionOrdinaryKineticTest_tendsto_of_comparison P
  obtain ⟨Γv, θv, hΓv, hθv, hLog⟩ := selectedNativeVacuumLog_summable_of_labelledInput P
  obtain ⟨δ, hδ, L₀, hUV⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  let θ := max θk θv
  let Γ := max Γk Γv
  refine ⟨θ, Γ, N, κ₀, δ, hθk.trans_le (le_max_left ..), hΓk.trans (le_max_left ..), hN, hκ₀, hδ, ?_⟩
  intro i g j D c T R Q V a hg hz κ ρ hκ hcap hρΓ I labels U Y hDirs hRows hVac hCmp M hM κP
  have hθ : 0 < θ := hθk.trans_le (le_max_left ..)
  have hR : 0 < R := by dsimp [R]; positivity
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le (hΓk.trans (le_max_left ..))))).trans_le hρΓ
  have hSlots m (l : I m) : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) :=
    ⟨.inl ⟨0, labels.positive m l⟩⟩
  let ε := ENNReal.ofReal (1/(8*θ))
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  have hθε : ENNReal.ofReal θ * ε = 1/8 := by
    dsimp [ε]
    rw [← ENNReal.ofReal_mul hθ.le, show θ * (1/(8*θ)) = 1/8 by field_simp]
    simp
  have hsmall : ENNReal.ofReal θk * M ≤ 1/8 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left ..)) hM).trans hθε.le
  have hPlaneFinite : M < ⊤ := hM.trans_lt ENNReal.ofReal_lt_top
  let Y' := ordinaryOnly labels (Y 0)
  let good (L : ℝ) := ∀ l : I 0, IsFiniteMeasure (U L 0 l).variation
  let U' (L : ℝ) := ordinaryOnly labels (if good L then U L 0 else Y 0)
  have hYf l : IsFiniteMeasure (Y 0 l).variation :=
    isFiniteMeasure_variation_of_planeFamilyMass_lt_top _ (labels.positive 0) κ ρ R R hκ.le
      hρ hR _ _ hPlaneFinite l
  let (m) (l) : IsFiniteMeasure (Y' m l).variation := by
    refine Fin.cases (motive := fun m => ∀ l, IsFiniteMeasure (Y' m l).variation)
      hYf ?_ m l
    intro n l
    simp [Y', ordinaryOnly]
    infer_instance
  let (L) (m) (l) : IsFiniteMeasure (U' L m l).variation := by
    refine Fin.cases (motive := fun m => ∀ l, IsFiniteMeasure (U' L m l).variation) ?_ ?_ m l
    · intro l
      change IsFiniteMeasure ((if good L then U L 0 else Y 0) l).variation
      by_cases h : good L
      · simpa only [ite_eq_left h] using h l
      · simpa only [ite_eq_right h] using hYf l
    · intro n l
      simp [U', ordinaryOnly]
      infer_instance
  have hPer : ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ∀ (_ : 0 < T L) [Fact (0 < R*T L)],
      let m := nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R (labels.directions 0) (U L 0)
      m ≤ ε + ε := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hCmp.eventually (gt_mem_nhds hε)]
      with L hL hCL
    refine ⟨hL, fun hT _ => ?_⟩
    have hPlane := nativeJetFamilyMassAt_le_plane (labels.degree 0) (hSlots 0) (T L) κ ρ R R hκ.le
      (labels.directions 0) (Y 0)
    simp only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)] at hPlane hCL
    have hTri := nativeJetFamilyMass_sub_le (labels.degree 0) (T L) κ ρ R R (labels.directions 0)
      (U L 0) (Y 0) 0
    simp only [Pi.zero_apply, sub_zero] at hTri
    exact hTri.trans (add_le_add hCL.le (hPlane.trans hM))
  have hGood (L : ℝ) [Fact (0 < R*T L)]
      (hm : nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U L 0) ≤ ε+ε) : good L := by
    intro l
    exact isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ.le hρ hR
      (labels.positive 0 l) (labels.directions 0 l) (U L 0 l)
      ((ENNReal.le_tsum l).trans_lt (hm.trans_lt (ENNReal.add_lt_top.2
        ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)))
  have hUeq : ∀ᶠ L : ℝ in atTop, U' L 0 = U L 0 := by
    filter_upwards [hPer] with L hL
    have hT : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) hL.1
    let : Fact (0 < R*T L) := ⟨mul_pos hR hT⟩
    exact ite_eq_left (hGood L (hL.2 hT))
  have hCmp' : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
      (labels.directions 0) (U' L 0 - Y' 0)) atTop (𝓝 0) :=
    hCmp.congr' (hUeq.mono fun L h => by dsimp only; rw [h]; rfl)
  have hReserve (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρΓ
  have hRoot : Real.sqrt (1/2 : ℝ) ≤ 3/4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hGramRoot := hReserve Γk (le_max_left ..)
  have hGram : Γk ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓk)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg Γk]) 2
  have hRes : ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γk ≤ ρ := by
    nlinarith only [mul_le_mul_of_nonneg_left hRoot hρ.le, hGramRoot, Real.sqrt_nonneg Γk]
  have hRes' : ρ * Real.sqrt (1/2) + ρ/4 ≤ ρ := by
    nlinarith only [mul_le_mul_of_nonneg_left hRoot hρ.le]
  have hGuard := hKinetic i g j hz κ hκ hcap labels hDirs hSlots U' Y' ρ ρ hρ hρ
    hRes hRes' hGram hPlaneFinite.ne hsmall hCmp'
  dsimp only at hGuard
  obtain ⟨hLim, hRatio, -, hSize⟩ := hGuard (by
    filter_upwards [hPer, hUeq, hRows, hVac, eventually_ge_atTop L₀] with L hL hEq hReads hv hL₀
    intro iT iRT
    have hT : 0 < T L := iT.out
    have hm := hL.2 hT
    have hFin := hm.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
    have hMassV : ENNReal.ofReal θv * nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U L 0) ≤ (2 : ℝ≥0∞)⁻¹ := by
      calc
        _ ≤ ENNReal.ofReal θ * (ε + ε) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) hm
        _ = 1/8 + 1/8 := by rw [mul_add, hθε]
        _ ≤ _ := by
          have e8 : (1/8 : ℝ≥0∞) = ENNReal.ofReal (1/8) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
          have e2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
            rw [← one_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
          rw [e8, e2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hS := summable_maskedCoord_of_mass (labels.degree 0) (labels.positive 0) c L (T L)
      κ ρ R j hκ.le hρ hR a (labels.colors 0) (labels.directions 0) (hDirs 0) (U L 0) hFin
    have hRead := hasSum_maskedCoord_of_maskedReads c L j
      (fun l : I 0 => nativeSuccessorPairedJetWord c L (T L) a (labels.colors 0 l)
        (labels.directions 0 l) (U L 0 l))
      (gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)) (hReads hT)
    let (l : I 0) : IsFiniteMeasure (U L 0 l).variation := hGood L hm l
    have hVLog := hLog i g j hL.1 hz κ ρ hκ.le
      (by have := hReserve Γv (le_max_right ..); linarith [Real.sqrt_nonneg Γv])
      (labels.degree 0) (labels.positive 0) (labels.even 0) (labels.colors 0) (labels.directions 0)
      (hDirs 0) (U L 0) hFin hMassV hS hRead
    refine ⟨?_, hUV i g hg.le L hL₀, hv, hVLog, ?_, ?_⟩
    · intro m
      refine Fin.cases (motive := fun m => ∀ l : I m,
        (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun k => R • y k)
          ∂(U' L m l).variation) < ⊤) ?_ ?_ m
      · intro l
        rw [hEq]
        have hTerm := (ENNReal.le_tsum l).trans_lt hFin
        exact ENNReal.lt_top_of_mul_ne_top_right hTerm.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      · intro n l
        simp [U', ordinaryOnly]
    · simpa only [hEq] using hS
    · simpa only [hEq] using hRead)
  have hkEq : nativePositionKineticContactSeriesP labels D g j Y' = κP := by
    unfold κP nativePositionKineticContactSeriesP
    apply tsum_congr
    intro x
    congr 1
  refine ⟨hkEq ▸ hLim, hkEq ▸ hRatio, ?_⟩
  intro η hη hMη
  refine hSize η hη (hMη.trans (ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_)))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by have : θk ≤ θ := le_max_left ..; linarith)

end TiltedIsing.Impl.Reference.Packet7R1
