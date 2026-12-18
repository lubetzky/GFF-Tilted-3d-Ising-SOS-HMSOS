-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticReceivingLimit
public import TiltedIsing.Impl.Reference.PositionQuadraticMeshLimits
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.PositionOrdinaryRatioRun
import TiltedIsing.Impl.Reference.SelectedUVStart

/-! # Signed diagonal ordinary contacts on the native receiving rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Every diagonal ordinary mass or slope contact of the receiving
rows converges to its prescribed value after the kinetic subtraction. -/
theorem selectedPositionQuadratic_contacts_of_receivingRows_and_kineticLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let ζ := nativeDivisor D g (j+1)
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : ℝ → NativePositionWords labels),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        (∀ X, read (nativeReceivingLowModeProjection c L j X) = read X) →
        haveI : Fact (0 < T L) := ⟨hT⟩
        HasSum (fun l : I 0 => read (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors 0 l) (labels.directions 0 l) (U L 0 l))) (read
          (nativeReceivingLowModeProjection c L j
            (gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L))))) →
      (∀ᶠ L : ℝ in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      (∀ᶠ L : ℝ in atTop, ENNReal.ofReal θ * nativeJetFamilyMassAt (labels.degree 0)
        (T L) κ ρ R R (labels.directions 0) (U L 0) ≤ 1/2) →
      (∀ᶠ L : ℝ in atTop, ∀ [Fact (0 < R*T L)] (l : I 1),
        (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(U L 1 l).variation) < ⊤) →
      ∀ {k : ℂ},
      Tendsto (fun L : ℝ => nativeKineticTestTwo c L (V (j+1) L)) atTop (𝓝 k) →
      ∀ (w : ℤˣ) (axis : Option (Fin 2)),
      let lab : NativePositionLocalLabel 0 :=
        .inl (nativePositionLocalPairColors (decide (w = 1)), axis.map fun a => (1,a))
      let S := {L : ℝ // 0 < L}
      let contact (L : S) :=
        haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R*T L.val) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
          (nativePositionTrimGeometryT (T L.val) R (inv_pos.mpr (pow_pos zero_lt_two _)))
          (nativeDivisor D g j) ζ (U L.val) 0 lab
      Tendsto (fun L => contact L - nativePositionKineticContacts D g (j+1) 0 lab)
        (comap Subtype.val atTop) (𝓝 (nativePositionPrescribedContacts D g 1 (j+1) 0 lab)) := by
  obtain ⟨θq, Γq, κ₀, hθq, hΓq, hκ₀, hMesh⟩ :=
    selectedPositionOrdinaryQuadraticTaylor_error_tendsto_of_receivingRows P
  obtain ⟨Γv, θv, hΓv, _, hLog⟩ := selectedNativeVacuumLog_summable_of_labelledInput P
  obtain ⟨δ, hδ, L₀, hUV⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  obtain ⟨d, hd, hContact⟩ := selectedNativeQuadraticContact_tendsto_of_meshError P
  let θ := max θq θv
  let Γ := max Γq Γv
  have hθ : 0 < θ := hθq.trans_le (le_max_left ..)
  have hΓ : 1 ≤ Γ := hΓq.trans (le_max_left ..)
  refine ⟨θ, Γ, κ₀, min δ d, hθ, hΓ, hκ₀, lt_min hδ hd, ?_⟩
  intro i g j D c T R Q V ζ a hg hz κ ρ hκ hκcap hρΓ I labels U hDirs
    hRows hVac hMass hMarked k hK w axis lab S contact
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have hReserve {G : ℝ} (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρΓ
  have hMesh := hMesh i g j hz κ ρ hκ hκcap (hReserve (le_max_left Γq Γv)) labels hDirs U
  apply hContact i g (hg.trans_le (min_le_right _ _)) j hK w axis contact
  refine hMesh ?_ w axis
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop L₀,
    hRows, hVac, hMass, hMarked] with L hL hL₀ hRowsL hVacL hMassL hMarkedL
  intro iT iRT
  let M := nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R (labels.directions 0) (U L 0)
  have hM : ENNReal.ofReal θ * M ≤ 1/2 := by
    have hp : 0 < R * T L := iRT.out
    simpa only [nativeJetFamilyMassAt, dif_pos hp] using hMassL
  have hFinite : M < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right (hM.trans_lt (by norm_num)).ne
      (ENNReal.ofReal_pos.mpr hθ).ne'
  have hSmall {t : ℝ} (ht : t ≤ θ) : ENNReal.ofReal t * M ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl).trans hM
  let Y (l : I 0) := nativeSuccessorPairedJetWord c L (T L) a
    (labels.colors 0 l) (labels.directions 0 l) (U L 0 l)
  let X := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
  have hSummable := summable_maskedCoord_of_mass (labels.degree 0) (labels.positive 0)
    c L (T L) κ ρ R j hκ.le hρ hR a (labels.colors 0) (labels.directions 0) (hDirs 0)
    (U L 0) hFinite
  have hRead := hasSum_maskedCoord_of_maskedReads c L j Y X (hRowsL iT.out)
  let (l : I 0) : IsFiniteMeasure (U L 0 l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ.le hρ hR
      (labels.positive 0 l) (labels.directions 0 l) (U L 0 l)
      ((ENNReal.le_tsum l).trans_lt hFinite)
  have hVLog := hLog i g j hL hz κ ρ hκ.le
    (by have := hReserve (le_max_right Γq Γv); linarith [Real.sqrt_nonneg Γv])
    (labels.degree 0) (labels.positive 0) (labels.even 0) (labels.colors 0)
    (labels.directions 0) (hDirs 0) (U L 0) hFinite
    (by simpa only [M, T, R, c, D, nativeJetFamilyMass, nativeJetMass_zeroSources, ← one_div]
      using hSmall (le_max_right θq θv))
    hSummable hRead
  refine ⟨(mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θq θv)) le_rfl).trans hMassL,
    ?_, hUV i g (hg.le.trans (min_le_left _ _)) L hL₀, hVacL, hVLog, hSummable, hRead⟩
  intro m
  refine Fin.cases (motive := fun m => ∀ l : I m,
    (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(U L m l).variation) < ⊤) ?_ ?_ m
  · intro l
    have hTerm := (ENNReal.le_tsum l).trans_lt hFinite
    exact ENNReal.lt_top_of_mul_ne_top_right hTerm.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · intro n l
    have hn : n = 0 := Fin.eq_zero n
    subst n
    exact hMarkedL l

end TiltedIsing.Impl.Reference.Packet7R1
