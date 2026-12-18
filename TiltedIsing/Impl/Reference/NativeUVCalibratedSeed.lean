-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVColumnSeed
public import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.NativeSourceSymmetry
import TiltedIsing.Impl.Reference.NativeUVProbeLimit
import TiltedIsing.Impl.Reference.PositionTorusTrimReadout
import TiltedIsing.Impl.Reference.PositionWordSupport
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import Mathlib.Tactic

/-! # The calibrated initial column in the signed word mass -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem calibratedInitialRemainder_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g 0 ≠ 0) {H : Alg (irDim (packet7InitialRadius D) L)}
    (hUV : NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile
      packet7Gaussian g (packet7InitialRadius D) L w H) :
    nativeCalibratedInsertion D g w L 0 -
        nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0 =
      (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ •
        (H - nativeOutgoingProbe D g w L 0 H • nativeSourceUnit D g w L 0) := by
  let a := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
  let U := nativeSourceUnit D g w L 0
  let p := nativeOutgoingProbe D g w L 0
  have hfree : ((packet7C3Parameters D).Z : ℂ)⁻¹ •
      localQuadratic (packet7InitialRadius D) L (fun a => if a = w then 1 else 0) (fun _ => (0, 0)) =
      (nativeDivisor D g 0)⁻¹ • U := by
    simp only [packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one, one_smul, U, nativeSourceUnit,
      smul_smul, inv_mul_cancel₀ hdiv]
  have hp : p U = 1 := nativeOutgoingProbe_unit w hL hn 0 hdiv
  rw [nativeFiniteDensity, nativeCalibratedInsertion,
    nativeSourceRestart_eq_free_add_of_uvInteractionLimit _ _ _ _ (packet7InitialRadius_pos D) hL w hUV,
    hfree]
  change a • ((nativeDivisor D g 0)⁻¹ • U + H) -
    p (a • ((nativeDivisor D g 0)⁻¹ • U + H)) • U = a • (H - p H • U)
  simp only [map_smul, map_add, smul_eq_mul, hp, mul_one, smul_add, smul_sub, smul_smul, add_smul]
  abel

private theorem markedWord_smul
    {f : ℕ} (hf : Even f) (c L T : ℝ) [Fact (0 < T)] (a z : ℂ)
    (β : Fin f → Bool × Bool)
    (μ : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    nativeSuccessorPairedJetWord c L T a β (fun _ => []) (z • μ) =
      z • nativeSuccessorPairedJetWord c L T a β (fun _ => []) μ := by
  classical
  apply (basis _).ext_elem
  intro u
  change (basis _).coord u _ = (basis _).coord u _
  rw [map_smul, smul_eq_mul]
  by_cases h : ∀ x, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T x k) = 1
  · exact nativeSuccessorPairedJetWord_coord_smul c L T a β (fun _ => []) u h μ z
  · obtain ⟨x, hx⟩ := not_forall.mp h
    have : IsFiniteMeasure (z • μ).variation := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    rw [coord_nativeSuccessorPairedJetWord, coord_nativeSuccessorPairedJetWord,
      nativeSuccessorPairedJetCoord_eq_zero_of_nonneutral c L T a u hf β _ _ x hx,
      nativeSuccessorPairedJetCoord_eq_zero_of_nonneutral c L T a u hf β _ _ x hx, mul_zero]

/-- The initial-column seed is the actual calibrated insertion with its
finite-period outgoing density subtracted. Its signed UV words and one
coincidence atom cost at most a common constant times the coupling. -/
theorem selectedNativeUVCalibratedColumnSeed_eventually
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ Metric.ball (0 : ℂ) d →
      let D := packet7C3SelectedChart P i
      ∀ w : ℤˣ, ∀ᶠ L : ℝ in atTop,
      let c := packet7InitialRadius D
      let T := c/2*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      ∃ (μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (γ : ℂ),
        let Y (l : NativeUVMarkedIndex) := nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l)
        let atom := VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ
        let Y₀ := nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
          (fun _ => []) atom
        (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, HasSum
          (Sum.elim (fun l => read (Y l)) (fun _ : Unit => read Y₀))
          (read (nativeCalibratedInsertion D g w L 0 -
            nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0))) ∧
        nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1 (fun _ _ => []) μ +
          nativeJetMass T κ ρ 1 1 (fun _ : Fin 2 => []) atom ≤ ENNReal.ofReal (C*‖g‖) := by
  obtain ⟨κ, ds, C, hκ, hds, hC, hSeed⟩ := selectedNativeUVColumnSeed_eventually P ρ hρ
  obtain ⟨dc, hdc, hGuard⟩ := selectedNativeUVRestart_initialColumn_guards P
  refine ⟨κ, min ds dc, 2*C, hκ, lt_min hds hdc, by positivity, ?_⟩
  intro i g hg D w
  obtain ⟨hdiv, _, hcal⟩ := hGuard i w g (Metric.ball_subset_ball (min_le_right ..) hg)
  filter_upwards [hSeed i g (Metric.ball_subset_ball (min_le_left ..) hg) hdiv w,
    eventually_nativeSeedTrim_periodGuards D 0] with L hSeedL hPeriod
  obtain ⟨hL, _, hn, _, _⟩ := hPeriod
  intro c T a _ _
  obtain ⟨H, μ, hUV, hReads, hMass, _⟩ := hSeedL
  let z := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
  let γ := -(nativeOutgoingProbe D g w L 0 H * nativeSourceUnitAtomAmplitude D g 0)
  let atom := VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ
  have hμ (l : NativeUVMarkedIndex) : IsFiniteMeasure (μ l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ 1 1 hκ.le hρ zero_lt_one
      (by have := l.1.property.1; omega) (fun _ => []) (μ l)
      (((ENNReal.le_tsum l).trans le_self_add).trans_lt (hMass.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨fun l => z • μ l, z * γ, ?_, ?_⟩
  · intro read
    rw [calibratedInitialRemainder_eq D g w hL hn hdiv hUV, map_smul, smul_eq_mul]
    refine ((hReads read).mul_left z).congr_fun ?_
    intro x
    cases x with
    | inl l =>
      have := hμ l
      symm
      change z * read (nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l)) =
        read (nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (z • μ l))
      rw [markedWord_smul (by exact l.1.property.2) c L T a z l.2.2 (μ l), map_smul, smul_eq_mul]
    | inr x =>
      symm
      change z * read (nativeSuccessorPairedJetWord c L T a
        (nativePositionLocalPairColors (decide (w = 1))) (fun _ => []) atom) =
        read (nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
          (fun _ => []) (VectorMeasure.dirac 0 (z * γ)))
      rw [← vectorMeasure_smul_dirac]
      change _ = read (nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
        (fun _ => []) (z • atom))
      rw [markedWord_smul even_two, map_smul, smul_eq_mul]
  · rw [← vectorMeasure_smul_dirac]
    simp only [nativeJetFamilyMass, nativeJetMass_smul_eq, ENNReal.tsum_mul_left, ← mul_add]
    have hz : ‖z‖ₑ ≤ 2 := by simpa only [← ofReal_norm, ← ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal hcal
    calc
      _ ≤ 2 * ENNReal.ofReal (C * ‖g‖) := mul_le_mul' hz hMass
      _ = _ := by rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- The actual finite-period outgoing density at the calibrated restart
converges to one on the same kind of selected common disc. -/
theorem selectedNativeFiniteDensity_zero_tendsto
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) w g,
        g ∈ Metric.ball (0 : ℂ) d →
        Tendsto (fun L : ℝ => nativeFiniteDensity (packet7C3SelectedChart P i) g w L 0) atTop (𝓝 1) := by
  obtain ⟨du, _, hdu, _, hUV⟩ := selectedNativeUVInteraction_probe_tendsto_uniform P
  obtain ⟨dc, hdc, hGuard⟩ := selectedNativeUVRestart_initialColumn_guards P
  refine ⟨min du dc, lt_min hdu hdc, ?_⟩
  intro i w g hg
  let D := packet7C3SelectedChart P i
  let c := packet7InitialRadius D
  let Q := packet7C3Parameters D
  obtain ⟨H, p, hCut, hp, _⟩ := hUV i g (Metric.ball_subset_ball (min_le_left ..) hg) w
  obtain ⟨_, hcal, _⟩ := hGuard i w g (Metric.ball_subset_ball (min_le_right ..) hg)
  have hProbe : Tendsto (fun L : ℝ => nativeSourceProbe c L (0, 0) w w
      (gmt20NativeSourcePotential Q packet7C3UVProfile c packet7Gaussian g w w 0 L)) atTop
      (𝓝 (1 + p)) := by
    refine (tendsto_const_nhds.add hp).congr' ?_
    filter_upwards [hCut, eventually_nativeSeedTrim_periodGuards D 0] with L hCutL hPer
    obtain ⟨hL, _, hn, _, _⟩ := hPer
    rw [nativeSourceRestart_eq_free_add_of_uvInteractionLimit _ _ _ _ (packet7InitialRadius_pos D)
      hL w hCutL, packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one, one_smul, map_add]
    congr 1
    symm
    rw [nativeSourceProbe_eq_twoPointKernel, twoPointKernel_localQuadratic c hL _ _ hn w]
    simp
  have hfield : gmt20NativeField Q packet7C3UVProfile c packet7Gaussian g 0 ≠ 0 := by
    simp [gmt20NativeField, Q, packet7C3_bareField_eq_one]
  have h := nativeFiniteDensity_tendsto_of_probe D g w 0 hfield hProbe
  have he : packet7C3ComplexDensity D g 0 w = 1 := div_self hcal
  rwa [he] at h

/-- The signed atom subtracted in the calibrated seed converges on the
common UV disc. Its limit is shared by every fixed-period construction of
the UV interaction limit. -/
theorem selectedNativeUVCalibratedColumn_atom_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ Metric.ball (0 : ℂ) d → ∀ w : ℤˣ,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∃ γ : ℂ, ∀ H : (L : ℝ) → Alg (irDim c L),
        (∀ᶠ L in atTop, NativeUVInteractionLimit (packet7C3Parameters D)
          packet7C3UVProfile packet7Gaussian g c L w (H L)) →
        Tendsto (fun L => (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
          -(nativeOutgoingProbe D g w L 0 (H L) * nativeSourceUnitAtomAmplitude D g 0))
          atTop (𝓝 γ) := by
  obtain ⟨d, _, hd, _, hLimit⟩ := selectedNativeUVInteraction_probe_tendsto_uniform P
  refine ⟨d, hd, ?_⟩
  intro i g hg w D c
  obtain ⟨F, a, hF, ha, _⟩ := hLimit i g hg w
  let ζ := nativeDivisor D g 0
  let q := packet7C3ComplexOutgoingDensity D g 0 w
  let u := nativeSourceUnitAtomAmplitude D g 0
  refine ⟨q⁻¹ * -((ζ⁻¹ * a) * u), ?_⟩
  intro H hH
  have he : ∀ᶠ L in atTop, H L = F L := by
    filter_upwards [hH, hF, eventually_gt_atTop (0 : ℝ)] with L hHL hFL hL
    exact add_left_cancel ((nativeSourceRestart_eq_free_add_of_uvInteractionLimit _ _ _ _
      (packet7InitialRadius_pos D) hL w hHL).symm.trans
      (nativeSourceRestart_eq_free_add_of_uvInteractionLimit _ _ _ _
        (packet7InitialRadius_pos D) hL w hFL))
  refine (((ha.const_mul ζ⁻¹).mul_const u).neg.const_mul q⁻¹).congr' ?_
  filter_upwards [he] with L hL
  simp only [nativeOutgoingProbe, LinearMap.smul_apply, smul_eq_mul, hL, ζ, q, u, D]

end TiltedIsing.Impl.Reference.Packet7R1
