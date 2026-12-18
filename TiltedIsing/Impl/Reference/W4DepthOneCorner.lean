-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4ActualMarkedSymmetry
public import TiltedIsing.Impl.Reference.NativeColumnBoundedStep
import Mathlib.Tactic

/-! # Depth-one corner bound for the calibrated marked UV insertion -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The depth-one centered marked atoms are controlled by the noncontact
mass at the actual period's mesh fraction. The bound uses the signed
incoming representation of the calibrated UV insertion. -/
theorem selectedNativeW4DepthOne_cornerBudget_of_incoming
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ κ ρ e : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ →
      0 ≤ e → θ * e ≤ 1/2 →
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := (c/2)*L
      let X L := nativePositionTorusTrackTarget D g 1 0 0 L 0
      let x L := nativeCalibratedInsertion D g w L 0
      ‖g‖ < d → ‖nativeStepRatio D g 0‖ ≤ 1/201 → ‖nativeStepRatio D g 1‖ ≤ 1/201 →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : ℝ → NativePositionWords labels),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ B : ℝ≥0∞, B < ⊤ →
      (∀ᶠ (L : ℝ) in atTop, ∀ [Fact (0 < T L)],
        haveI : Fact (0 < (1 : ℝ) * T L) := ⟨by simpa using Fact.out (p := 0 < T L)⟩
        ∃ H, NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
          g c L w H ∧
        nativeJetFamilyMass (labels.degree 0) (T L) κ ρ 1 1 (labels.directions 0) (U L 0) ≤
          ENNReal.ofReal e ∧
        nativeJetFamilyMass (labels.degree 1) (T L) κ ρ 1 1 (labels.directions 1) (U L 1) ≤ B ∧
        (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L 0)
          (substitute (X L)) n)‖) ∧
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let Q := nativeReceivingLowModeProjection c L 0
        ∀ (m : Fin 2) v, HasSum (fun l => (basis _).coord v (Q (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors m l) (labels.directions m l) (U L m l))))
          ((basis _).coord v (Q (if m = 0 then X L else x L)))) →
      ∀ᶠ L : {L : ℝ // 0 < L} in comap Subtype.val atTop,
        haveI : Fact (0 < T L.val) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
        haveI : Fact (0 < ((2 : ℝ)^0)⁻¹ * T L.val) := ⟨by simpa using Fact.out (p := 0 < T L.val)⟩
        haveI : Fact (0 < (1/2 : ℝ) * T L.val) := ⟨mul_pos (by norm_num) Fact.out⟩
        let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let rows := nativePositionColumnRowsT labels D g w 0 L.val (U L.val) (x L.val)
        let mass l := nativeJetMass (T L.val) κ ρ (1/2) (1/2) (new.directions 1 l) (rows 1 l)
        let N := ∑' l : {l // ∀ a : NativePositionLocalLabel 1, l ≠ .contact a}, mass l.val
        N ≤ C * B ∧
          (∑' l, mass l) ≤ (1 + ENNReal.ofReal (12 * (Real.pi / (T L.val * (1/2))))) * N := by
  obtain ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, hStep⟩ :=
    selectedPositionColumn_boundedStep_of_finiteMass P
  obtain ⟨d, hd, hSymmetry⟩ := selectedNativeW4CalibratedRemainder_symmetry_of_uvInteractionLimit P
  refine ⟨θ, Γ, κ₀, min δ d, hθ, hΓ, hκ₀, lt_min hδ hd, ?_⟩
  intro κ ρ e hκ hcap hρ hGram he hSmall
  obtain ⟨C, _, hC, _, hFinite⟩ := hStep κ ρ e hκ hcap hρ hGram he hSmall
  refine ⟨C, hC, ?_⟩
  intro i g w D c T X x hg hz₀ hz₁ I labels U hDirs B hB hIncoming
  have hIdx : Tendsto (Subtype.val : {L : ℝ // 0 < L} → ℝ) (comap Subtype.val atTop) atTop :=
    tendsto_comap
  filter_upwards [hIdx.eventually hIncoming,
    hIdx.eventually (eventually_nativeColumn_cornerGuards D 0 (by norm_num : (0 : ℝ) < 1/1000))]
    with L hData hGuard
  have hT : 0 < T L.val := mul_pos (half_pos (packet7InitialRadius_pos D)) L.property
  have hR : ((2 : ℝ)^0)⁻¹ = 1 := by norm_num
  letI : Fact (0 < T L.val) := ⟨hT⟩
  letI : Fact (0 < ((2 : ℝ)^0)⁻¹ * T L.val) := ⟨by rw [hR]; simpa using hT⟩
  letI : Fact (0 < (((2 : ℝ)^0)⁻¹/2) * T L.val) := ⟨by rw [hR]; positivity⟩
  obtain ⟨H, hUVLimit, hOrd, hMark, hUV, hLog, hReads⟩ := hData
  have hSide : 1 ≤ T L.val := by simpa only [hR, one_mul] using hGuard.2.1.le
  obtain ⟨hParity, hTranslate⟩ := nativeW4CalibratedInsertion_even_translate D g w L.property (T L.val)
  obtain ⟨hCharge, hTurn⟩ :=
    hSymmetry i g (hg.trans_le (min_le_right ..)) w L.val L.property hSide hUVLimit
  have hm₀ : nativeJetFamilyMass (labels.degree 0) (T L.val) κ ρ ((2^0 : ℝ)⁻¹) ((2^0 : ℝ)⁻¹)
      (labels.directions 0) (U L.val 0) ≤ ENNReal.ofReal e := by
    simpa only [hR] using hOrd
  have hm₁ : nativeJetFamilyMass (labels.degree 1) (T L.val) κ ρ ((2^0 : ℝ)⁻¹) ((2^0 : ℝ)⁻¹)
      (labels.directions 1) (U L.val 1) ≤ B := by
    simpa only [hR] using hMark
  have h := @hFinite i g w 0 (hg.trans_le (min_le_left ..)) hz₀ hz₁ L.val L.property
    inferInstance inferInstance inferInstance hSide hGuard.2.1 hGuard.2.2.1 hGuard.2.2.2
    I labels (U L.val) (x L.val) hDirs (Or.inl rfl) hm₀ (hm₁.trans_lt hB) hParity hTranslate
    hUV (fun _ hk => (Nat.not_lt_zero _ hk).elim) hLog hReads hCharge hTurn
  letI : Fact (0 < (1 : ℝ) * T L.val) := ⟨by simpa only [one_mul] using hT⟩
  letI : Fact (0 < (1/2 : ℝ) * T L.val) := ⟨mul_pos (by norm_num) hT⟩
  let next := nativePositionShellWordLabels labels nativePositionLocalWordLabels
  let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
    nativeJetMass (T L.val) κ ρ (1/2) (1/2) (next.directions 1 l)
      (nativePositionColumnRowsT labels D g w 0 L.val (U L.val) (x L.val) 1 l)
  let noncontact := {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 |
    ∀ a : NativePositionLocalLabel 1, l ≠ .contact a}
  change (∑' l : noncontact, mass l.val) ≤ C * B ∧ _
  have hSubtotal : (∑' l : noncontact, mass l.val) ≤ ∑' l, mass l :=
    (ENNReal.summable (f := fun l : noncontact => mass l.val)).tsum_le_tsum_of_inj
      Subtype.val Subtype.val_injective (fun _ _ => zero_le) (fun _ => le_rfl)
      ENNReal.summable
  have hTotal : (∑' l, mass l) ≤ C *
      nativeJetFamilyMass (labels.degree 1) (T L.val) κ ρ 1 1 (labels.directions 1) (U L.val 1) := by
    simpa only [hR, nativeJetFamilyMass] using h.2.1
  exact ⟨hSubtotal.trans (hTotal.trans (mul_le_mul' le_rfl hMark)),
    by simpa only [hR, nativeJetFamilyMass] using h.2.2.2.2.1⟩

end TiltedIsing.Impl.Reference.Packet7R1
