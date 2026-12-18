-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTunedSelection
public import TiltedIsing.Impl.RG.CriticalFlowTunedBrouwer
public import TiltedIsing.Impl.RG.CriticalFlowCorrectionContinuity
import all TiltedIsing.Impl.RG.CriticalFlowOuterCoefficients
import TiltedIsing.Impl.RG.CoefficientRgSampledShellPairingContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningChartNorm
import TiltedIsing.Impl.RG.CoefficientRgSampledWickStepContinuity
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Continuity of the compensated endpoint on the tuning curve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Weak51
open scoped ENNReal

local instance packetFiveTunedEndpointOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem packetFive_firstStepKernel_continuous_of_signedCoefficients
    [LinearOrder FieldOccurrence] {X Y : Type*} [TopologicalSpace X]
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {C : FirstStepFamilyConstants}
    (split : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (packing : X → Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (K : X → FirstStepFamilyData Y C) (y : X → Y) (a c : {u : ℝ // 0 < u}) (r : X → {u : ℝ // 0 < u})
    (p : X → Fin 2 → ℝ × ℝ) (hp : ∀ w, Continuous fun x => p x w)
    (hSep : ∀ x w w', w ≠ w' → 2 * (r x).val < momentumTorusDistance (p x w) (p x w'))
    (hAnchor : ∀ x, anchoredKernelNorm (movingFirstStepSignedKernel split (K x) L (packing x) 1 sites (y x))
      a c ≠ ⊤)
    (hSigned : ∀ S, Continuous fun x => movingFirstStepSignedKernel split (K x) L (packing x) 1 sites (y x) S)
    (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    Continuous fun x => (movingFirstStepPhysicalInteraction split L (packing x) (K x) (y x) sites a c (r x)
      (p x) (hSep x) (hAnchor x)).toJetKernel.value n l z := by
  classical
  let α : Fin n → Fin 4 := fun i => (l i).1
  let v := initialEndpoint_originalTuple α (fun i => -z i)
  have hphase : Continuous fun x => infraredFermiPhase (p x) α z := by
    unfold infraredFermiPhase
    apply Complex.continuous_exp.comp
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro i _
    apply Complex.continuous_ofReal.comp
    have h : Continuous fun x => infraredSignedMomentum (α i) (p x (infraredLabelFlavor (α i))) := by
      unfold infraredSignedMomentum
      split_ifs
      · exact hp _
      · exact (hp _).neg
    exact (h.fst.mul_const _).add (h.snd.mul_const _)
  let k (x : X) := movingFirstStepSignedKernel split (K x) L (packing x) 1 sites (y x)
  have hKernel : Continuous fun x => initialEndpoint_orderedSupport (k x) v * infraredFermiPhase (p x) α z :=
    ((hSigned _).const_mul _).mul hphase
  by_cases h : 2 ≤ n ∧ ∀ i, (l i).2 = JetMultiIndex.zero
  · refine hKernel.congr fun x => ?_
    change _ = if 2 ≤ n ∧ ∀ i, (l i).2 = JetMultiIndex.zero then _ else 0
    rw [ite_eq_left h]
    rfl
  · simpa only [RenormalizedQuasiparticleInteraction.toJetKernel, h, ite_false] using
      (continuous_const : Continuous fun _ : X => (0 : ℂ))

/-- The first integration and the exact compensating jet vary continuously
along the weight curve. The signed first-step coefficients already use
the packing of the given member (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_outerInput_continuous_on_weightCurve_of_signedCoefficients
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b)
    {X : Type} [TopologicalSpace X] [Nonempty X]
    (i : X → W.weights) (y : X → DressedSourceParameter s.val b)
    (hy : Continuous fun x => (y x).val)
    (hp : ∀ ν, Continuous fun x => (P.O (i x) (y x)).shell.p ν)
    (sites : ℕ ≃ HexCoord) (a c : {x : ℝ // 0 < x})
    (hMark : ∀ x, firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K (i x)) P.packingSize (P.packing (i x)) sites (y x)) a c 0 < ⊤)
    (hSigned : ∀ I, Continuous fun x => movingFirstStepSignedKernel Q (P.K (i x)) P.packingSize
      (P.packing (i x)) 1 sites (y x) I) (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    Continuous fun x => (physicalT2OuterInput Q P (i x) (y x) sites a c (hMark x)).value n l z := by
  let O (x : X) := P.O (i x) (y x)
  have hScale (x : X) : (O x).shell.dStar = s := (P.chart (i x) (y x)).1
  have hAnchor (x : X) : anchoredKernelNorm
      (movingFirstStepSignedKernel Q (P.K (i x)) P.packingSize (P.packing (i x)) 1 sites (y x)) a c ≠ ⊤ := by
    have hk := (hMark x).ne
    rw [firstBulkSourceMarkedNorm_zero] at hk
    simpa only [movingFirstStepBulkKernel_zero_index] using hk
  have hU := packetFive_firstStepKernel_continuous_of_signedCoefficients Q P.packingSize
    (fun x => P.packing (i x)) sites (fun x => P.K (i x)) y a c (fun x => movingNativeScale (O x).shell.dStar)
    (fun x => (O x).shell.p) hp (fun x => physicalT2_nativeSeparated (O x)) hAnchor hSigned n l z
  have hJ := packetFour_compensator_coefficient_continuous (fun x => (O x).shell.p)
    (fun x => (y x).val) hy s.val n l z
  refine (hU.add hJ).congr ?_
  intro x
  have hs : (O x).shell.dStar.val = s.val := congrArg Subtype.val (hScale x)
  have h := congrArg (fun d =>
    (JetKernel.localize (O x).shell.p d (coefficientRgCompensatingJet (y x).val)).value n l z) hs.symm
  exact congrArg (fun v => (movingFirstStepPhysicalInteraction Q P.packingSize (P.packing (i x))
    (P.K (i x)) (y x) sites a c (movingNativeScale (O x).shell.dStar) (O x).shell.p
    (physicalT2_nativeSeparated (O x)) (hAnchor x)).toJetKernel.value n l z + v) h

private theorem packetFive_correctionPairing_continuous
    {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [LocallyCompactSpace Y] [CompactSpace Y] [Nonempty Y]
    (s : {x : ℝ // 0 < x}) (O : Y → AdaptedInfraredCutoffData)
    (hS : ∀ y, (O y).shell.dStar = s)
    (hA : Continuous fun z : Y × (ℝ × ℝ) => (O z.1).A z.2)
    (hProfile : Continuous fun z : Y × (ℝ × ℝ) => (O z.1).shell.chi z.2)
    (hDisp : ∀ ν, Continuous fun z : Y × (ℝ × ℝ) => localDispersion (O z.1).shell ν z.2)
    (l m : JetLeg × (ℤ × ℤ)) :
    Continuous fun y => (sourceRGShellPairing (O y) (movingNativeCorrectionSymbol (O y))).value l m := by
  have hOuter (y : Y) : infraredScale (O y).shell 0 = s.val := by
    simp [infraredScale, hS]
  have hNative (y : Y) : infraredScale (movingNativeChart (O y)).shell 0 = s.val / 2 := by
    unfold infraredScale
    rw [pow_zero, div_one]
    change (O y).shell.dStar.val / 2 = _
    rw [hS]
  let scale (d : ℝ) (z : Y × (ℝ × ℝ)) := (z.1, d⁻¹ • z.2)
  have hscale (d : ℝ) : Continuous (scale d) := by
    dsimp only [scale]
    fun_prop
  let arg (d : ℝ) (z : Y × (ℝ × ℝ)) := (z.1, (O z.1).A (d⁻¹ • z.2))
  have harg (d : ℝ) : Continuous (arg d) := continuous_fst.prodMk (hA.comp (hscale d))
  have hNum : Continuous fun z : Y × (ℝ × ℝ) => movingNativeCorrectionNumerator (O z.1) z.2 := by
    have h₁ := hProfile.comp (harg s.val)
    have h₂ := TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey.1.continuous.comp
      ((harg (s.val / 2)).snd)
    apply (Complex.continuous_ofReal.comp (h₁.sub h₂)).congr
    intro z
    simp only [arg, movingNativeCorrectionNumerator, adaptedInfraredCutoff,
      nativeAdaptedInfraredCutoff, hOuter, hNative]
    rfl
  have hSupport (y : Y) (w : Fin 2) :
      Function.support (movingNativeCorrectionSymbol (O y) w) ⊆
        adaptedInfraredMomentumAnnulus (O y) 0 := by
    intro q hq
    apply movingNativeCorrection_support (O y)
    intro hz
    exact hq (by simp only [movingNativeCorrectionSymbol, hz, zero_div])
  have hSym (w : Fin 2) : Continuous (fun z : Y × (ℝ × ℝ) =>
      movingNativeCorrectionSymbol (O z.1) w z.2) := by
    apply coefficientRgSampledShellMultiplier_continuous_of_annularSupport O 0 _
      (fun z => movingNativeCorrectionNumerator (O z.1) z.2)
      (fun z => localDispersion (O z.1).shell w z.2) hNum (hDisp w)
    · simp only [hOuter]
      exact continuous_const
    · exact hA
    · exact fun _ => rfl
    · exact fun y => hSupport y w
    · exact fun y q => movingNativeCorrection_denominator_ne_zero (O y) w
  have hInv := (coefficientRgSampledChartOperators_continuous_of_joint O hA).2
  let y₀ : Y := Classical.choice inferInstance
  obtain ⟨v, _, hI⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set Y).Nonempty from ⟨y₀, Set.mem_univ _⟩) hInv.norm.continuousOn
  let I := ‖jetAdaptedMomentumInverse (O v)‖
  apply coefficientRgSampledShellPairing_continuous_of_compactSupport O
    (fun y => movingNativeCorrectionSymbol (O y)) hSym (I * (2 * s.val)) _ l m
  intro y w q hOut
  by_contra hn
  apply hOut
  rw [Metric.mem_closedBall, dist_zero_right]
  have hAnn := hSupport y w hn
  exact (jetShell_adaptedAnnulus_le_lowRadius (O y) (h := 0) le_rfl q hAnn).trans (by
    rw [hOuter]
    exact mul_le_mul_of_nonneg_right (hI (Set.mem_univ y)) (by positivity [s.property]))

/-- The actual normalized cutoff correction is continuous coefficientwise
under the ordinary marked endpoint reserves. It uses the full
compensated input before evaluating its untrimmed output. -/
theorem physicalPacketFive_correctedEndpoint_continuous_on_weightCurve_of_outerCoefficients
    {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [LocallyCompactSpace Y] [CompactSpace Y] [Nonempty Y]
    (s : {x : ℝ // 0 < x}) (O : Y → AdaptedInfraredCutoffData)
    (hScale : ∀ y, (O y).shell.dStar = s)
    (hp : ∀ ν, Continuous fun y => (O y).shell.p ν)
    (hA : Continuous fun z : Y × (ℝ × ℝ) => (O z.1).A z.2)
    (hProfile : Continuous fun z : Y × (ℝ × ℝ) => (O z.1).shell.chi z.2)
    (hDisp : ∀ ν, Continuous fun z : Y × (ℝ × ℝ) => localDispersion (O z.1).shell ν z.2) :
    ∀ (V : ∀ y : Y, JetKernel (O y).shell.p) {κ ρ c₁ cΓ x : ℝ},
    0 < κ → 0 < ρ → 0 ≤ c₁ → 0 < cΓ → 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (∀ y, (V y).normAt κ (2 * ρ) s.val ≤ ENNReal.ofReal x) →
    (∀ y, JetKernelTreeShellControl
      (sourceRGShellPairing (O y) (movingNativeCorrectionSymbol (O y))) κ s.val c₁ cΓ) →
    (∀ n l z, Continuous fun y => (V y).value n l z) →
    ∀ n l z, Continuous fun y => (physicalNativeUVBulkKernel (O y) (V y)).value n l z := by
  intro V κ ρ c₁ cΓ x hκ hρ hc₁ hcΓ hx hsmall hR hNorm hShell hCoeff n l z
  let g (y : Y) := sourceRGShellPairing (O y) (movingNativeCorrectionSymbol (O y))
  let sampler : JetSamplingKernel := coefficientRgReferenceSampler
  have hNorm₁ (y : Y) : (V y).normAt κ ρ s.val ≤ ENNReal.ofReal x := by
    apply le_trans _ (hNorm y)
    unfold JetKernel.normAt
    apply ENNReal.tsum_le_tsum
    intro d
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hρ.le (by linarith) _) (Real.rpow_nonneg s.property.le _))) le_rfl
  have h := coefficientRgSampledWick_normalizedStep_continuous_of_normReserve
    (fun y => (O y).shell.p) g V (fun _ => 1) hκ hρ s.property
    (by norm_num : (1 : ℝ) < 2) hc₁ hcΓ hx (ε := 0) (by norm_num)
    (fun _ => by simp) (fun _ => one_ne_zero) continuous_const
    (fun _ => by simpa using hR) hsmall hNorm₁ hNorm hShell hp
    (packetFive_correctionPairing_continuous s O hScale hA hProfile hDisp) hCoeff n l z
  exact h.congr (fun y => by simp [physicalNativeUVBulkKernel, g, JetKernel.normalize])

end TiltedIsing.Impl.RG.Packet3
