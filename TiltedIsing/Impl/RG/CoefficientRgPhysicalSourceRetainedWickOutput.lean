-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedJointMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedWickMassBridge
import Mathlib.Tactic

/-! # Lattice representatives for the signed one-retained Wick sector -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- The one-retained physical masses control a single lattice kernel across
all retained words and positions. For each word its action on adapted low
fields equals the signed Wick subtraction (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_jointOutput_of_masses
    {r q n : ℕ} (D : AdaptedInfraredCutoffData) (j : ℕ)
    (g : JetKernelOneStepPairingData D.shell.p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (first second contracted : Fin (q + q + n)) (slot : Fin n) (κ : ℝ) (hκ : 0 ≤ κ)
    (hpair : ∃ i : Fin q,
      (first = sourceBlackBlock q n i ∧ second = sourceRetainedBlock q n slot ∧
        contracted = sourceBlackBlock q n i) ∨
      (first = sourceRetainedBlock q n slot ∧ second = sourceWhiteBlock q n i ∧
        contracted = sourceWhiteBlock q n i))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) :
    let s := infraredScale D.shell j
    let cutoff (x : ℤ × ℤ) :=
      shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) first
    let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) second
    let sites (z : Z) := fun l : Fin n => (z (sourceRetainedBlock q n l)).2
    let weight (y : Fin n → ℤ × ℤ) := jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) y)
    let contractedMass (u : Z × H) :=
      (s ^ 2)⁻¹ * (weight (sites u.1) *
        ‖sourceRGContractedHistoryDifference g a u.2 u.1 black white 0‖) *
        ‖jetKernelOneStepInputProduct a K u.1‖
    let sampledMass (u : (Z × (ℤ × ℤ)) × H) :=
      let sample := sourceRGRetainedHistorySample g a u.2 cutoff κ s u.1.1 contracted slot 0 u.1.2
      (s ^ 2)⁻¹ * sample.1 * ‖sample.2‖ * ‖jetKernelOneStepInputProduct a K u.1.1‖
    ∀ (sign : H → ℂ), (∀ h, ‖sign h‖ = 1) →
    let value (u : Z × H) (z : Z) :=
      sign u.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K u.1 *
        sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val
          (fun k l => g.value (z (sourceBlackBlock q n k)) (z (sourceWhiteBlock q n l)))
    let both (z : Z) :=
      let center := Function.update z contracted ((z contracted).1, (0 : ℤ × ℤ))
      let retained := sourceRetainedBlock q n slot
      Function.update center retained ((center retained).1, (0 : ℤ × ℤ))
    let jet (u : Z × H) := fun l : Fin n => (u.1 (sourceRetainedBlock q n l)).1
    Summable contractedMass → Summable sampledMass →
    ∃ W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (Summable (fun u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ) =>
          weight u.2 * ‖W u.1 u.2‖) ∧
        (∑' u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ), weight u.2 * ‖W u.1 u.2‖) ≤
          (∑' u, contractedMass u) + ∑' u, sampledMass u) ∧
      ∀ (α : Fin n → JetLeg) {R : ℝ} (φ : (l : Fin n) → JetLowFunction R (α l).1),
        R ≤ Real.pi →
        ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
        (∀ᵐ k ∂(φ slot).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
        let test (x : Fin n → ℤ × ℤ) := ∏ l, ((φ l).jet (α l).2).value (jetShellSite (x l))
        HasSum (fun x => W α x * test x)
          (∑' u : {u : Z × H // jet u = α},
            (value u.val u.val.1 * test (sites u.val.1) -
              value u.val (both u.val.1) * test (sites (both u.val.1)))) := by
  classical
  intro s cutoff Z H black white sites weight contractedMass sampledMass sign hsign value both jet hA hB
  have hc : contracted.val < q + q := by
    obtain ⟨i, h | h⟩ := hpair
    · rw [h.2.2]
      change i.val < q + q
      have := i.isLt
      omega
    · rw [h.2.2]
      change q + i.val < q + q
      have := i.isLt
      omega
  obtain ⟨⟨hContracted, hContractedEq⟩, ⟨hSampled, hSampledEq⟩⟩ :=
    sourceRGRetainedHistory_signedPhysicalMass_of_masses g a first second contracted slot κ s
      hpair cutoff K sign hsign hA hB
  let factor (u : Z × H) :=
    sign u.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K u.1
  have hOut := fun α =>
    sourceRGRetainedWickFiber_output_of_summable D j κ hκ g a Prod.snd Prod.fst factor
      contracted hc slot 0 α
  simp only [← mul_assoc] at hContracted hSampled hContractedEq hSampledEq
  choose W hW hTest using fun α => hOut α hContracted hSampled
  refine ⟨W, ?_, ?_⟩
  · have h := sourceRGRetainedWickFiber_jointMass_of_summable jet _ _ hContracted hSampled
      (W := W) weight (fun _ => Real.exp_nonneg _) hW
    refine ⟨h.1, h.2.trans_eq ?_⟩
    simpa only [contractedMass, sampledMass, ← mul_assoc] using
      congrArg₂ (· + ·) hContractedEq hSampledEq
  · exact hTest

end TiltedIsing.Impl.RG
