-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedJetOutput
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledWickPairing
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedTestSum
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedWickMassBridge
import Mathlib.Tactic

/-! # Cumulant identification of the rescaled one-retained lattice output -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- The representative constructed from the rescaled contraction and sampling
rows acts on the physical one-retained cumulant. The low-field spectral
condition supplies summability when the marked retained site moves to the
source (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_jetCumulantOutput_of_rescaledMasses
    {r q n : ℕ} (D : AdaptedInfraredCutoffData) (j : ℕ)
    (g : JetKernelOneStepPairingData D.shell.p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ v, Even (a.words v).length)
    (first second contracted : Fin (q + q + n)) (slot : Fin n) (κ : ℝ) (hκ : 0 ≤ κ)
    (hpair : ∃ i : Fin q,
      (first = sourceBlackBlock q n i ∧ second = sourceRetainedBlock q n slot ∧
        contracted = sourceBlackBlock q n i) ∨
      (first = sourceRetainedBlock q n slot ∧ second = sourceWhiteBlock q n i ∧
        contracted = sourceWhiteBlock q n i))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) :
    let s := infraredScale D.shell j
    let g' := sourceRGRescaledPairing g s
    let K' (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) :=
      (s : ℂ) ^ jetWordOrder α * K i α x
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
        ‖sourceRGContractedHistoryDifference g' a u.2 u.1 black white 0‖) *
        ‖jetKernelOneStepInputProduct a K' u.1‖
    let sampledMass (u : (Z × (ℤ × ℤ)) × H) :=
      let sample := sourceRGRetainedHistorySample g' a u.2 cutoff κ s u.1.1 contracted slot 0 u.1.2
      (s ^ 2)⁻¹ * sample.1 * ‖sample.2‖ * ‖jetKernelOneStepInputProduct a K' u.1.1‖
    let both (z : Z) :=
      let center := Function.update z contracted ((z contracted).1, (0 : ℤ × ℤ))
      let retained := sourceRetainedBlock q n slot
      Function.update center retained ((center retained).1, (0 : ℤ × ℤ))
    let jet (z : Z) (l : Fin n) := (z (sourceRetainedBlock q n l)).1
    let covariance (z : Z) : Matrix (Fin q) (Fin q) ℂ :=
      fun b v => g.value (z (sourceBlackBlock q n b)) (z (sourceWhiteBlock q n v))
    let coeff (z : Z) := (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K z
    Summable contractedMass → Summable sampledMass →
    ∃ W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (Summable (fun u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ) =>
          weight u.2 * s ^ jetWordOrder u.1 * ‖W u.1 u.2‖) ∧
        (∑' u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ), weight u.2 * s ^ jetWordOrder u.1 * ‖W u.1 u.2‖) ≤
          (∑' u, contractedMass u) + ∑' u, sampledMass u) ∧
      ∀ (α : Fin n → JetLeg) {R : ℝ} (φ : (l : Fin n) → JetLowFunction R (α l).1),
        R ≤ Real.pi →
        ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
        (∀ᵐ k ∂(φ slot).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
        let test (x : Fin n → ℤ × ℤ) := ∏ l, ((φ l).jet (α l).2).value (jetShellSite (x l))
        HasSum (fun x => W α x * test x)
          (∑' z : {z : Z // jet z = α}, coeff z.val *
            (renormalizedVertexCumulant a (covariance z.val) * test (sites z.val) -
              renormalizedVertexCumulant a (covariance (both z.val)) * test (sites (both z.val)))) := by
  intro s g' K' cutoff Z H black white sites weight contractedMass sampledMass both jet covariance coeff
    hA hB
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let sign := sourceRGWickHistorySign a
  have hsign := norm_sourceRGWickHistorySign a
  obtain ⟨W, hW, hTest⟩ :=
    sourceRGRetainedHistory_jetOutput_of_rescaledMasses D j g a first second contracted slot κ hκ
      hpair K sign hsign hA hB
  obtain ⟨⟨hContracted, -⟩, ⟨hSampled, -⟩⟩ :=
    sourceRGRetainedHistory_signedPhysicalMass_of_masses g' a first second contracted slot κ s
      hpair cutoff K' sign hsign hA hB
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
  have hlabels (z : Z) (v : Fin (q + q + n)) : (both z v).1 = (z v).1 := by
    have move (y : Z) (k : Fin (q + q + n)) :
        (Function.update y k ((y k).1, (0 : ℤ × ℤ)) v).1 = (y v).1 := by
      by_cases h : v = k
      · subst v
        rw [Function.update_self]
      · rw [Function.update_of_ne h]
    unfold both
    rw [move, move]
  refine ⟨W, hW, ?_⟩
  intro α R φ hR hmargin hφ test
  let I := {u : Z × H // jet u.1 = α}
  let factor (U : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
      (Fin (a.words v).length → ℤ × ℤ) → ℂ) (u : Z × H) :=
    sign u.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a U u.1
  let V (G : JetKernelOneStepPairingData D.shell.p) (u : I) (z : Z) :=
    sourceShellHistoryValue u.val.2.1.val a.blackVertex a.whiteVertex u.val.2.2.val
      (fun b v => G.value (z (sourceBlackBlock q n b)) (z (sourceWhiteBlock q n v)))
  let tested (G : JetKernelOneStepPairingData D.shell.p)
      (U : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
        (Fin (a.words v).length → ℤ × ℤ) → ℂ) (u : I) :=
    factor U u.val * V G u u.val.1 * test (sites u.val.1) -
      factor U u.val * V G u (both u.val.1) * test (sites (both u.val.1))
  let term (G : JetKernelOneStepPairingData D.shell.p)
      (U : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
        (Fin (a.words v).length → ℤ × ℤ) → ℂ) (u : I) :=
    ((((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a U u.val.1) * sign u.val.2 *
      (V G u u.val.1 * test (sites u.val.1) -
        V G u (both u.val.1) * test (sites (both u.val.1)))
  have hterm G U (u : I) : tested G U u = term G U u := by
    dsimp only [tested, term, factor]
    ring
  have hT : Summable (tested g' K') :=
    sourceRGRetainedWickFiber_test_summable_of_summable D j κ hκ g' a Prod.snd Prod.fst (factor K')
      contracted hc slot 0 α hContracted hSampled φ hR hmargin hφ
  have hpair := (sourceRGCenteredWickPairing_summable_and_tsum_eq_of_rescaled g a heven hs
    α test both hlabels K (hT.congr (hterm g' K'))).2
  change (∑' u : I, term g K u) = _ at hpair
  have hsum : HasSum (fun x => W α x * test x) (∑' u : I, tested g K u) :=
    hTest α φ hR hmargin hφ
  rwa [tsum_congr (hterm g K), hpair] at hsum

end TiltedIsing.Impl.RG
