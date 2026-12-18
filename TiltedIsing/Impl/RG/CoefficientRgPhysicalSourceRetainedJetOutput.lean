-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedWickOutput
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedJetSubtraction
import Mathlib.Tactic

/-! # One-retained lattice output from the rescaled row masses -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- The rescaled one-retained contraction and sampling masses control the
jet-weighted mass of a representative of the original signed subtraction.
The factor divided out is constant on each retained-word fiber, including
when the retained site is moved to the source (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_jetOutput_of_rescaledMasses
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
          weight u.2 * s ^ jetWordOrder u.1 * ‖W u.1 u.2‖) ∧
        (∑' u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ), weight u.2 * s ^ jetWordOrder u.1 * ‖W u.1 u.2‖) ≤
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
  intro s g' K' cutoff Z H black white sites weight contractedMass sampledMass sign hsign
    value both jet hA hB
  have hs : 0 < s := by
    change 0 < infraredScale D.shell j
    exact div_pos D.shell.dStar.property (by positivity)
  obtain ⟨V, ⟨hV, hBound⟩, hTest⟩ :=
    sourceRGRetainedHistory_jointOutput_of_masses D j g' a first second contracted slot κ hκ
      hpair K' sign hsign hA hB
  let c (α : Fin n → JetLeg) : ℂ := (s : ℂ) ^ jetWordOrder α
  have hc (α : Fin n → JetLeg) : c α ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  let W (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) := (c α)⁻¹ * V α x
  have hMass (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :
      weight u.2 * s ^ jetWordOrder u.1 * ‖W u.1 u.2‖ = weight u.2 * ‖V u.1 u.2‖ := by
    have hcNorm : ‖c u.1‖ = s ^ jetWordOrder u.1 := by
      simp only [c, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [← hcNorm]
    simp only [W, norm_mul, norm_inv]
    rw [← mul_assoc, mul_assoc (weight u.2), mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hc u.1)),
      mul_one]
  refine ⟨W, ⟨hV.congr (fun u => (hMass u).symm), (tsum_congr hMass).trans_le hBound⟩, ?_⟩
  intro α R φ hR hLow hSupport test
  let value' (u : Z × H) (z : Z) :=
    sign u.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K' u.1 *
      sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val
        (fun k l => g'.value (z (sourceBlackBlock q n k)) (z (sourceWhiteBlock q n l)))
  let term (u : {u : Z × H // jet u = α}) :=
    value u.val u.val.1 * test (sites u.val.1) -
      value u.val (both u.val.1) * test (sites (both u.val.1))
  let term' (u : {u : Z × H // jet u = α}) :=
    value' u.val u.val.1 * test (sites u.val.1) -
      value' u.val (both u.val.1) * test (sites (both u.val.1))
  have hterm (u : {u : Z × H // jet u = α}) : term' u = c α * term u := by
    have hMove (z : Z) (k i : Fin (q + q + n)) :
        (Function.update z k ((z k).1, (0 : ℤ × ℤ)) i).1 = (z i).1 := by
      by_cases h : i = k
      · subst i
        rw [Function.update_self]
      · rw [Function.update_of_ne h]
    have hlabels (i : Fin (q + q + n)) : (both u.val.1 i).1 = (u.val.1 i).1 := by
      unfold both
      rw [hMove, hMove]
    have h := sourceRGWickHistory_sub_withChildJetWeight g hs a u.val.2
      u.val.1 u.val.1 (both u.val.1) (fun _ => rfl) hlabels K
      (sign u.val.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ))
      (test (sites u.val.1)) (test (sites (both u.val.1)))
    change _ = c (jet u.val) * _ at h
    rw [u.property] at h
    dsimp only [term, term', value, value', g', K'] at *
    linear_combination h
  have hSum : HasSum (fun x => V α x * test x) (∑' u, term' u) :=
    hTest α φ hR hLow hSupport
  rw [tsum_congr hterm, tsum_mul_left] at hSum
  have hTest' := hSum.mul_left (c α)⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ (hc α), one_mul] at hTest'
  simpa only [W, mul_assoc] using hTest'

end TiltedIsing.Impl.RG
