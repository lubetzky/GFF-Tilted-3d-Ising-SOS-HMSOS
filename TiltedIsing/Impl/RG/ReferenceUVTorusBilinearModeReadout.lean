-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearIntegratedLog
public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearPhase
public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearPinnedPair
import all TiltedIsing.Impl.RG.ReferenceUVTorusBilinearPinnedPair
import Mathlib.Tactic

/-! # Signed pinned expansion of the two-leg torus readout -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Sum of the signed pinned phase pairings on the two-leg output
chart, at one coupling order and with any chosen source pin. -/
@[expose] noncomputable def referenceUV_bilinearPinnedWordPairings {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (j : Fin q) (ω ω' : Bool) (k : ℤ × ℤ) : ℂ :=
  ∑ s : {s // s ∈ referenceUV_bareSelections r q 2},
    ∫ᵛ y, referenceUV_bilinearWordPhase L k ω ω' (referenceUV_bilinearRetainedWord χ s) y
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        (referenceUV_bilinearSelectedCoefficient L v χ s (.inr j)).anchoredLog L hL M h n (.inr j)]

private theorem pinnedWordPairings_cast {r q f : ℕ} (hf : f = 2)
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (j : Fin q) (ω ω' : Bool) (k : ℤ × ℤ) :
    (∑ s : {s // s ∈ referenceUV_bareSelections r q f},
      ∫ᵛ y, referenceUV_bilinearWordPhase L k ω ω'
        (referenceUV_bilinearRetainedWord χ s ∘ Fin.cast hf.symm)
        (y ∘ (finCongr hf.symm).sumCongr (Equiv.refl (Fin q)))
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          (referenceUV_bilinearSelectedCoefficient L v χ s (.inr j)).anchoredLog L hL M h n (.inr j)]) =
      referenceUV_bilinearPinnedWordPairings (r := r) L hL M h n v χ j ω ω' k := by
  subst f
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Each term in the matched Fourier readout is the signed phase
pairing with the corresponding source-pinned selection. The area
from restoring translation cancels two of the four powers of the
period needed to read the two position probes. -/
theorem referenceUV_bilinearModeCumulant_eq_pinnedPairings {r q : ℕ}
    [Nonempty (Fin (r+q))] (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : ReferenceUVBilinearChiralities q) (j : Fin q)
    (ω ω' : Bool) (k : ReferenceDensityRetainedMode L hL M) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let p := referenceUV_fieldGeneratorIndex true (referenceDensityTorusFieldModeEquiv L hL M (ω,k))
    let t := referenceUV_fieldGeneratorIndex false (referenceDensityTorusFieldModeEquiv L hL M (ω',k))
    let u : Finset (Fin (2*d)) := {p,t}
    let hu : u.card = 2 := Finset.card_pair (by
      intro he
      have hp := (referenceDensityTorusFieldModeEquiv L hL M (ω,k)).isLt
      have hval := congrArg Fin.val he
      change (referenceDensityTorusFieldModeEquiv L hL M (ω,k)).val =
        d + (referenceDensityTorusFieldModeEquiv L hL M (ω',k)).val at hval
      omega)
    let X := Sum.elim
      (fun _ : Fin r => referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v))
      (fun i : Fin q => ((L : ℂ)^2) • referenceUV_bilinearFourier L hL M (χ i).1 (χ i).2 0)
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let D := gaussianCovarianceJointCumulant C
      (fun i => referenceUV_externalSubstitution (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
        (X (finSumFinEquiv.symm i)))
    let A := fun s : {s // s ∈ referenceUV_bareSelections r q u.card} =>
      referenceUV_bilinearSelectedCoefficient L v χ s (.inr j)
    let P := fun (s : {s // s ∈ referenceUV_bareSelections r q u.card}) y => referenceUV_bilinearWordPhase L k.val ω ω'
      (referenceUV_bilinearRetainedWord χ s ∘ Fin.cast hu.symm)
      (y ∘ (finCongr hu.symm).sumCongr (Equiv.refl (Fin q)))
    (L : ℂ)^2 * (monomialBasis d).coord u D =
      referenceUV_bilinearPinnedWordPairings (r := r) L hL M h n v χ j ω ω' k.val := by
  classical
  intro d p t u hu X C D A P
  let full := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let B := fun (s : {s // s ∈ referenceUV_bareSelections r q u.card}) => referenceUV_bilinearSelectedCoefficient_withProbes L v χ u
    (referenceUV_bilinearFourierField L hL M χ) s (.inr j)
  let V := referenceUV_barePotentialDensity (r := r) (q := q) L v
  have hfull : (monomialBasis d).coord u D =
      ∫ x, V x * ∑ s, (B s).logDensity L hL M h n x ∂full := by
    have hfull := referenceUV_bilinearFourierCumulant_eq_fullCell_selectedLogs (r := r)
      L hL M h n v hv hev χ u (.inr j) (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    exact hfull
  have he (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (x : ReferenceUVBarePositions r q) :
      (L : ℂ)^4 * (B s).logDensity L hL M h n x =
        (A s).logDensity L hL M h n x * P s ((A s).positions x) := by
    change (L : ℂ)^4 * _ = _
    rw [referenceUV_bilinearSelectedLog_withProbes L hL v χ M h n u
      (referenceUV_bilinearFourierField L hL M χ) s (.inr j) x, mul_left_comm]
    apply congrArg (fun z : ℂ => (A s).logDensity L hL M h n x * z)
    refine (congrArg (fun W : Algebra d => (L : ℂ)^4 * (monomialBasis d).coord u W)
      (referenceUV_bilinearSelectedWedge_fourier L hL M v χ u hu s (.inr j) x)).trans ?_
    exact referenceUV_bilinearModeWedge_coord L hL M ω ω' k
      (referenceUV_bilinearRetainedWord χ s ∘ Fin.cast hu.symm)
      ((A s).positions x ∘ (finCongr hu.symm).sumCongr (Equiv.refl (Fin q)))
  have hp (s) : Continuous (P s) :=
    (referenceUV_bilinearWordPhase_continuous L k.val ω ω' _).comp
      (continuous_pi fun i => continuous_apply _)
  have hb (s y) : ‖P s y‖ ≤ 1 := referenceUV_bilinearWordPhase_norm_le L k.val ω ω' _ _
  have hi (s) (z : (Fin u.card ⊕ Fin q) → ℝ × ℝ) (a : ℝ × ℝ)
      (b : Fin u.card ⊕ Fin q → ℤ × ℤ) :
      P s (fun i => z i + a + referenceUV_imageDisplacement L (b i)) =
        referenceUV_liftSign b * P s z := by
    let e := (finCongr hu.symm).sumCongr (Equiv.refl (Fin q))
    change referenceUV_bilinearWordPhase L k.val ω ω' _
      (fun i => (z ∘ e) i + a + referenceUV_imageDisplacement L ((b ∘ e) i)) = _
    rw [referenceUV_bilinearWordPhase_add_images L hL]
    congr 1
    unfold referenceUV_liftSign
    exact Fintype.prod_equiv (finCongr hu.symm) _ _ (fun _ => rfl)
  have hpin (s) := referenceUV_bilinearSelectedLog_fullCell_eq_area_mul_pair L hL v hv χ
    s (.inr j) M h n (P s) (hp s) 1 (hb s) (hi s)
  have hterm (s) : Integrable
      (fun x => V x * ((A s).logDensity L hL M h n x * P s ((A s).positions x))) full := by
    have hD : Continuous ((A s).logDensity L hL M h n) := by
      rw [show (A s).logDensity L hL M h n = _ from
        funext ((A s).logDensity_eq_markedSum L hL M h n)]
      refine continuous_finsetSum _ fun S hS => continuous_finsetSum _ fun H _ => ?_
      exact referenceUV_bilinearSelectedCoefficient_markedContinuous L hL v χ s (.inr j) M h n S hS H
    have hpos : Continuous (A s).positions := continuous_pi (fun _ => continuous_apply _)
    unfold full
    rw [← Measure.restrict_pi_pi]
    exact ((bilinearPotential_continuous L v hv).mul (hD.mul ((hp s).comp hpos))).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have hscale : (L : ℂ)^4 * (monomialBasis d).coord u D =
      (L : ℂ)^2 * ∑ s, ∫ᵛ y, P s y ∂[ContinuousLinearMap.mul ℝ ℂ; (A s).anchoredLog L hL M h n (.inr j)] := by
    rw [hfull, ← integral_const_mul, Finset.mul_sum]
    calc
      _ = ∫ x, ∑ s, V x * ((A s).logDensity L hL M h n x * P s ((A s).positions x)) ∂full := by
        apply integral_congr_ae
        filter_upwards with x
        rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => congrArg (V x * ·) (he s x)
      _ = _ := by
        rw [integral_finsetSum _ (fun s _ => hterm s)]
        exact Finset.sum_congr rfl fun s _ => hpin s
  rw [show (L : ℂ)^4 = (L : ℂ)^2 * (L : ℂ)^2 by ring, mul_assoc] at hscale
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')) hscale).trans
    (pinnedWordPairings_cast hu L hL M h n v χ j ω ω' k.val)

end TiltedIsing.Impl.RG
