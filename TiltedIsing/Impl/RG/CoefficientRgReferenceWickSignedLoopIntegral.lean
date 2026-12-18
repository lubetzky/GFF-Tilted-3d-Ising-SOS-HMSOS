-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickSchwartzRouting
public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceWickSampling
import all TiltedIsing.Impl.RG.CriticalFlowReferenceGraphSampling
import TiltedIsing.Impl.RG.CoefficientRgReferenceSamplingMargin
import Mathlib.Tactic

/-! # Signed routed integral of a normalized reference Wick matching -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG

/-- At fixed internal displacements and jet labels, the signed matching
from the actual complex normalized reference shell has the routed
spectral integral. The two internal leg multipliers, the external
center character and the determinant sign are all retained. Each
tree spectrum is periodized until the original vertex constraints
exclude its reciprocal shifts (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgComplexReferenceMatching_tsum_eq_loopIntegral
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (black white : Fin q → JetMultiIndex) (b c : Fin q → Fin 2 → ℤ)
    (a : Fin r → ReferenceSamplingPlane) (weight : ℂ)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let D' := referenceLatticeOriented D
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let line e := coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1)) none j
      (referenceLatticeOrientedFlavor D (w e)) (black (σ e)) (white e) hz
    let f e := (line e).propagator.spectrum (D'.cutoffConvention hdet)
    let offset e := b (σ e) - c e
    (∑' x : {x : Fin r → (Fin 2 → ℤ) // x root = 0},
      let ξ : Fin (q + q) → JetLeg × (ℤ × ℤ) :=
        Fin.append
          (fun i => ((jetBlackLabel (w (σ.symm i)), black i),
            (x.val (A.blackVertex i) 0 + b i 0, x.val (A.blackVertex i) 1 + b i 1)))
          (fun i => ((jetWhiteLabel (w i), white i),
            (x.val (A.whiteVertex i) 0 + c i 0, x.val (A.whiteVertex i) 1 + c i 1)))
      Complex.exp (∑ u, referenceLatticeFourierPairing (a u) (x.val u)) *
        (weight * gaussianMomentCoefficient (jetKernelOneStepCovariance
          (sourceRGShellPairing D (criticalComplexShells D z true j)).value ξ) σ)) =
      (weight * (Equiv.Perm.sign σ : ℤ)) *
        ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          (∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
            Complex.exp (referenceLatticeFourierPairing (k e) (offset e.val)) * f e.val (k e)) *
          ∏ v : {v : Fin r // v ≠ G.root},
            let e := G.parentLine v
            let p := G.routeMomenta a k e
            Complex.exp (referenceLatticeFourierPairing p (offset e)) *
              referencePeriodizedTorus (fun t => f e (WithLp.toLp 2 t)) (fun i => (p i : UnitAddCircle)) := by
  intro G D' hdet line f offset
  let C := D'.cutoffConvention hdet
  have hcut := (referenceAdapted_noAliasCondition C
    (coefficientRgReferenceSamplingMargin_of_adaptedCutoff D' hdet)).2
  have hR : referencePhysicalSupportRadius C / (2 * Real.pi) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    have hpi := Real.pi_pos
    linarith
  have hsupport (e : Fin q) (x : Fin 2 → ℝ) (hx : ∃ i, 1 ≤ |x i|) :
      f e (WithLp.toLp 2 x) = 0 := by
    obtain ⟨i, hi⟩ := hx
    by_contra hn
    have hb : ‖(WithLp.toLp 2 x : ReferenceSamplingPlane)‖ ≤
        referencePhysicalSupportRadius C / (2 * Real.pi) := by
      have h := (line e).propagator.spectrum_support C hn
      simpa only [Metric.mem_closedBall, dist_zero_right] using h
    have hs : |x i| ≤ ‖(WithLp.toLp 2 x : ReferenceSamplingPlane)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 x) i
    exact (not_lt_of_ge ((hi.trans hs).trans hb)) hR
  have hrow (e : Fin q) (y : Fin 2 → ℤ) :
      𝓕 (f e) (referenceLatticePoint y) =
        jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (criticalComplexShells D z true j v))
          (black (σ e)) (white e) (w e) (y 0, y 1) := by
    have h := coefficientRgComplexReferenceWickGraphLine_oriented_amplitude_lattice D z
      (some (0 : Fin 1)) none j (w e) (black (σ e)) (white e) hz (fun _ => y)
    change 𝓕 (f e) (referenceLatticePoint y - 0) =
      jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (criticalComplexShells D z true j v))
        (black (σ e)) (white e) (w e) ((y 0, y 1) - 0) at h
    simpa only [sub_zero] using h
  have hroute := G.centerSum_eq_SchwartzLoopIntegral a offset f hsupport
  refine Eq.trans ?_ (Eq.trans (congrArg ((weight * (Equiv.Perm.sign σ : ℤ)) * ·) hroute) ?_)
  swap
  · congr!
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  simp only [gaussianMomentCoefficient]
  rw [← mul_assoc weight,
    mul_left_comm (Complex.exp (∑ u, referenceLatticeFourierPairing (a u) (x.val u)))]
  apply congrArg (fun v : ℂ => (weight * (Equiv.Perm.sign σ : ℤ)) *
    (Complex.exp (∑ u, referenceLatticeFourierPairing (a u) (x.val u)) * v))
  apply Finset.prod_congr rfl
  intro e _
  rw [hrow]
  simp only [jetKernelOneStepCovariance, Fin.append_left, Fin.append_right,
    Equiv.symm_apply_apply, sourceRGShellPairing, jetKernelOneStepShellPairingData]
  have hpos (i : Fin 2) :
      (x.val (G.source e) - x.val (G.target e) + offset e) i =
        (x.val (A.blackVertex (σ e)) i + b (σ e) i) -
        (x.val (A.whiteVertex e) i + c e i) := by
    simp only [Pi.add_apply, Pi.sub_apply, offset, G, diracWickConnectedIncidence, Function.comp_apply]
    abel
  rw [hpos, hpos]
  generalize w e = v
  fin_cases v <;> norm_num [jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel,
    infraredLabelFlavor]

end TiltedIsing.Impl.RG
