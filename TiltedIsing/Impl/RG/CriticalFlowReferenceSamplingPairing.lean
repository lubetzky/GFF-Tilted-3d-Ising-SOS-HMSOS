-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationSampling
public import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-! # Position-space identification of the sampled reference pairing

The continuum line in cycles-per-unit coordinates equals the actual
lattice Wick pairing at lattice positions. The measure change cancels
the inverse-transform factor and the endpoint jets carry their original
black and white signs.
-/

public section
open MeasureTheory
open scoped FourierTransform RealInnerProductSpace
namespace TiltedIsing.Impl.RG

private theorem referencePairCoordinates_complex_repr (q : ℂ) :
    referencePairCoordinates (Complex.orthonormalBasisOneI.repr q) = (q.re, q.im) := by
  exact congrArg (fun a : Fin 2 → ℝ => (a 0, a 1)) (Complex.orthonormalBasisOneI_repr_apply q)

private theorem complex_repr_jetShellSite (x : ℤ × ℤ) :
    Complex.orthonormalBasisOneI.repr (jetShellSite x) =
      referenceLatticePoint ![x.1, x.2] := by
  apply WithLp.ofLp_injective
  rw [Complex.orthonormalBasisOneI_repr_apply]
  funext i
  fin_cases i <;> rfl

/-- The Lebesgue normalization in the actual lattice Wick line is the
Jacobian of the change from radian to cycles-per-unit momentum.
Both endpoint jet factors are preserved by this change of variables. -/
theorem jetShellMultiplierJets_eq_reference_fourierInv
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (w : Fin 2) (m m' : JetMultiIndex) (x : ℤ × ℤ) :
    jetShellMultiplierJets (fun ω => jetShellInverseDensity 1 (g ω)) m m' w x =
      𝓕⁻ (fun p : ReferenceSamplingPlane =>
        let q := referencePairCoordinates ((2 * Real.pi) • p)
        jetLegMultiplier (jetBlackLabel w) m q *
          jetLegMultiplier (jetWhiteLabel w) m' q * g w q)
        (referenceLatticePoint ![x.1, x.2]) := by
  let F (q : ℂ) := jetShellPhase (jetBlackLabel w) q (jetShellSite x) *
    (jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
      jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * g w (q.re, q.im))
  let e := Complex.orthonormalBasisOneI.repr
  have hs : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hleft : jetShellMultiplierJets (fun ω => jetShellInverseDensity 1 (g ω)) m m' w x =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * ∫ y, F y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [F, jetShellMultiplierJets, jetShellInverseDensity, one_mul]
    ring
  rw [hleft, Real.fourierInv_eq']
  have hmeasure := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun p : ReferenceSamplingPlane =>
      Complex.exp ((↑(2 * Real.pi * ⟪p, referenceLatticePoint ![x.1, x.2]⟫) * Complex.I)) •
        (let q := referencePairCoordinates ((2 * Real.pi) • p)
         jetLegMultiplier (jetBlackLabel w) m q *
           jetLegMultiplier (jetWhiteLabel w) m' q * g w q))
  rw [← hmeasure]
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) F (2 * Real.pi) (hR := hs)
  rw [Complex.finrank_real_complex] at hscale
  rw [← Complex.ofReal_inv, ← Complex.real_smul, ← hscale]
  apply integral_congr_ae
  filter_upwards with y
  have hq : referencePairCoordinates ((2 * Real.pi) • e y) =
      (((2 * Real.pi) • y : ℂ).re, ((2 * Real.pi) • y : ℂ).im) := by
    rw [← map_smul e, referencePairCoordinates_complex_repr]
  have hinner : ⟪e y, referenceLatticePoint ![x.1, x.2]⟫ = ⟪y, jetShellSite x⟫ := by
    rw [← complex_repr_jetShellSite]
    exact e.inner_map_map y (jetShellSite x)
  have hb : jetLabelSign (jetBlackLabel w) = 1 := by
    simp [jetLabelSign, jetBlackLabel]
  simp only [F, jetShellPhase, hb, real_inner_smul_left, one_mul, hq, hinner,
    smul_eq_mul]
  congr 1
  rw [mul_comm]

/-- This is the position-space dictionary for a line of the actual
causal reference recursion, including shell zero and both jets. -/
theorem criticalReference_latticePairing_eq_samplingFactor
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz₀ : z 0 = 0) (hz : ∀ k, |z k| < 1)
    (w : Fin 2) (k : ℕ) (m m' : JetMultiIndex) (x : ℤ × ℤ) :
    let d := criticalHalfCutoff D
    let g := criticalCausalShells d (criticalMatchingShell d (adaptedInfraredCutoff D 0) true)
      z (criticalCumulativeNormalization z) true k
    let C := D.cutoffConvention hdet
    jetShellMultiplierJets (fun ω => jetShellInverseDensity 1 (g ω)) m m' w x =
      𝓕⁻ (fun p : ReferenceSamplingPlane =>
        let q := referencePairCoordinates ((2 * Real.pi) • p)
        jetLegMultiplier (jetBlackLabel w) m q *
          jetLegMultiplier (jetWhiteLabel w) m' q *
          (criticalReferenceSamplingFactor D hdet z hz w k).spectrum C p)
        (referenceLatticePoint ![x.1, x.2]) := by
  intro d g C
  rw [jetShellMultiplierJets_eq_reference_fourierInv]
  apply congrArg (fun f : ReferenceSamplingPlane → ℂ => 𝓕⁻ f (referenceLatticePoint ![x.1, x.2]))
  funext p
  dsimp only
  rw [show (criticalReferenceSamplingFactor D hdet z hz w k).spectrum C p =
    (criticalReferenceSamplingFactor D hdet z hz w k).multiplier C p from rfl,
    criticalReferenceSamplingFactor_multiplier D hdet z hz₀ hz]

end TiltedIsing.Impl.RG
