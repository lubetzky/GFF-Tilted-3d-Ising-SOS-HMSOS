-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceProfileLatticeFourier
import all TiltedIsing.Impl.RG.RouteBReferenceProfileFourier
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickInternalIntegral

/-! # Interchange of the neutral profile integral and relative positions -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap InnerProductSpace
open TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Absolute mass of a relative-position row suffices to put its signed
sum inside the neutral profile integral. This applies to the lattice
tests after summing their common anchor. -/
theorem packet9RouteB_latticeProfile_relative_hasSum_neutralFourier
    {I : Type*} [Countable I] {n : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ}
    {a : Fin (n+1) → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (hSmall : ((n+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi)
    (c : Fin (n+1) → Fin 3) (d : I → Fin (n+1) → ℤ × ℤ)
    (w : I → ℂ) (hw : Summable fun i => ‖w i‖) :
    let J (i : Fin (n+1)) :=
      packet9TransportedSourceR (fun r _ => if r = c i then 1 else 0) (a i) k true
    let F (i : Fin (n+1)) := (𝓕⁻ (J i) : 𝓢(ReferenceSamplingPlane, ℂ))
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    let place (x : ℤ × ℤ) := (finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord x)
    HasSum (fun i : I => w i *
        (∑' z : ℤ × ℤ, ∏ l, packet9LatticeProfiles a k l (z + d i l, c l)))
      (∫ p : Fin n → ReferenceSamplingPlane, (∏ l, F l (η p l)) *
        ∑' i, w i * ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l) (place (d i l)))) := by
  intro J F η place
  let P := ReferenceSamplingPlane
  let spec (p : Fin n → P) := ∏ l, F l (η p l)
  let phase (i : I) (p : Fin n → P) :=
    ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l) (place (d i l)))
  let row (i : I) (p : Fin n → P) := spec p * (w i * phase i p)
  have hspec : Integrable spec := by
    simpa only [spec, Fin.prod_univ_succ, η, Fin.cons_zero, Fin.cons_succ] using
      spectralWeight_integrable (F 0) (fun l => F l.succ)
  have hη (l : Fin (n+1)) : Continuous (fun p : Fin n → P => η p l) := by
    refine Fin.cases ?_ (fun i => continuous_apply i) l
    exact (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).neg
  have hphase (i : I) : Continuous (phase i) := by
    refine continuous_finsetProd _ fun l _ => ?_
    apply Complex.continuous_exp.comp
    have h : Continuous (fun p : P =>
        referenceLatticeFourierPairing p (place (d i l))) := by
      change Continuous (fun p : P =>
        ((-2 * Real.pi * ⟪p, referenceLatticePoint (place (d i l))⟫_ℝ : ℝ) : ℂ) * Complex.I)
      fun_prop
    exact h.comp (hη l)
  have hnorm (i : I) (p : Fin n → P) : ‖row i p‖ = ‖w i‖ * ‖spec p‖ := by
    simp [row, phase, mul_comm]
  have hrow (i : I) : Integrable (row i) := by
    refine ((hspec.norm).const_mul ‖w i‖).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact hspec.aestronglyMeasurable.mul ((hphase i).const_mul (w i)).aestronglyMeasurable
    · exact (hnorm i p).le
  have hsumNorm : Summable (fun i => ∫ p, ‖row i p‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact hw.mul_right _
  have hIntegral (i : I) :
      (∫ p, row i p) = w i *
        (∑' z : ℤ × ℤ, ∏ l, packet9LatticeProfiles a k l (z + d i l, c l)) := by
    have hAnchor := (packet9RouteB_latticeProfile_anchor_hasSum_neutralFourier
      ha k hSmall c (d i)).tsum_eq
    change (∑' z : ℤ × ℤ, ∏ l, packet9LatticeProfiles a k l (z + d i l, c l)) =
      ∫ p, spec p * phase i p at hAnchor
    rw [hAnchor, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by unfold row; ring)
  have hValue : (∫ p, spec p * ∑' i, w i * phase i p) = ∫ p, ∑' i, row i p := by
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => tsum_mul_left.symm)
  change HasSum _ (∫ p, spec p * ∑' i, w i * phase i p)
  rw [hValue]
  exact (hasSum_integral_of_summable_integral_norm hrow hsumNorm).congr_fun (fun i => (hIntegral i).symm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
