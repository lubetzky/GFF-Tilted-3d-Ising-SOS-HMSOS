-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceEndpoint
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
public import TiltedIsing.Impl.RG.ChiralityDictionary
public import TiltedIsing.Impl.Reference.PlaneLineSpectrum
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickCenterCharge
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import TiltedIsing.Impl.RG.ReferencePlanarEndpointSupport
import Mathlib.Tactic

/-! # All-order plane UV seed for the prepared Route B comparison -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The plane seed in every field-bearing sector, using the pinned UV
coefficients and the ordered-source normalization.
The chirality sum weights every source slot separately. -/
@[expose] noncomputable def packet9RouteBReferencePlaneSeed
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f n hf χ α r).variation Set.univ) ≠ ⊤) :
    SelectedPlaneWords := by
  classical
  exact fun f n β col =>
    if hf : 2 ≤ f then
      if Even f ∧ ∀ l, (β l).2 = JetMultiIndex.zero then
        ∑ χ : Fin n → Bool,
          ((n.factorial : ℂ) * ∏ l, packet9ChiralityTransport D c (col l) (χ l) /
            ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if χ l then 1 else -1))) •
          routeBReferenceUVMeasure D g V f n hf χ (fun l => (β l).1) (hfin _ _ _ _ _)
      else 0
    else 0

/-- On even, positive field degree, the all-order seed satisfies the
 initial formula at every source length, including the empty word. -/
theorem packet9RouteBReferencePlaneSeed_apply
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) {f n : ℕ} (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3) :
    packet9RouteBReferencePlaneSeed D g c V hfin f n β col =
      if ∀ l, (β l).2 = JetMultiIndex.zero then
        ∑ χ : Fin n → Bool,
          ((n.factorial : ℂ) * ∏ l, packet9ChiralityTransport D c (col l) (χ l) /
            ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if χ l then 1 else -1))) •
          routeBReferenceUVMeasure D g V f n hf χ (fun l => (β l).1) (hfin _ _ _ _ _)
      else 0 := by
  classical
  simp [packet9RouteBReferencePlaneSeed, hf, he]

/-- Summing the finitely many UV chirality assignments preserves
finite variation at every ordered source length. -/
theorem packet9RouteBReferencePlaneSeed_finite
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (f n : ℕ) (β : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3) :
    IsFiniteMeasure (packet9RouteBReferencePlaneSeed D g c V hfin f n β col).variation := by
  classical
  by_cases hf : 2 ≤ f
  · by_cases hβ : Even f ∧ ∀ l, (β l).2 = JetMultiIndex.zero
    · simp only [packet9RouteBReferencePlaneSeed, dite_eq_left hf, ite_eq_left hβ]
      let W (χ : Fin n → Bool) :=
        ((n.factorial : ℂ) * ∏ l, packet9ChiralityTransport D c (col l) (χ l) /
          ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if χ l then 1 else -1))) •
        routeBReferenceUVMeasure D g V f n hf χ (fun l => (β l).1) (hfin _ _ _ _ _)
      change IsFiniteMeasure (∑ χ, W χ).variation
      have hW (χ) : IsFiniteMeasure (W χ).variation := by
        have : IsFiniteMeasure (routeBReferenceUVMeasure D g V f n hf χ
            (fun l => (β l).1) (hfin _ _ _ _ _)).variation :=
          referencePlanar_endpointSeries_finite _ (hfin _ _ _ _ _)
        dsimp only [W]
        rw [VectorMeasure.variation_smul]
        infer_instance
      have : IsFiniteMeasure (∑ χ, (W χ).variation) := by
        constructor
        rw [Measure.finsetSum_apply]
        exact ENNReal.sum_lt_top.mpr fun χ _ => (hW χ).measure_univ_lt_top
      exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ W)
    · simp only [packet9RouteBReferencePlaneSeed, dite_eq_left hf, ite_eq_right hβ,
        VectorMeasure.variation_zero]
      infer_instance
  · simp only [packet9RouteBReferencePlaneSeed, dite_eq_right hf, VectorMeasure.variation_zero]
    infer_instance

/-- The adapted-chart phase on a pushed-forward plane slot equals the
angular phase used by the sampled UV seed. -/
theorem packet9RouteBReferenceSeed_centerPhase (D : AdaptedInfraredCutoffData)
    (q x : ℝ × ℝ) :
    Complex.exp (planeLinePairing (packet7C3Parameters D) (packet7C3PositionScale_pos D)
      (referenceWickCenterMomentum q) x) =
    o4WardSamplingPhase
      ((packet7InitialRadius D / 2)⁻¹ • (packet7C3Parameters D).chartInv q) x := by
  rw [planeLinePairing_eq, planeSpectrumEquiv_apply, referenceWickAngularMomentum_center]
  unfold o4WardSamplingPhase
  congr 2
  simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
