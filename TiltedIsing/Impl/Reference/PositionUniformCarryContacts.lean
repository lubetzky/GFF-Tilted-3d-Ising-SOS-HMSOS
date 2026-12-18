-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryCarrySeries
import TiltedIsing.Impl.Reference.PositionOrdinaryContactLimit
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! # Uniform signed carry contacts -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The carry contact series is uniform over the bounded outgoing divisor.
For each requested contact label the common field division factors out
of the signed series. -/
theorem nativePositionOrdinaryCarryContacts_sub_tendsto_of_boundedDivisor
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I)
    (U : NativePositionWords labels) [∀ i, IsFiniteMeasure (U 0 i).variation]
    (R κ A : ℝ) (hR : 0 < R) (hκ : 0 < κ) (hA : 0 < A)
    (T : ι → Ioi (0 : ℝ)) (hT : Tendsto (fun i => (T i).val) l atTop)
    (ζ : ι → ℂ) (hζ : ∀ i, ‖(ζ i)⁻¹‖ ≤ 2) (lab : NativePositionLocalLabel 0)
    (hMass : nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0) < ⊤) :
    Tendsto (fun i =>
      haveI : Fact (0 < (T i).val) := ⟨(T i).property⟩
      haveI : Fact (0 < R*(T i).val) := ⟨mul_pos hR (T i).property⟩
      (∑' a, nativePositionContactAmplitude (nativePositionCarryTrim labels a)
        (nativePositionTrimGeometryT (T i).val R hR) (labels.colors 0 a) (ζ i) (U 0 a) lab) -
      (∑' a, nativePositionContactAmplitude (nativePositionCarryTrim labels a)
        nativePositionTrimGeometryP (labels.colors 0 a) (ζ i) (U 0 a) lab))
      l (𝓝 0) := by
  let n := (nativePositionLocalWordLabels.degree 0 lab)/2
  have hFactor (G : NativePositionTrimGeometry) (z : ℂ) (a : I 0) :
      nativePositionContactAmplitude (nativePositionCarryTrim labels a) G
        (labels.colors 0 a) z (U 0 a) lab =
      z⁻¹ ^ n * nativePositionContactAmplitude (nativePositionCarryTrim labels a) G
        (labels.colors 0 a) 1 (U 0 a) lab := by
    by_cases h : labels.degree 0 a = nativePositionLocalWordLabels.degree 0 lab
    · rw [nativePositionContactAmplitude_eq_mul_undivided (ζ := z)]
      exact congrArg (fun v : ℂ => v * nativePositionContactAmplitude (nativePositionCarryTrim labels a)
        G (labels.colors 0 a) 1 (U 0 a) lab) (congrArg (fun f : ℕ => z⁻¹ ^ (f/2)) h)
    · simp only [nativePositionContactAmplitude, dite_eq_right h, mul_zero]
  let p (G : NativePositionTrimGeometry) := ∑' a,
    nativePositionContactAmplitude (nativePositionCarryTrim labels a) G
      (labels.colors 0 a) 1 (U 0 a) lab
  let G (i : ι) :=
    haveI : Fact (0 < (T i).val) := ⟨(T i).property⟩
    haveI : Fact (0 < R*(T i).val) := ⟨mul_pos hR (T i).property⟩
    nativePositionTrimGeometryT (T i).val R hR
  have h := nativePositionOrdinaryCarryContacts_tendsto labels U R κ A hR hκ hA T hT 1 lab hMass
  change Tendsto (fun i => p (G i)) l (𝓝 (p nativePositionTrimGeometryP)) at h
  have hp : Tendsto (fun i => p (G i) - p nativePositionTrimGeometryP) l (𝓝 0) := by
    simpa only [sub_self] using h.sub_const (p nativePositionTrimGeometryP)
  have hz : IsBoundedUnder (· ≤ ·) l (norm ∘ fun i => (ζ i)⁻¹ ^ n) :=
    isBoundedUnder_of_eventually_le (a := (2 : ℝ)^n) (Eventually.of_forall fun i => by
      simp only [Function.comp_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hζ i) _)
  refine (isBoundedUnder_le_mul_tendsto_zero hz hp).congr (fun i => ?_)
  change (ζ i)⁻¹ ^ n * (p (G i) - p nativePositionTrimGeometryP) =
    (∑' a, nativePositionContactAmplitude (nativePositionCarryTrim labels a) (G i)
      (labels.colors 0 a) (ζ i) (U 0 a) lab) -
    (∑' a, nativePositionContactAmplitude (nativePositionCarryTrim labels a) nativePositionTrimGeometryP
      (labels.colors 0 a) (ζ i) (U 0 a) lab)
  simp only [hFactor (G i) (ζ i), hFactor nativePositionTrimGeometryP (ζ i), tsum_mul_left, p, mul_sub]

end TiltedIsing.Impl.Reference.Packet7R1
