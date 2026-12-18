-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVWords
public import TiltedIsing.Impl.RG.DensityTransferUVJointEvaluatedLimit
public import TiltedIsing.Impl.RG.DensityTransferUVJointSelectedCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import all TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit

/-! # Receiving coordinates of the coupling-summed joint UV words -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The centered cut-off coordinate is read by the evaluated transfer
words at the same ordered source frequencies. -/
theorem nativeUVJointCentered_coord_tendsto_evaluatedTransferWords
    (w : Window) (g : ℂ) (ω : Fin 2 → ℤˣ) (n : Fin 2 → ℤ × ℤ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (U : (Fin u.card → Bool × Bool) → ℕ →
      VectorMeasure ((Fin u.card ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [∀ β r, IsFiniteMeasure (U β r).variation] :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let P := packet7C3Parameters w.D
    let z := g / (P.discriminant : ℂ)
    let A : ℂ := (c/2 : ℝ) * (w.L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2)
    let d : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let b : ℂ := ((w.L : ℂ)^2)⁻¹ * (P.Z : ℂ)⁻¹
    let J i := packet7C3WardSpatialProfile T {n i} (fun p => if p = n i then b else 0)
    let read N := (basis _).coord u
      (let mode := nativeUVJointDensityMode w.D g w.L N (ω 0) (ω 1) (n 0) (n 1)
       mode - algebraMap ℂ _ (scalarPart mode))
    ∀ hMass : ∀ β, (∑' r, (z^r • U β r).variation univ) ≠ ⊤,
    Tendsto read atTop (𝓝 (∑' r, (z^r * A^2) * 2 *
      ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c w.L T d u β J y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β r)])) →
    Tendsto read atTop (𝓝 ((A^2 * 2 * b^2) *
      ∑ β, (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) n
        (referenceUV_sumCoefficients (fun r => z^r • U β r) (hMass β))))) := by
  classical
  intro c T P z A d b J read hMass hRead
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  have hProfile (i : Fin 2) :
      J i = packet7C3WardSpatialProfile T {n i} (fun _ => b) := by
    funext x
    simp [J, packet7C3WardSpatialProfile]
  let term (β : Fin u.card → Bool × Bool) (r : ℕ) :=
    (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) n (z^r • U β r))
  let total (β : Fin u.card → Bool × Bool) :=
    (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) n
      (referenceUV_sumCoefficients (fun r => z^r • U β r) (hMass β)))
  have hSum β : HasSum (term β) (total β) := by
    let rows (r : ℕ) := z^r • U β r
    let μ := referenceUV_sumCoefficients rows (hMass β)
    haveI (r : ℕ) : IsFiniteMeasure (rows r).variation :=
      ⟨lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (hMass β)
        (ENNReal.le_tsum (f := fun r => (rows r).variation univ) r))⟩
    haveI : IsFiniteMeasure μ.variation := ⟨lt_top_iff_ne_top.mpr <|
      ne_top_of_le_ne_top (hMass β) <| by
        simpa only [Measure.sum_apply _ MeasurableSet.univ] using
          referenceUV_sumCoefficients_variation_le rows (hMass β) univ⟩
    apply finiteWindowTransferWord_coord_hasSum_of_setwise w β (fun _ => []) n rows μ
      (hMass β) _ u
    intro E _
    exact (referenceUV_measureSeries_summable rows (hMass β) E).of_norm.hasSum
  have hTotal : HasSum (fun r => (A^2 * 2 * b^2) * ∑ β, term β r)
      ((A^2 * 2 * b^2) * ∑ β, total β) :=
    (hasSum_sum fun β _ => hSum β).mul_left _
  convert hRead using 2
  rw [← hTotal.tsum_eq]
  apply tsum_congr
  intro r
  have hTest (β : Fin u.card → Bool × Bool) :
      (∫ᵛ y, packet7C3WardRetainedTest c w.L T d u β J y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β r)]) =
      b^2 * (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) n (U β r)) := by
    rw [funext hProfile]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      finiteWindowTransferUV_singletonPair_eq_word w u β n (fun _ => b) (U β r)
  simp only [hTest, term, finiteWindowTransferWord_coord_smul, ← Finset.mul_sum]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
