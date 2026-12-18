-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedHistoryFourier
public import TiltedIsing.Impl.Reference.PlanePrescribedHistoryMass
public import TiltedIsing.Impl.Reference.PlaneUntrimmedWick

/-! # Integrability of the signed ordinary history densities -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- Finite incoming Steiner mass supplies integrability for the
signed Fourier read at the prescribed ratio. -/
theorem selectedPositionPlaneHistoryAtRatio_integrable
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r : ℕ} {f : Fin (r+1) → ℕ} {col : ∀ v, Fin (f v) → Bool × Bool}
        (K : NativePositionRetainedSubset f col)
        (dirs : ∀ v, Fin (f v) → List (Fin 2)), (∀ v l, (dirs v l).length ≤ 2) →
        (∀ v, 0 < f v) →
        ∀ (root : Fin (r+1))
          (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ v, IsFiniteMeasure (U v).variation] (factor : ℂ),
          (∀ v, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U v).variation) < ⊤) →
          ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
          Integrable (fun p : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
            1 * (factor * planeHistoryDensityAtRatio D z j K.occurrences K.pick
              (fun a => (col (K.pick (.inl a)).1 (K.pick (.inl a)).2).1)
              (fun a => (col (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1)
              dirs H.1.val H.2.val (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
            ((referenceUV_coefficientProduct U).variation.prod
              (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))) := by
  obtain ⟨κ₀, hκ₀, h⟩ := selectedPositionPlanePlacedHistoryAtRatio_weightedCoefficient P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j z D R hg hz κ hκ hcap r f col K dirs hdirs hdeg root U _ factor hmass H
  have hInt := (h i g j z hg hz κ hκ hcap K.occurrences K.pick
    (funext K.pick_black_vertex).symm (funext K.pick_white_vertex).symm H root
    (fun a => (col (K.pick (.inl a)).1 (K.pick (.inl a)).2).1)
    (fun a => (col (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1)
    dirs hdirs (fun v => ⟨.inl ⟨0, hdeg v⟩⟩) (noSource r)
    (.inl ⟨0, K.degree_pos⟩) U factor hmass).2.1
  rw [volume_pi] at hInt
  refine hInt.congr (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [one_mul]
  rfl

/-- The ordinary untrimmed subset coefficient is the signed plane history sum with the
reciprocal logarithm factorial. -/
theorem nativePositionOrdinaryCoefficient_eq_historyRowSum_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {r : ℕ}
    {f : Fin (r + 1) → ℕ} {col : ∀ v, Fin (f v) → Bool × Bool}
    (K : NativePositionRetainedSubset f col)
    (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 dirs (noSource r) U
        (fun _ => 1) ((r + 1 : ℕ) : ℂ)⁻¹ =
      ((Nat.factorial (r + 1) : ℂ)⁻¹) •
        planeHistoryRowSumAtRatio D z j K.occurrences K.pick 0
          (fun k => (col (K.pick (.inl k)).1 (K.pick (.inl k)).2).1)
          (fun k => (col (K.pick (.inr (.inl k))).1 (K.pick (.inr (.inl k))).2).1)
          dirs (noSource r) (.inl ⟨0, K.degree_pos⟩) U 1 := by
  classical
  have hfactor : ((r + 1 : ℕ) : ℂ)⁻¹ * (r.factorial : ℂ)⁻¹ =
      (Nat.factorial (r + 1) : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm]
  simp only [NativePositionRetainedSubset.coefficient, planeHistoryRowSumAtRatio, one_pow,
    Finset.prod_const_one, mul_one, hfactor, Finset.smul_sum]
  congr 1
  funext H
  exact nativePositionPlacedHistoryRow_factor ..

end TiltedIsing.Impl.Reference.Packet7R1
