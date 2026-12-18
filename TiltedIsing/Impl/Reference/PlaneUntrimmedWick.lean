-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneWickSum
public import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import Mathlib.Tactic

/-! # The untrimmed ordinary plane Wick rows -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The weighted spatial moments supply the history integrability used by the signed
Wick sum. The bound applies to every retained subset and every order. -/
theorem planeHintAt_of_spatialMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Type*} (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
        (dirs : ∀ l, Fin (deg l) → List (Fin 2))
        (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [∀ l, IsFiniteMeasure (U l).variation],
      (∀ l, 0 < deg l) →
      (∀ l k, (dirs l k).length ≤ 2) →
      (∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x)
        ∂(U l).variation) < ⊤) →
      ∀ m r (root : Fin (r + 1)) (factor : ℂ),
        PlaneHintAt P i j deg col dirs U g m r root factor := by
  obtain ⟨κ₀, hκ₀, hHistory⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j hz κ hκ hcap I deg col dirs U hfin hdeg hdirs hmass m r root factor
  intro l _ K _
  letI (v : Fin (r + 1)) : IsFiniteMeasure (U (l v)).variation := hfin (l v)
  exact hHistory i g j hz κ hκ hcap K root (fun v => dirs (l v))
    (fun v => hdirs (l v)) (fun v => ⟨.inl ⟨0, hdeg (l v)⟩⟩)
    (fun v => U (l v)) factor (fun v => hmass (l v))

/-- The ordinary untrimmed subset coefficient is the signed plane history sum with the
reciprocal logarithm factorial. -/
theorem nativePositionOrdinaryCoefficient_eq_historyRowSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r : ℕ}
    {f : Fin (r + 1) → ℕ} {col : ∀ v, Fin (f v) → Bool × Bool}
    (K : NativePositionRetainedSubset f col)
    (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource r) U
        (fun _ => 1) ((r + 1 : ℕ) : ℂ)⁻¹ =
      ((Nat.factorial (r + 1) : ℂ)⁻¹) •
        planeHistoryRowSum D g j K.occurrences K.pick 0
          (fun k => (col (K.pick (.inl k)).1 (K.pick (.inl k)).2).1)
          (fun k => (col (K.pick (.inr (.inl k))).1 (K.pick (.inr (.inl k))).2).1)
          dirs (noSource r) (.inl ⟨0, K.degree_pos⟩) U 1 := by
  classical
  have hfactor : ((r + 1 : ℕ) : ℂ)⁻¹ * (r.factorial : ℂ)⁻¹ =
      (Nat.factorial (r + 1) : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm]
  simp only [NativePositionRetainedSubset.coefficient, planeHistoryRowSum, one_pow,
    Finset.prod_const_one, mul_one, hfactor, Finset.smul_sum]
  congr 1
  funext H
  exact nativePositionPlacedHistoryRow_factor ..

end TiltedIsing.Impl.Reference.Packet7R1
