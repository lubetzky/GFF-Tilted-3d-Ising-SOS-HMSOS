-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeTelescope
public import TiltedIsing.Impl.Reference.RouteBMarkedTupleProbeMass
import TiltedIsing.Impl.Reference.PositionTorusTupleMass

/-! # Absolute cost of replacing the incoming words of a diagonal probe -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The signed difference of two positive-order native probe tuples has
a bound with one differenced incoming vertex. The geometric price is
common to the two families and to every choice of the changed vertex. -/
theorem routeB_torusMarkedTupleProbe_difference_le_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L →
      Real.pi / T L ≤ R →
      ∀ {r : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r →
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) → (∀ i, Even (f i)) →
      ∀ (keep : Fin 1 ≃ Σ i, Fin (src i))
        (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
        (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
        [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
        (d : Fin (r+1) → ℂ) (b₀ : ℂ) (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
      ∀ (w : ℤˣ) (amp : ℂ),
      let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
      let splice (i k : Fin (r+1)) := if k = i then U k - V k else if k < i then U k else V k
      let read (Y : Inputs) (K : NativePositionRetainedSubset f β) :=
        nativeOutgoingProbe D g w L (j+1)
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L (T L) amp
            K.colors (K.directions dirs)
            (K.coefficient (nativePositionShellGeometryT D g j L) root dirs keep Y d b₀))
      let price := 2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
        (packet7InitialRadius D / 2)⁻¹^2 * ‖amp‖⁻¹^2 / a^2
      (∑' K, ‖read U K - read V K‖ₑ) ≤ ENNReal.ofReal price * ‖b₀‖ₑ *
        ENNReal.ofReal θ^r * ∑ i, ∏ k, nativeJetMass (T L) κ A R R (dirs k)
          (d k ^ (f k/2) • splice i k) := by
  classical
  obtain ⟨θ, Γ, κ₁, hθ, hΓ, hκ₁, hProbe⟩ :=
    routeB_torusMarkedTupleProbe_enorm_le_of_inputMass P
  obtain ⟨_, Γ₂, κ₂, _, _, hκ₂, hTuple⟩ :=
    selectedPositionTorusConnectedTuple_engineeringMass_of_inputMass P
  refine ⟨θ, max Γ Γ₂, min κ₁ κ₂, hθ, hΓ.trans (le_max_left _ _), lt_min hκ₁ hκ₂, ?_⟩
  intro i g j D R T hz L hL _ _ κ hκ hcap hn hπ r f src β hr root dirs hDirs hEven
    keep U V _ _ d b₀ a A ha hReserve w amp Inputs splice read price
  have hPrice₁ : a + 4 * Real.sqrt Γ ≤ A := by
    have := Real.sqrt_le_sqrt (le_max_left Γ Γ₂)
    linarith
  have hPrice₂ : a + 4 * Real.sqrt Γ₂ ≤ A := by
    have := Real.sqrt_le_sqrt (le_max_right Γ Γ₂)
    linarith
  letI hSplice (l k : Fin (r+1)) : IsFiniteMeasure (splice l k).variation := by
    dsimp only [splice]
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  have hFinite (Y : Inputs) [∀ k, IsFiniteMeasure (Y k).variation] (K : NativePositionRetainedSubset f β) :
      IsFiniteMeasure (K.coefficient (nativePositionShellGeometryT D g j L) root dirs keep Y d b₀).variation :=
    ((hTuple i g j hz hL κ hκ (hcap.trans (min_le_right _ _)) β hr root dirs hDirs hEven
      keep d b₀ a A ha.le hPrice₂).1 Y).1 K
  have hDiff (K : NativePositionRetainedSubset f β) :
      read U K - read V K = ∑ l, read (splice l) K :=
    routeB_nativeOutgoingProbe_subset_sub_eq_vertexSum_of_finite D g w j hL K root dirs keep
      U V d b₀ amp (hFinite U K) (hFinite V K) (fun l => hFinite (splice l) K)
  have hEach (l : Fin (r+1)) :=
    hProbe i g j hz hL κ hκ (hcap.trans (min_le_left _ _)) hn hπ β hr root dirs hDirs hEven
      keep (splice l) d b₀ a A ha hPrice₁ w amp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑' K, ∑ l, ‖read (splice l) K‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro K
      rw [hDiff]
      exact enorm_sum_le _ _
    _ = ∑ l, ∑' K, ‖read (splice l) K‖ₑ := by
      exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ _ := Finset.sum_le_sum (fun l _ => hEach l)

end TiltedIsing.Impl.Reference.Packet7R1
