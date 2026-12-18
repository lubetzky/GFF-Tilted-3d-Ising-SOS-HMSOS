-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeDifference
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import TiltedIsing.Impl.Reference.PositionShellFinite
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries

/-! # Summed replacement bound for positive native diagonal orders -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The positive-order untrimmed native diagonal has an absolute
difference bound governed by the incoming ordinary and marked
sector masses and their weighted variations. -/
theorem routeB_torusMarkedProbeOrders_difference_le_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := packet7InitialRadius D / 2 * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → ∀ [Fact (0 < T L)] [Fact (0 < R*T L)]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L → Real.pi / T L ≤ R →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (U V : NativePositionWords labels)
        [∀ m l, IsFiniteMeasure (U m l).variation] [∀ m l, IsFiniteMeasure (V m l).variation]
        (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
      ∀ (w : ℤˣ) (amp : ℂ),
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let price (m : Fin 2) (l : I m)
          (μ : VectorMeasure ((Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass (T L) κ A R R (labels.directions m l) (d m^(labels.degree m l/2) • μ)
      let M (m : Fin 2) (l : I m) := price m l (U m l) + price m l (V m l)
      let Δ (m : Fin 2) (l : I m) := price m l (U m l - V m l)
      let read (Y : NativePositionWords labels) (n : ℕ) (p : NativePositionShellTuple I 1 (n+1))
          (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
            (fun k => labels.colors _ (p k))) :=
        let dirs := fun k => labels.directions _ (p k)
        nativeOutgoingProbe D g w L (j+1)
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L (T L) amp
            K.colors (K.directions dirs)
            (K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs
              (nativePositionTupleSource (m := 1) (r := n+1)) (fun k => Y _ (p k))
              (fun k => d (nativePositionTupleSector 1 k)) 1))
      let B := ENNReal.ofReal (2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
        (packet7InitialRadius D / 2)⁻¹^2 * ‖amp‖⁻¹^2 / a^2)
      ENNReal.ofReal θ * (∑' l, M 0 l) ≤ 1/2 →
      (∑' n, ∑' p, ∑' K, ‖read U n p K - read V n p K‖ₑ) ≤
        B * (32 * ENNReal.ofReal θ * (∑' l, M 1 l) * (∑' l, Δ 0 l) +
          8 * ENNReal.ofReal θ * (∑' l, M 0 l) * (∑' l, Δ 1 l)) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hBound⟩ :=
    routeB_torusMarkedTupleProbe_difference_le_of_inputMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ κ hκ hκcap hn hπ I labels hDirs U V _ _ a A ha hReserve
    w amp d price M Δ read B hsmall
  let term (n : ℕ) (p : NativePositionShellTuple I 1 (n+1)) :=
    ∑' K, ‖read U n p K - read V n p K‖ₑ
  have hTuple (n : ℕ) (p : NativePositionShellTuple I 1 (n+1)) :
      term n p ≤ B * ENNReal.ofReal θ^(n+1) *
        ∑ l, ∏ k, if k = l then Δ _ (p k) else M _ (p k) := by
    let src (k : Fin (n+2)) := (nativePositionTupleSector (1 : Fin 2) k).val
    let keep : Fin 1 ≃ Σ k, Fin (src k) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective (1 : Fin 2) (n+1))
    have h := hBound i g j hz hL κ hκ hκcap hn hπ (fun k => labels.colors _ (p k))
      (Nat.succ_pos n) 0 (fun k => labels.directions _ (p k)) (fun k l => hDirs _ _ l)
      (fun k => labels.even _ (p k)) keep (fun k => U _ (p k)) (fun k => V _ (p k))
      (fun k => d (nativePositionTupleSector 1 k)) 1 a A ha hReserve w amp
    simp only [enorm_one, mul_one] at h
    refine h.trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun l _ => ?_))
    exact prod_mixedPrice_le (fun k => price _ (p k)) (fun k => U _ (p k)) (fun k => V _ (p k)) l
  let diff n (h : I 1) (p : Fin (n+1) → I 0) :=
    term n (nativePositionRootedTuple h p)
  have hRoot (n : ℕ) (h : I 1) (p : Fin (n+1) → I 0) :
      diff n h p ≤
        4 * (B * M 1 h) * ENNReal.ofReal θ^(n+1) *
          (∑ l : Fin (n+1), ∏ k, if k = l then Δ 0 (p k) else M 0 (p k)) +
        4 * (B * Δ 1 h) * ENNReal.ofReal θ^(n+1) * ∏ k, M 0 (p k) := by
    have hTupleBound := hTuple n (nativePositionRootedTuple h p)
    have hSplit :
        (∑ l : Fin (n+2), ∏ k : Fin (n+2), if k = l then
          Δ _ (nativePositionRootedTuple (m := 1) h p k) else
          M _ (nativePositionRootedTuple (m := 1) h p k)) =
        M 1 h * (∑ l : Fin (n+1), ∏ k, if k = l then Δ 0 (p k) else M 0 (p k)) +
          Δ 1 h * ∏ k, M 0 (p k) := by
      rw [← nativeSquareRooted_telescope_split]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.prod_congr rfl
      intro k _
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩ <;> rfl
    rw [hSplit, mul_add] at hTupleBound
    apply hTupleBound.trans
    apply add_le_add
    · calc
        _ = (B * M 1 h) * ENNReal.ofReal θ^(n+1) *
          (∑ l : Fin (n+1), ∏ k, if k = l then Δ 0 (p k) else M 0 (p k)) := by ac_rfl
        _ ≤ 4 * ((B * M 1 h) * ENNReal.ofReal θ^(n+1) *
          (∑ l : Fin (n+1), ∏ k, if k = l then Δ 0 (p k) else M 0 (p k))) :=
          le_mul_of_one_le_left' (by norm_num)
        _ = _ := by ac_rfl
    · calc
        _ = (B * Δ 1 h) * ENNReal.ofReal θ^(n+1) * ∏ k, M 0 (p k) := by ac_rfl
        _ ≤ 4 * ((B * Δ 1 h) * ENNReal.ofReal θ^(n+1) * ∏ k, M 0 (p k)) :=
          le_mul_of_one_le_left' (by norm_num)
        _ = _ := by ac_rfl
  have hTotal := (nativeSquareRootedConnected_mass_le_of_tupleRows (M 0) (Δ 0) (M 1) (Δ 1)
    (ENNReal.ofReal θ) B hsmall (fun _ _ _ => 0) diff (fun _ _ _ => zero_le) hRoot).2
  have hSum (n : ℕ) : (∑' p : NativePositionShellTuple I 1 (n+1), term n p) =
      ∑' h, ∑' p, diff n h p := by
    rw [← (nativePositionRootedTupleEquiv (I := I) 1 (n+1)).tsum_eq, ENNReal.tsum_prod']
    rfl
  simpa only [← hSum, term] using hTotal

end TiltedIsing.Impl.Reference.Packet7R1
