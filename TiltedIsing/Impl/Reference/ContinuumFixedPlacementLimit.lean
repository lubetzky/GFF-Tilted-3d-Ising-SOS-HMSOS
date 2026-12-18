-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingPositionCovariance
public import TiltedIsing.Impl.Reference.ContinuumHistoryDisplacement
public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # The finite-period limit of one signed receiving placement -/

public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite receiving covariance on the original ordered occurrences
of a history. The BBF convention uses the minus sign of the contraction
with the plus occurrence first. -/
@[expose] noncomputable def nativeReceivingPlacementCovariance
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) {q : ℕ}
    (b w : Fin q → ℤˣ × (ℝ × ℝ)) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i k => -(if (b i).1 = (w k).1 then
    (packet7C3Parameters D).positionPropagator (packet7InitialRadius D) L j
      (nativeStepRatio D g j) (b i).1 ((b i).2 - (w k).2) else 0)

/-- Each matrix entry is the signed pairing of the corresponding actual
finite fields. All torus-area factors are those of the native Wick map. -/
theorem nativeReceivingPlacementCovariance_apply
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L) {q : ℕ}
    (b w : Fin q → ℤˣ × (ℝ × ℝ)) (i k : Fin q) :
    let c := packet7InitialRadius D
    nativeReceivingPlacementCovariance D g j L b w i k =
      -scalarPart (partialWick (nativeReceivingCovariance D g L j)
        (receivingIntegratedPositionField c L false (w k).1 (w k).2 *
          receivingIntegratedPositionField c L true (b i).1 (b i).2)) := by
  intro c
  rw [scalarPart_nativeReceiving_positionPair D g hL]
  simp only [nativeReceivingPlacementCovariance, Matrix.of_apply]
  by_cases h : (b i).1 = (w k).1
  · simp [h]
  · simp [h, Ne.symm h]

/-- At fixed depth every signed BBF placement converges to the placement
using the planar absorbed shell. This takes the limit of the same two
Wick signs, selected entries and whole forest-interpolated determinant
(the proof of Proposition 5.31 [`prop:source-flow-bound`]; the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem tendsto_nativeReceiving_markedPlacement
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ < 1)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (b w : Fin q → ℤˣ × (ℝ × ℝ)) :
    Tendsto (fun L => referenceUV_markedDensity A id id e
      (nativeReceivingPlacementCovariance D g j L b w) u S H) atTop
      (𝓝 (referenceUV_markedDensity A id id e (absorbedPlanarShellCovariance
        (packet7C3Parameters D) (packet7InitialRadius D) j (nativeStepRatio D g j) b w) u S H)) := by
  let C := absorbedPlanarShellCovariance
    (packet7C3Parameters D) (packet7InitialRadius D) j (nativeStepRatio D g j) b w
  have hC : Tendsto (fun L i k => nativeReceivingPlacementCovariance D g j L b w i k)
      atTop (𝓝 (fun i k => C i k)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    change Tendsto (fun L => nativeReceivingPlacementCovariance D g j L b w i k) atTop (𝓝 (C i k))
    have h := (tendsto_nativeReceiving_positionPair D g j hz (w k).1 (b i).1 (w k).2 (b i).2).neg
    have hlim : C i k = -absorbedPlanarShellEntry
        (packet7C3Parameters D) (packet7InitialRadius D) j (nativeStepRatio D g j)
          ((w k).1, (b i).2) ((b i).1, (w k).2) := by
      by_cases heq : (b i).1 = (w k).1
      · simp [C, absorbedPlanarShellCovariance, absorbedPlanarShellEntry, heq]
      · simp [C, absorbedPlanarShellCovariance, absorbedPlanarShellEntry, heq, Ne.symm heq]
    rw [hlim]
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact (nativeReceivingPlacementCovariance_apply D g j hL b w i k).symm
  have hcont := referenceUV_markedDensity_continuous A e u (fun M : Fin q → Fin q → ℂ => Matrix.of M)
    (fun i k => (continuous_apply k).comp (continuous_apply i)) S hS H
  exact (hcont.tendsto (fun i k => C i k)).comp hC

private theorem norm_nativeReceivingPlacementCovariance_apply_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) {q : ℕ}
    (b w : Fin q → ℤˣ × (ℝ × ℝ)) (i k : Fin q) :
    ‖nativeReceivingPlacementCovariance D g j L b w i k‖ ≤
      (192 * packet7InitialRadius D / (Real.pi ^ 2 * (packet7C3Parameters D).sqrtDisc)) / 2 ^ j := by
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  let B := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j
  have hB : 0 ≤ B := by dsimp only [B]; positivity [P.sqrtDisc_pos]
  simp only [nativeReceivingPlacementCovariance, Matrix.of_apply, norm_neg]
  split_ifs
  · obtain ⟨U, W, hUW, hU, hW⟩ := P.positionPropagator_gram_scale c hc hL j hz (b i).1
    let x := (b i).2 - (w k).2
    change ‖P.positionPropagator c L j (nativeStepRatio D g j) (b i).1 x‖ ≤ B
    calc
      _ = ‖⟪U x, W 0⟫_ℂ‖ := by simpa only [sub_zero] using congrArg norm (hUW x 0)
      _ ≤ ‖U x‖ * ‖W 0‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ √B * √B := mul_le_mul (Real.le_sqrt_of_sq_le (hU x))
        (Real.le_sqrt_of_sq_le (hW 0)) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB
  · simpa only [norm_zero] using hB

private theorem continuous_nativeReceivingPlacementCovariance_apply
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) {q : ℕ}
    (χ ψ : Fin q → ℤˣ) (i k : Fin q) :
    Continuous fun x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) =>
      nativeReceivingPlacementCovariance D g j L (fun l => (χ l, x.1 l))
        (fun l => (ψ l, x.2 l)) i k := by
  simp only [nativeReceivingPlacementCovariance, Matrix.of_apply]
  split_ifs
  · apply Continuous.neg
    have hx : Continuous (fun x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) => x.1 i - x.2 k) :=
      ((continuous_apply i).comp continuous_fst).sub ((continuous_apply k).comp continuous_snd)
    unfold positionPropagator
    apply continuous_const.mul
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((momentumPairingCLM (adaptedMode L n)).continuous.comp hx))))
  · exact continuous_const

/-- A fixed integrable test of a signed receiving history converges on the
common placement space. The finite-shell Gram bound keeps the entire
covariance in a compact matrix ball, so the same full interpolated
density dominates all positive periods on this placement test
(the proof of Proposition 5.31 [`prop:source-flow-bound`]; the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem tendsto_nativeReceiving_markedPlacement_integral_of_integrableTest
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (χ ψ : Fin q → ℤˣ)
    (m : Measure ((Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)))
    (T : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) → ℂ) (hT : Integrable T m) :
    let b (x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) (i : Fin q) := (χ i, x.1 i)
    let w (x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) (i : Fin q) := (ψ i, x.2 i)
    let F (L : ℝ) x := referenceUV_markedDensity A id id e
      (nativeReceivingPlacementCovariance D g j L (b x) (w x)) u S H
    let f x := referenceUV_markedDensity A id id e (absorbedPlanarShellCovariance
      (packet7C3Parameters D) (packet7InitialRadius D) j (nativeStepRatio D g j) (b x) (w x)) u S H
    Tendsto (fun L => ∫ x, T x * F L x ∂m) atTop (𝓝 (∫ x, T x * f x ∂m)) := by
  intro b w F f
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let B := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hB : 0 ≤ B := by dsimp only [B]; positivity [P.sqrtDisc_pos]
  let E (M : Fin q → Fin q → ℂ) := referenceUV_markedDensity A id id e (Matrix.of M) u S H
  have hE : Continuous E := referenceUV_markedDensity_continuous A e u Matrix.of
    (fun i k => (continuous_apply k).comp (continuous_apply i)) S hS H
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin q → Fin q → ℂ) B).exists_bound_of_continuousOn
    hE.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖T x‖ * K)
  · exact Eventually.of_forall fun L => hT.aestronglyMeasurable.mul
      ((referenceUV_markedDensity_continuous A e u
        (fun x => nativeReceivingPlacementCovariance D g j L (b x) (w x))
        (continuous_nativeReceivingPlacementCovariance_apply D g j L χ ψ) S hS H).aestronglyMeasurable)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact ae_of_all _ fun x => by
      have hm : (fun i k => nativeReceivingPlacementCovariance D g j L (b x) (w x) i k) ∈
          Metric.closedBall (0 : Fin q → Fin q → ℂ) B := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (pi_norm_le_iff_of_nonneg hB).2 fun i =>
          (pi_norm_le_iff_of_nonneg hB).2 fun k =>
            norm_nativeReceivingPlacementCovariance_apply_le D g j hL hz (b x) (w x) i k
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK _ hm) (norm_nonneg _)
  · exact hT.norm.mul_const K
  · exact ae_of_all _ fun x => tendsto_const_nhds.mul
      (tendsto_nativeReceiving_markedPlacement D g j (hz.trans_lt (by norm_num)) A e u S hS H (b x) (w x))

end TiltedIsing.Impl.Reference.Packet7R1
