-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
import all TiltedIsing.Impl.RG.FiniteWindowStagedVacuumCap
import TiltedIsing.Impl.RG.FiniteWindowStagedVacuumZeroFree
import all TiltedIsing.Impl.RG.FiniteWindowStagedMixedSlot
import TiltedIsing.Impl.Reference.ReceivingParity

/-! # The vacuum guard at a prescribed incoming ratio -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- A small prepared ordinary input has an absolutely summable scalar logarithm at any
prescribed ratio in the half-disc. The activity threshold precedes the chart,
period, shell and ratio. -/
theorem packet9SignedShell_vacuumLog_summable_atRatio_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ Γ t : ℝ, 1 ≤ Γ ∧ Γ ≤ max 1 (384 / Real.pi^2) ∧ 0 < t ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (L : ℝ) (hL : 0 < L) (M j : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, M⟩
      ∀ (z : ℂ), ‖z‖ ≤ 1/2 → 1 ≤ stagedScale j * L →
      ∀ (H κ : ℝ), 16 * Real.sqrt Γ ≤ H → 0 ≤ κ →
      ∀ A : PreparedCoords w, A ∈ PreparedTame w →
        stagedOrdinaryNuExt w H κ j A ≤ ENNReal.ofReal t →
        Summable (fun n => ‖scalarPart (stepLogCoefficient
          ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) L j z)
          (substitute (packet9ShellOfCoordinates A)) n)‖) := by
  classical
  obtain ⟨Γ, θ, hΓ, hΓbound, hθ, hLog⟩ :=
    selectedFiniteWindowVacuumLog_summable_of_labelledInput_atRatio_withGammaBound P
  let t := 1 / (4 * θ)
  have ht : 0 < t := by dsimp only [t]; positivity
  refine ⟨Γ, t, hΓ, hΓbound, ht, ?_⟩
  intro i L hL M j w z hz hSide H κ hH hκ A hA hCap
  let T := stagedTorus w
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
  let : Fact (0 < stagedScale j * T) :=
    ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) hL)⟩
  let : Fact (0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos _) hL⟩
  let : Fact (0 < ((2 : ℝ) ^ j)⁻¹ * (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L)) :=
    ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos _) hL)⟩
  have hlt : ENNReal.ofReal t < ENNReal.ofReal (2 * t) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr (by linarith)
  have h := hCap.trans_lt hlt
  unfold stagedOrdinaryNuExt at h
  simp only [iInf_lt_iff] at h
  obtain ⟨l, hVal, hCost⟩ := h
  let I := Fin l.length
  let τ (k : I) := l[k]
  let U (k : I) := (τ k).coeff • (τ k).kernel
  let hFin (k : I) : IsFiniteMeasure (U k).variation := by
    let : IsFiniteMeasure (τ k).kernel.variation := (τ k).finite_variation
    change IsFiniteMeasure ((τ k).coeff • (τ k).kernel).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  let X := packet9ShellOfCoordinates A
  let C := (packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) L j z
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 16 * Real.sqrt Γ).trans hH
  have hBound : (∑' k : I, ordinaryJetMass T κ H (stagedScale j) (stagedScale j)
      (τ k).dirs (U k)) ≤ ENNReal.ofReal (2 * t) := by
    rw [list_map_sum_eq_fin] at hCost
    rw [tsum_fintype]
    refine le_trans (le_of_eq ?_) hCost.le
    exact Finset.sum_congr rfl fun k _ =>
      ordinaryJetMass_coeff_measure_eq_staged w j κ H hH₀ (τ k)
  have hSmall : ENNReal.ofReal θ * ENNReal.ofReal (2 * t) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
    congr 1
    dsimp only [t]
    field_simp; ring
  have hSum : (∑ k : I, packet9ShellOfCoordinates (τ k).ordinaryValue) = X := by
    apply (basis _).ext_elem_iff.mpr
    intro S
    change (basis _).coord S (∑ k : I, packet9ShellOfCoordinates (τ k).ordinaryValue) =
      (basis _).coord S (packet9ShellOfCoordinates A)
    simp only [map_sum, stagedShell_coord]
    have hCoord := congrFun hVal S
    rw [stagedOrdinaryListValue, list_map_sum_eq_fin, Finset.sum_apply] at hCoord
    exact hCoord
  have hRead (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) L))) :
      HasSum (fun k : I => (basis _).coord u (nativeReceivingLowModeProjection
        (packet7InitialRadius w.D) L j (nativeOrdinaryPairedJetWord
          (packet7InitialRadius w.D) L T (stagedFieldUnit w) (τ k).β (τ k).dirs (U k))))
        ((basis _).coord u (nativeReceivingLowModeProjection (packet7InitialRadius w.D) L j X)) := by
    let mask := nativeReceivingLowModeProjection (packet7InitialRadius w.D) L j
    let decode (k : I) := nativeOrdinaryPairedJetWord
      (packet7InitialRadius w.D) L T (stagedFieldUnit w) (τ k).β (τ k).dirs (U k)
    change HasSum (fun k => (basis _).coord u (mask (decode k))) ((basis _).coord u (mask X))
    have hDecode (k : I) : decode k = packet9ShellOfCoordinates (τ k).ordinaryValue :=
      ordinaryPairedJetWord_coeff_measure w (τ k)
    have hReadSum : (∑ k : I, (basis _).coord u (mask (decode k))) =
        (basis _).coord u (mask X) := by
      simp only [hDecode, ← map_sum, hSum]
    exact hReadSum ▸ hasSum_fintype _
  have hPrice := hLog i z j hL X hz hSide κ H hκ hH
    (fun k : I => (τ k).f) (fun k => lt_of_lt_of_le zero_lt_two (τ k).two_le)
    (fun k => (τ k).even_f) (fun k => (τ k).β) (fun k => (τ k).dirs)
    (fun k => (τ k).dirs_len) U
  exact hPrice (hBound.trans_lt ENNReal.ofReal_lt_top)
    ((mul_le_mul' le_rfl hBound).trans_eq hSmall)
    (fun _ => (hasSum_fintype _).summable) hRead

/-- A small prepared ordinary input has a nonzero integrated vacuum at any
prescribed ratio in the half-disc. The activity threshold precedes the chart,
period, shell and ratio. -/
theorem packet9SignedShell_vacuum_ne_zero_atRatio_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ Γ t : ℝ, 1 ≤ Γ ∧ Γ ≤ max 1 (384 / Real.pi^2) ∧ 0 < t ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (L : ℝ) (hL : 0 < L) (M j : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, M⟩
      ∀ (z : ℂ), ‖z‖ ≤ 1/2 → 1 ≤ stagedScale j * L →
      ∀ (H κ : ℝ), 16 * Real.sqrt Γ ≤ H → 0 ≤ κ →
      ∀ A : PreparedCoords w, A ∈ PreparedTame w →
        stagedOrdinaryNuExt w H κ j A ≤ ENNReal.ofReal t →
        scalarPart (integrate
          ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) L j z)
          (packet9ShellOfCoordinates A)) ≠ 0 := by
  obtain ⟨Γ, t, hΓ, hΓbound, ht, hPrice⟩ :=
    packet9SignedShell_vacuumLog_summable_atRatio_of_ordinaryCap P
  refine ⟨Γ, t, hΓ, hΓbound, ht, ?_⟩
  intro i L hL M j w z hz hSide H κ hH hκ A hA hCap
  let X := packet9ShellOfCoordinates A
  let C := (packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) L j z
  have hSeries : Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) :=
    hPrice i L hL M j z hz hSide H κ hH hκ A hA hCap
  have hScalar : scalarPart (substitute X) = 0 := by
    rw [scalarPart_substitute]
    exact (stagedShell_coord w A ∅).trans (hA ∅ (Or.inl rfl))
  have hParity : Packet9ReferenceEven X := by
    apply stagedShell_even_of_odd_coord_zero
    intro S hS
    exact (stagedShell_coord w A S).trans (hA S (Or.inr hS))
  have hEven : parityMap _ (splitAlg (substitute X)) = splitAlg (substitute X) := by
    unfold Packet9ReferenceEven at hParity
    unfold splitAlg substitute
    rw [Packet7R1.parityMap_exteriorMap, Packet7R1.parityMap_exteriorMap, hParity]
  simpa only [integrate, one_smul] using
    (stagedVacuum_ne_zero_on_unitDisc_of_vacuumLog C hScalar hEven hSeries (z := 1) (by simp))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
