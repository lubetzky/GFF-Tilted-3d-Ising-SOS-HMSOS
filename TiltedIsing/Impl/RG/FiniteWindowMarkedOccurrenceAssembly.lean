-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrencePrice
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceVariation
import all TiltedIsing.Impl.RG.O4ReferenceLaterShellSeriesCutoffs
import Mathlib.Tactic

/-! # The signed occurrence limit from prepared word tables -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1
open TiltedIsing.Impl.Grassmann

/-- The prepared word comparison yields the ordered occurrence comparison. The common word
price is paid once when summing Wick histories. The signed readout on these very occurrences
identifies the cutoff-free scalar shell. -/
theorem p267OccurrenceRowsM_of_preparedWordTables
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B > (0 : ℝ),
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (Z : ℕ → ℝ → ℂ),
        let D := packet7C3SelectedChart P i
        let T (L : ℝ) := packet7InitialRadius D / 2 * L
        let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
        (∀ j, ‖nativeStepRatio D (g : ℂ) j‖ < 1 / 4) →
        (∀ j, Tendsto (Z j) atTop (𝓝 (nativeStepRatio D (g : ℂ) j))) →
        (∀ (m : ℕ) (hm : 0 < m),
          ∃ (U : ℕ → (Fin m → Bool) → ℝ → SelectedPlaneWords)
            (V : ℕ → (Fin m → Bool) → SelectedPlaneWords)
            (M : ℕ → (Fin m → Bool) → PlaneInputIndex → ℝ≥0∞),
          let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ m
          let u j χ L (p : PlaneInputIndex) := U j χ L p.1 p.2.1 p.2.2.1 p.2.2.2
          let v j χ (p : PlaneInputIndex) := V j χ p.1 p.2.1 p.2.2.1 p.2.2.2
          let Δ j χ L p := if hL : 0 < L then
            letI : Fact (0 < R j * T L) := ⟨mul_pos (by positivity)
              (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
            ∫⁻ y, referenceUV_torusSteinerWeight (R j * T L) 0 (R j • y)
              ∂(u j χ L p - v j χ p).variation
            else 0
          let anchor : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
          (∀ j χ p, M j χ p < ⊤) ∧
          (∀ j χ, ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ 32 * Real.sqrt (384 / Real.pi^2) ≤ A ∧
            let E := ∑' p, packet9MarkedEnvelopeActivity m A δ j (M j χ) p
            E < ⊤ ∧ ENNReal.ofReal B * E < 1) ∧
          (∀ j χ p, active p → (∫⁻ y, referencePlanar_steinerWeight 0 (R j • y)
            ∂(v j χ p).variation) ≤ M j χ p) ∧
          (∀ j, ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L),
            letI : Fact (0 < R j * T L) := ⟨mul_pos (by positivity)
              (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
            ∀ χ p, active p → (∫⁻ y, referenceUV_torusSteinerWeight (R j * T L) 0 (R j • y)
              ∂(u j χ L p).variation) ≤ M j χ p) ∧
          (∀ j χ p, active p → Tendsto (fun L => Δ j χ L p) atTop (𝓝 0)) ∧
          (∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℝ),
            Packet9FourierSupportedIn r J → ∀ j, ∀ᶠ L in atTop,
              AnalyticAt ℂ (packet9MarkedCutoffFreeShell D g Z J j L) 0 ∧
              HasSum (fun o : Packet9MarkedOccurrence m =>
                ∫ᵛ x, packet9MarkedOccurrenceTest D anchor J L o x
                  ∂[ContinuousLinearMap.mul ℝ ℂ;
                    packet9MarkedPeriodOccurrence D anchor j (Z j) L (U j o.1 L) o])
                (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g Z J j L)))) →
        P267OccurrenceRowsM D g Z := by
  classical
  obtain ⟨B, hB, hPeriodPrice⟩ := packet9MarkedPeriodOccurrence_variation_le_of_wordPrice P
  refine ⟨B, hB, ?_⟩
  intro i g Z D T R hz₀ hz hTables m hm
  obtain ⟨U, V, M, hM, hSmall, hPlane, hTorus, hDiff, hRead⟩ := hTables m hm
  let anchor : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  let rows j L (o : Packet9MarkedOccurrence m) :=
    packet9MarkedPeriodOccurrence D anchor j (Z j) L (U j o.1 L) o
  let limits j (o : Packet9MarkedOccurrence m) :=
    packet9MarkedPlaneOccurrence D g anchor j (V j o.1) o
  let price j (o : Packet9MarkedOccurrence m) :=
    packet9MarkedOccurrenceEnvelope B j (M j o.1) o.2.1 o.2.2.1
  let word (o : Packet9MarkedOccurrence m) (k : Fin (o.2.2.1.r + 1)) :=
    inputTuple o.2.1 o.2.2.1.r ⟨o.2.2.1, rfl⟩ k
  have hActive (o : Packet9MarkedOccurrence m) (k : Fin (o.2.2.1.r + 1)) :
      Even (word o k).1 ∧ 0 < (word o k).1 ∧ (word o k).2.1 ≤ m := by
    let d := o.2.2.1
    exact ⟨d.fields_even k, d.fields_positive k, by
      change d.sources k ≤ m
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _
        (d.sourceSlots_ordered k).injective⟩
  have hp j : (∑' o, price j o) ≠ ⊤ := by
    change (∑' o : (Fin m → Bool) × _, price j o) ≠ ⊤
    rw [ENNReal.tsum_prod', tsum_fintype]
    refine (ENNReal.sum_lt_top.mpr fun χ _ => ?_).ne
    obtain ⟨A, δ, hA, hδ, hA', hF, hθ⟩ := hSmall j χ
    exact packet9MarkedOccurrenceEnvelope_tsum_lt_top B A δ j (M j χ)
      hB.le hA hδ hA' (fun p => (hM j χ p).ne) hF hθ
  have hRow j : ∀ᶠ L in atTop, ∀ o, (rows j L o).variation univ ≤ price j o := by
    have hR : 0 < R j := by dsimp only [R]; positivity
    have hSide := ((tendsto_const_mul_atTop_of_pos hR).mpr tendsto_id).eventually_ge_atTop 1
    have hGuard := (hz j).norm.eventually (eventually_lt_nhds
      ((hz₀ j).trans (by norm_num : (1 / 4 : ℝ) < 1 / 2)))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hSide, hGuard, hTorus j] with L hL hSideL hzL hTor o
    letI : Fact (0 < R j * T L) :=
      ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    exact hPeriodPrice i j (Z j) L hL hSideL hzL.le anchor o (U j o.1 L) (M j o.1)
      (hM j o.1) (fun k => hTor hL o.1 (word o k) (hActive o k))
  have hVar (j : ℕ) (o : Packet9MarkedOccurrence m) :
      Tendsto (fun L => VectorMeasure.etvDist (rows j L o) (limits j o)) atTop (𝓝 0) := by
    let d := o.2.2.1
    let C := ∑ k : Fin (d.r + 1), M j o.1 (word o k)
    have hC : C ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun k _ => hM j o.1 (word o k)).ne
    let diff (L : ℝ) (k : Fin (d.r + 1)) := if hL : 0 < L then
      letI : Fact (0 < R j * T L) := ⟨mul_pos (by positivity)
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      ∫⁻ y, referenceUV_torusSteinerWeight (R j * T L) 0 (R j • y)
        ∂(selectedPlaneVertexInput d (U j o.1 L) o.2.1 k -
          selectedPlaneVertexInput d (V j o.1) o.2.1 k).variation
      else 0
    let ε L := ∑ k, diff L k
    have hdiff (k : Fin (d.r + 1)) : Tendsto (fun L => diff L k) atTop (𝓝 0) :=
      hDiff j o.1 (word o k) (hActive o k)
    have hε : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun k _ => hdiff k)
    have hV (k : Fin (d.r + 1)) :=
      hPlane j o.1 (word o k) (hActive o k)
    refine packet9MarkedOccurrence_variation_tendsto_of_preparedWordVariation P i g j
      anchor o (U j o.1) (V j o.1) (Z j) C hC ε hε (hz₀ j) (hz j)
      (fun k => (hV k).trans_lt (hM j o.1 (word o k))) ?_
    filter_upwards [hTorus j] with L hTor
    intro hL k
    letI : Nonempty (Slots (d.fields k) (d.sources k)) :=
      ⟨.inl ⟨0, d.fields_positive k⟩⟩
    letI : Fact (0 < R j * T L) := ⟨mul_pos (by positivity)
      (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    have hCk : M j o.1 (word o k) ≤ C :=
      Finset.single_le_sum (f := fun l => M j o.1 (word o l)) (fun _ _ => zero_le) (Finset.mem_univ k)
    have hεk : diff L k ≤ ε L :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)
    refine ⟨(lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar
      (R j * T L) 0 le_rfl (R j • y)).trans ((hV k).trans hCk),
      (hTor hL o.1 (word o k) (hActive o k)).trans hCk, ?_⟩
    simpa only [diff, dite_eq_left hL] using hεk
  refine ⟨U, V, price, hp, ?_, hRow, hVar, hRead⟩
  intro j o
  exact o4Variation_univ_le_of_tendsto atTop (fun L => rows j L o) (limits j o) (price j o)
    (hVar j o) ((hRow j).mono fun _ h => h o)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
