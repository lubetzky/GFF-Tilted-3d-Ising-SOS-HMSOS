-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceCutoff
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrencePrice
import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceUVLimit
public import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass

/-! # Common prices in the fixed-period scalar cutoff passage -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 TwoBlock

/-- The common incoming price applies to each original scalar occurrence both
before and after fixed-period UV removal. In particular the cutoff passage
uses the same signed summation index as the period-to-plane passage. -/
theorem packet9MarkedOccurrence_cutoff_of_pricedWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℝ) (j : ℕ) (L : ℝ) (hL : 0 < L) {m : ℕ} (anchor : Fin m)
      (U : (Fin m → Bool) → ℕ → SelectedPlaneWords) (V : (Fin m → Bool) → SelectedPlaneWords)
      (M : (Fin m → Bool) → PlaneInputIndex → ℝ≥0∞) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D / 2 * L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
      let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ m
      let read (Y : SelectedPlaneWords) (p : PlaneInputIndex) := Y p.1 p.2.1 p.2.2.1 p.2.2.2
      let A (N : ℕ) (o : Packet9MarkedOccurrence m) :=
        packet9MarkedPeriodOccurrence D anchor j (fun _ => zAt (w N) g j) L (U o.1 N) o
      let A₀ (o : Packet9MarkedOccurrence m) :=
        packet9MarkedPeriodOccurrence D anchor j (fun _ => z) L (V o.1) o
      let e (o : Packet9MarkedOccurrence m) := packet9MarkedOccurrenceEnvelope B j (M o.1)
        o.2.1 o.2.2.1
      1 ≤ R*L → ‖z‖ < 1 / 2 → Tendsto (fun N => zAt (w N) g j) atTop (𝓝 z) →
      (∀ χ p, M χ p < ⊤) →
      (∀ᶠ N in atTop, ∀ χ p, active p → torusReceivingWordMass T 0 j (U χ N) p ≤ M χ p) →
      (∀ χ p, active p → torusReceivingWordMass T 0 j (V χ) p ≤ M χ p) →
      (∀ χ p, active p → Tendsto (fun N =>
        VectorMeasure.etvDist (read (U χ N) p) (read (V χ) p)) atTop (𝓝 0)) →
      (∀ᶠ N in atTop, ∀ o, (A N o).variation Set.univ ≤ e o) ∧
      (∀ o, (A₀ o).variation Set.univ ≤ e o) ∧
      ∀ o, Tendsto (fun N => VectorMeasure.etvDist (A N o) (A₀ o)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hPrice⟩ := packet9MarkedPeriodOccurrence_variation_le_of_wordPrice P
  refine ⟨B, hB, ?_⟩
  intro i g j L hL m anchor U V M z D T R w active read A A₀ e hSide hz hRatio hM hU hV hLim
  letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
  let word (o : Packet9MarkedOccurrence m) (k : Fin (o.2.2.1.r + 1)) :=
    inputTuple o.2.1 o.2.2.1.r ⟨o.2.2.1, rfl⟩ k
  have hActive (o : Packet9MarkedOccurrence m) (k : Fin (o.2.2.1.r + 1)) : active (word o k) := by
    let d := o.2.2.1
    refine ⟨d.fields_even k, d.fields_positive k, ?_⟩
    change d.sources k ≤ m
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (d.sourceSlots_ordered k).injective
  have hFinite (o : Packet9MarkedOccurrence m) (k : Fin (o.2.2.1.r + 1))
      (Y : SelectedPlaneWords) (hY : torusReceivingWordMass T 0 j Y (word o k) ≤ M o.1 (word o k)) :
      IsFiniteMeasure (selectedPlaneVertexInput o.2.2.1 Y o.2.1 k).variation := by
    letI : Nonempty (Slots (o.2.2.1.fields k) (o.2.2.1.sources k)) :=
      ⟨.inl ⟨0, o.2.2.1.fields_positive k⟩⟩
    refine ⟨?_⟩
    rw [← lintegral_one]
    exact (lintegral_mono (fun x => referenceUV_torusSteinerWeight_one_le
      (R*T) 0 le_rfl (R • x))).trans_lt (hY.trans_lt (hM _ _))
  refine ⟨?_, ?_, ?_⟩
  · have hNorm := hRatio.norm.eventually (eventually_lt_nhds hz)
    filter_upwards [hU, hNorm] with N hUN hN o
    exact hPrice i j (fun _ => zAt (w N) g j) L hL hSide hN.le anchor o (U o.1 N)
      (M o.1) (hM o.1) (fun k => hUN o.1 (word o k) (hActive o k))
  · intro o
    exact hPrice i j (fun _ => z) L hL hSide hz.le anchor o (V o.1) (M o.1)
      (hM o.1) (fun k => hV o.1 (word o k) (hActive o k))
  · intro o
    exact packet9MarkedPeriodOccurrence_cutoff_tendsto_of_words D hL g j (U o.1) (V o.1)
      anchor o z hz hRatio
      (hU.mono fun N hUN k => hFinite o k (U o.1 N) (hUN o.1 (word o k) (hActive o k)))
      (fun k => hFinite o k (V o.1) (hV o.1 (word o k) (hActive o k)))
      (fun k => hLim o.1 (word o k) (hActive o k))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
