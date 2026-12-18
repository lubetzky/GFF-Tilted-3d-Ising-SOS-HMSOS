-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
public import TiltedIsing.Impl.RG.SelectedPlaneTaylorLocalizedActivity
public import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Taylor-localized selected-plane receiving rows -/

@[expose] public section

open Classical MeasureTheory Filter Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
noncomputable section

private theorem localizedHistoryLineCost_le {q n : ℕ}
    (H : ContractionHistory q n) (d e : Fin q → List (Fin 2))
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R) :
    let k (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H h)).length +
      (e (jetKernelOneStepHistoryWhiteEmbedding H h)).length
    let residual := (∑ h, (d (contractionResidualBlack H h)).length) +
      (∑ h, (e (contractionResidualWhite H h)).length)
    (∏ h : Fin n, ENNReal.ofReal (B*R^(k h)/R)) *
        ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^residual) ≤
      ENNReal.ofReal ((B/R)^n * ((384/Real.pi^2)*R)^(q-n) *
        (2*R)^((∑ h, (d h).length) + ∑ h, (e h).length)) := by
  intro k residual
  have hLine (h : Fin n) : B*R^(k h)/R ≤ (B/R)*(2*R)^(k h) := by
    rw [mul_div_right_comm]
    gcongr
    linarith
  refine (mul_le_mul' (Finset.prod_le_prod fun h _ => ENNReal.ofReal_le_ofReal (hLine h))
    le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hOrder : (∑ h, (d h).length) + (∑ h, (e h).length) = (∑ h, k h) + residual :=
    labelledHistory_contracted_order H d e
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, hOrder, pow_add (2*R) (∑ h, k h) residual]
  exact mul_mul_mul_comm _ _ _ _

/-- Absolute row summability for a supplied Taylor-localized receiving family. The family is
indexed by depth and includes the localized branches and prescribed contact rows. -/
def absoluteRowsTaylorLocalized (D : AdaptedInfraredCutoffData) (g κ : ℝ)
    (receiving : ℕ → SelectedPlaneWords) : Prop :=
  ∀ j n m (h : sector n m) (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3),
    (∑' d : SelectedPlaneShape (m := m) out, ∑ H : histories d,
      let U := selectedPlaneVertexInput d (receiving j) col
      let μ := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
        (selectedPlaneOccurrenceFamily d) d.pick H 0 (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d) (fun i l => selectedPlaneDirections (d.legs i l))
        d.sourceSlots (anchor h) U (selectedPlaneOccurrenceFactor d)
      ∫⁻ y, referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • y) ∂μ.variation) < ⊤

/-- The selected receiving step with its incoming words Taylor-localized and with prescribed
contacts already included. Its scalar, two-mark clause is kept verbatim. -/
def setwiseStepTaylorLocalized (D : AdaptedInfraredCutoffData) (g : ℝ) (V : State)
    (receiving : ℕ → SelectedPlaneWords) : Prop :=
  (∀ j n m (hn : 0 < n) (_ : Even n) (_ : m ≤ 2) (out : Fin n → SelectedPlaneLeg)
    (col : Fin m → Fin 3) E, MeasurableSet E →
    HasSum (fun d : SelectedPlaneShape (m := m) out =>
      selectedPlaneOccurrenceRow d D g j (receiving j) col (.inl ⟨0, hn⟩) E)
      (V (j+1) n m out col E)) ∧
  ∀ j E, MeasurableSet E → ∀ col : Colour,
    HasSum (fun o : SelectedP180ShapeHistory =>
      selectedP180PlaneOccurrenceTerm D g j (prepared D g j (V j)) col (.inr 1) o E)
      (V j 0 2 Fin.elim0 col E)

/-- Two source marks do not trigger the quadratic kinetic subtraction in the selected prepared
word. The selected source-color labels and the normalized input measure are retained exactly. -/
theorem selectedPlanePrepared_twoMarks_eq (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j f : ℕ) (v : SelectedPlaneWords) (β : Fin f → SelectedPlaneLeg)
    (col : Fin 2 → Fin 3) :
    prepared D g j v f 2 β col =
      (((1 + nativeStepRatio D g j)⁻¹ ^ (f / 2) : ℂ) • v f 2 β col) := by
  simp [prepared]

/-- At two source marks the prepared mass is exactly its normalized input mass. This is the
two-mark mass extension needed when the Taylor trim is the identity. -/
theorem selectedPlanePrepared_twoMarks_labelMass (D : AdaptedInfraredCutoffData) (g κ a R : ℝ)
    (j f : ℕ) (v : SelectedPlaneWords) (β : Fin f → SelectedPlaneLeg)
    (col : Fin 2 → Fin 3) :
    nativePositionPlaneLabelMass κ a R (selectedPlaneDirections ∘ β)
        (prepared D g j v f 2 β col) =
      ‖(1 + nativeStepRatio D g j)⁻¹ ^ (f / 2)‖ₑ *
        nativePositionPlaneLabelMass κ a R (selectedPlaneDirections ∘ β) (v f 2 β col) := by
  rw [selectedPlanePrepared_twoMarks_eq]
  unfold nativePositionPlaneLabelMass
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm]
  ac_rfl

/-- At two source marks every positive even field row is in the identity Taylor case. -/
theorem selectedPlaneTwoMarkTrim_isKeep {f : ℕ} (dirs : Fin f → List (Fin 2))
    (hf : Even f) (hpos : 0 < f) :
    ∃ h : 3 ≤ f / 2 + (ordinaryJetOrder dirs + 2),
      nativePositionTrimOfPositiveAtMostTwo dirs hf hpos (by omega : 2 ≤ 2) = .keep h := by
  let trim := nativePositionTrimOfPositiveAtMostTwo dirs hf hpos (by omega : 2 ≤ 2)
  cases trim with
  | keep h => exact ⟨h, rfl⟩
  | quadratic hf' hm' _ => omega
  | slope hf' hm' _ => omega
  | quartic hf' hm' _ => omega
  | marked hf' hm' _ => omega

/-- The two-mark localized Taylor branch is the original row, so the two-mark extension pays no
Taylor remainder or contact term. -/
theorem selectedPlaneTwoMarkTrim_measure_eq {f : ℕ} (dirs : Fin f → List (Fin 2))
    (hf : Even f) (hpos : 0 < f)
    (U : VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ) :
    ∃ h, ∀ b : (nativePositionTrimOfPositiveAtMostTwo dirs hf hpos (by omega : 2 ≤ 2)).Branch,
      (nativePositionTrimOfPositiveAtMostTwo dirs hf hpos (by omega : 2 ≤ 2)).measure
        nativePositionTrimGeometryP U b = U := by
  let hm : 2 ≤ 2 := by omega
  let trim := nativePositionTrimOfPositiveAtMostTwo dirs hf hpos hm
  change ∃ h, ∀ b : trim.Branch, trim.measure nativePositionTrimGeometryP U b = U
  obtain ⟨h, hh⟩ := selectedPlaneTwoMarkTrim_isKeep dirs hf hpos
  have htrim : trim = .keep h := by
    simpa [trim, hm] using hh
  rw [htrim]
  exact ⟨by omega, fun b => by cases b; rfl⟩

/-- A geometric history majorant proves absolute row summability for the supplied localized
receiving family. The mass hypotheses are imposed on that same family at each depth. -/
theorem absoluteRowsTaylorLocalized_of_geometric
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ : ℝ)
      (receiving : ℕ → SelectedPlaneWords),
      0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ j f m, Even f → 0 < f → m ≤ 2 → ∀ β col,
        IsFiniteMeasure (receiving j f m β col).variation ∧
        (∫⁻ y, referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • y)
          ∂(receiving j f m β col).variation) < ⊤) →
      (∀ j n m, sector n m → ∀ (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3),
        ∃ C t : ℝ≥0∞, C < ⊤ ∧ t < 1 ∧ ∀ r : ℕ,
          (∑' d : {d : SelectedPlaneShape (m := m) out // d.r = r},
            shapeMajorant B κ j (receiving j) col d.val) ≤ C * t^r) →
      absoluteRowsTaylorLocalized D g κ receiving := by
  obtain ⟨B, κ₀, hB, hκ₀, hRow⟩ := selectedPositionPlanePlacedHistory_weightedCoefficient P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g κ receiving hκ hκ₀ D hz hMass hGeo j n m h out col
  let F : SelectedPlaneShape (m := m) out → ℝ≥0∞ :=
    shapeMajorant B κ j (receiving j) col
  have hf : (∑' d, F d) < ⊤ := by
    obtain ⟨C, t, hC, ht, hb⟩ := hGeo j n m h out col
    rw [← ENNReal.tsum_fiberwise F (fun d => d.r)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hb) ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hC (tsum_geometric_lt_top.mpr ht)
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hf
  intro d
  let A := selectedPlaneOccurrenceFamily d
  let U := selectedPlaneVertexInput d (receiving j) col
  let dirs := fun k l => selectedPlaneDirections (d.legs k l)
  have hSourceCard : m = ∑ k, d.sources k := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr d.sourceSlots
  have hSourceLe (k : Fin (d.r + 1)) : d.sources k ≤ m := by
    calc
      d.sources k ≤ ∑ l, d.sources l :=
        Finset.single_le_sum (fun l _ => Nat.zero_le (d.sources l)) (Finset.mem_univ k)
      _ = m := hSourceCard.symm
  have hSlots (k : Fin (d.r + 1)) :
      Nonempty (Fin (d.fields k) ⊕ Fin (d.sources k)) :=
    ⟨Sum.inl ⟨0, d.fields_positive k⟩⟩
  have hInput (k : Fin (d.r + 1)) :
      IsFiniteMeasure (U k).variation ∧
        (∫⁻ y, referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • y)
          ∂(U k).variation) < ⊤ := by
    have h := hMass j (d.fields k) (d.sources k) (d.fields_even k)
      (d.fields_positive k) (hSourceLe k |>.trans h.2.1) (fun l => d.legs k l)
      (fun a => col (d.sourceSlots.symm ⟨k, a⟩))
    simpa [U, selectedPlaneVertexInput] using h
  have hU : ∀ k, IsFiniteMeasure (U k).variation := fun k => (hInput k).1
  letI : ∀ k, IsFiniteMeasure (U k).variation := hU
  have hBlack : A.blackVertex = fun k => (d.pick (.inl k)).1 := by
    funext k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
  have hWhite : A.whiteVertex = fun k => (d.pick (.inr (.inl k))).1 := by
    funext k
    have hIndex : k.addNat d.q = Fin.natAdd d.q k := by
      ext
      simp only [Fin.val_addNat, Fin.val_natAdd]
      omega
    have hSplit : finSumFinEquiv.symm (k.addNat d.q) = Sum.inr k := by
      rw [hIndex]
      exact finSumFinEquiv_symm_apply_natAdd k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
    rw [hSplit]
    simp [Equiv.sumAssoc_apply_inl_inr]
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := by unfold R; positivity
  unfold F shapeMajorant
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun H _ => ?_
  have hBound := hRow i g j (hz j) κ hκ hκ₀ A d.pick hBlack hWhite H 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs
    (fun k l => selectedPlaneDirections_length_le_two (d.legs k l)) hSlots
    d.sourceSlots (anchor h) U (selectedPlaneOccurrenceFactor d) (fun k => (hInput k).2)
  refine hBound.2.trans (mul_le_mul' le_rfl ?_)
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  let x (k : Fin d.q) := dirs (d.pick (.inl k)).1 (d.pick (.inl k)).2
  let y (k : Fin d.q) := dirs (d.pick (.inr (.inl k))).1 (d.pick (.inr (.inl k))).2
  have hCost := localizedHistoryLineCost_le H.2.val x y B R hB.le hR
  exact hCost.trans_eq (by rw [wickSpanningTrees_toList_length H.1.val H.1.property])

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
