-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneHistoryAtShape
public import TiltedIsing.Impl.Reference.PositionPlaneLineMass
public import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import TiltedIsing.Impl.RG.RenormalizedTreeCutoffMatching
import Mathlib.Tactic

/-! # Selected plane all-order history integrability and variation -/

@[expose] public section

open Classical Filter MeasureTheory Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

noncomputable section

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)

/-- Every selected direction comes from a `JetMultiIndex` with total order at most two. -/
theorem selectedPlaneDirections_length_le_two (a : SelectedPlaneLeg) :
    (selectedPlaneDirections a).length ≤ 2 := by
  simpa only [selectedPlaneDirections, List.length_append, List.length_replicate,
    Fin.sum_univ_two] using a.2.property

/-- Incoming weighted mass proves the full unrestricted-jet history integrability clause. -/
theorem historyOK_of_incomingMass :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g κ : ℝ) (V : State), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      incomingMass D g κ V → historyOK D g V := by
  obtain ⟨_, κ₀, _, hp, h⟩ := selectedPlaneHistoryInputs_at_shape P
  refine ⟨κ₀, hp, ?_⟩
  intro i g κ V hκ hc D hz hm j n m hs out col d H
  exact h i g j κ V hκ hc hz hm n m hs out col d H
    (fun k l => selectedPlaneDirections_length_le_two (d.legs k l))

/-- The selected position chart supplies the uniform covariance-line estimate for every allowed
selected jet direction. -/
theorem selectedPlaneLineMajorant :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {q : ℕ} (χ ψ : Fin q → Bool) (a b : Fin q → SelectedPlaneLeg) (h k : Fin q),
      let d := selectedPlaneDirections ∘ a
      let e := selectedPlaneDirections ∘ b
      (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) 0) *
        ‖nativeSquarePlanarPlacementCovariance D g j χ ψ (fun _ => 0) (fun _ => x) d e h k‖ₑ) ≤
        ENNReal.ofReal (B * R^((d h).length + (e k).length) / R) := by
  obtain ⟨B, κ₀, hB, hp, hL⟩ := selectedPositionPlaneLine_weightedMass_le P
  refine ⟨B, κ₀, hB, hp, ?_⟩
  intro i g j D R hz κ hκ hc q χ ψ a b h k d e
  exact hL i g j hz κ hκ hc χ ψ d e h k (Nat.add_le_add
    (selectedPlaneDirections_length_le_two (a h)) (selectedPlaneDirections_length_le_two (b k)))

def shapeMajorant (B κ : ℝ) (j : ℕ) (v : SelectedPlaneWords) {n m : ℕ}
    {out : Fin n → SelectedPlaneLeg} (col : Fin m → Fin 3)
    (d : SelectedPlaneShape (m := m) out) : ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let U := selectedPlaneVertexInput d v col
  let ord := fun p : Σ i, Fin (d.fields i) => (selectedPlaneDirections (d.legs p.1 p.2)).length
  let K := (∑ k, ord (d.pick (.inl k))) + ∑ k, ord (d.pick (.inr (.inl k)))
  (Nat.card (histories d) : ℝ≥0∞) *
    ((∏ i, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) *
      (‖selectedPlaneOccurrenceFactor d‖ₑ *
        ENNReal.ofReal ((B/R)^d.r * ((384/Real.pi^2)*R)^(d.q-d.r) * (2*R)^K)))

/-- A geometric sum of the per-degree shape majorants upgrades the incoming input mass to the
all-shape, all-history absolute variation clause. The geometric input stays explicit until its
shape counting and weighted activity bounds are proved. -/
theorem absoluteRows_of_geometric :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ : ℝ) (V : State),
      0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) → incomingMass D g κ V →
      (∀ j n m, sector n m → ∀ (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3),
        ∃ C t : ℝ≥0∞, C < ⊤ ∧ t < 1 ∧ ∀ r : ℕ,
          (∑' d : {d : SelectedPlaneShape (m := m) out // d.r = r},
            shapeMajorant B κ j (prepared D g j (V j)) col d.val) ≤ C * t^r) →
      absoluteRows D g κ V := by
  obtain ⟨B, κ₀, hB, hp, hRow⟩ := selectedPositionPlanePlacedHistory_weightedCoefficient P
  refine ⟨B, κ₀, hB, hp, ?_⟩
  intro i g κ V hκ hc D hz hMass hGeo j n m h out col
  let F : SelectedPlaneShape (m := m) out → ℝ≥0∞ :=
    shapeMajorant B κ j (prepared D g j (V j)) col
  have hf : (∑' d, F d) < ⊤ := by
    obtain ⟨C, t, hC, ht, hb⟩ := hGeo j n m h out col
    rw [← ENNReal.tsum_fiberwise F (fun d => d.r)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hb) ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hC (tsum_geometric_lt_top.mpr ht)
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hf
  intro d
  let A := selectedPlaneOccurrenceFamily d
  let U := selectedPlaneVertexInput d (PlaneContract.prepared D g j (V j)) col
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
    simpa [U, selectedPlaneVertexInput, PlaneContract.prepared, D] using h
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
  have hBound := hRow i g j (hz j) κ hκ hc A d.pick hBlack hWhite H 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs
    (fun k l => selectedPlaneDirections_length_le_two (d.legs k l)) hSlots
    d.sourceSlots (anchor h) U (selectedPlaneOccurrenceFactor d) (fun k => (hInput k).2)
  refine hBound.2.trans (mul_le_mul' le_rfl ?_)
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  let x (k : Fin d.q) := dirs (d.pick (.inl k)).1 (d.pick (.inl k)).2
  let y (k : Fin d.q) := dirs (d.pick (.inr (.inl k))).1 (d.pick (.inr (.inl k))).2
  have hCost := planeHistory_line_cost_le H.2.val x y B R hB.le hR
  exact hCost.trans_eq (by rw [wickSpanningTrees_toList_length H.1.val H.1.property])

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
