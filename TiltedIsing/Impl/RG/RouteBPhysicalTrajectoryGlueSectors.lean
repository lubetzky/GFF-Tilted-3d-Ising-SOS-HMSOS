-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueAction

/-! # The sectors of the physical glue

The colour-diagonal physical glue between two consecutive plane tables is stated sector by sector
in the source degree `n`: `n = 0` (ordinary step), `n = 1` (unary step), `n ≥ 2` (marked step).
`routeBColourGlue_of_sectors` assembles the three sectors. -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The grouped leaf table, restricted to the source degrees `n` with `S n`. -/
@[expose] noncomputable def RouteBGroupedLeafTableOn (S : ℕ → Prop) (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j M : ℕ) (B V : SelectedPlaneWords) : Prop :=
  ∀ {f n : ℕ}, S n → 2 ≤ f → Even f → n ≤ M → ∀ (β : ReceiverLegs f) (col : Fin n → Fin 3)
    (p : Slots f n → Plane), ∑ a, p a = 0 →
    HasSum (fun d : SelectedPlaneShape (m := n) β => routeBGroupedWickTerm D g j B β col p d)
      (receiverLeaf D (V f n β col) (selectedPlaneDirections ∘ β) p)

/-- Equality of exterior actions on the band, restricted to the source degrees `n` with `S n`. -/
@[expose] noncomputable def RouteBSameActionOnBandOn (S : ℕ → Prop) (D : AdaptedInfraredCutoffData)
    (j M : ℕ) (A A' : SelectedPlaneWords) : Prop :=
  ∀ {f n : ℕ}, S n → Even f → 2 ≤ f → n ≤ M →
    ∀ (co : Fin n → Fin 3) (α : Fin f → Bool × Bool) (μ : Slots f n → Plane),
      ∑ l, μ l = 0 →
      (n = 0 → f = 2 → RouteBLeafBandAdmissible D j α (fun i => μ (.inl i))) →
      receiverAction D A co α μ = receiverAction D A' co α μ

/-- The colour-diagonal glue between the plane tables `Y` (depth `j`) and `Y'` (depth `j+1`) in
the source degrees `n` with `S n`: `Y` has a grouped table whose preparation at depth `j+1` has,
on the band, the exterior action of `Y'`. -/
@[expose] noncomputable def RouteBColourGlueOn (S : ℕ → Prop) (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j M : ℕ) (Y Y' : SelectedPlaneWords) : Prop :=
  ∃ VY, RouteBGroupedLeafTableOn S D g j M Y VY ∧
    RouteBSameActionOnBandOn S D (j+1) M Y' (prepared D g (j+1) VY)

/-- The colour-diagonal glue in all source degrees. -/
@[expose] noncomputable def RouteBColourGlueAt (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j M : ℕ) (Y Y' : SelectedPlaneWords) : Prop :=
  ∃ VY, RouteBGroupedLeafTable D g j M Y VY ∧
    RouteBSameActionOnBand D (j+1) M Y' (prepared D g (j+1) VY)

theorem receiverAction_prepared_congr (D : AdaptedInfraredCutoffData) (g : ℝ) (J : ℕ)
    {f n : ℕ} (V V' : SelectedPlaneWords) (col : Fin n → Fin 3)
    (h : ∀ β : ReceiverLegs f, V f n β col = V' f n β col)
    (α : Fin f → Bool × Bool) (μ : Slots f n → Plane) :
    receiverAction D (prepared D g J V) col α μ = receiverAction D (prepared D g J V') col α μ := by
  unfold receiverAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
  dsimp only
  simp only [prepared, h β]

/-- The three sectors give the glue in all source degrees. -/
theorem routeBColourGlue_of_sectors (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ)
    (Y Y' : SelectedPlaneWords)
    (h0 : RouteBColourGlueOn (· = 0) D g j M Y Y') (h1 : RouteBColourGlueOn (· = 1) D g j M Y Y')
    (h2 : RouteBColourGlueOn (2 ≤ ·) D g j M Y Y') : RouteBColourGlueAt D g j M Y Y' := by
  classical
  obtain ⟨V0, t0, a0⟩ := h0
  obtain ⟨V1, t1, a1⟩ := h1
  obtain ⟨V2, t2, a2⟩ := h2
  let V : SelectedPlaneWords := fun f n β col =>
    if h : n = 0 then V0 f n β col else if n = 1 then V1 f n β col else V2 f n β col
  have hV0 {f n : ℕ} (h : n = 0) (β : ReceiverLegs f) (col : Fin n → Fin 3) :
      V f n β col = V0 f n β col := by simp only [V, dif_pos h]
  have hV1 {f n : ℕ} (h : n = 1) (β : ReceiverLegs f) (col : Fin n → Fin 3) :
      V f n β col = V1 f n β col := by
    have h0 : ¬ n = 0 := by omega
    simp only [V, dif_neg h0, if_pos h]
  have hV2 {f n : ℕ} (h : 2 ≤ n) (β : ReceiverLegs f) (col : Fin n → Fin 3) :
      V f n β col = V2 f n β col := by
    have h0 : ¬ n = 0 := by omega
    have h1 : ¬ n = 1 := by omega
    simp only [V, dif_neg h0, if_neg h1]
  refine ⟨V, ?_, ?_⟩
  · intro f n hf he hn β col p hp
    rcases Nat.lt_or_ge n 2 with h | h
    · rcases Nat.lt_or_ge n 1 with h' | h'
      · have hn0 : n = 0 := by omega
        rw [hV0 hn0 β col]
        exact t0 hn0 hf he hn β col p hp
      · have hn1 : n = 1 := by omega
        rw [hV1 hn1 β col]
        exact t1 hn1 hf he hn β col p hp
    · rw [hV2 h β col]
      exact t2 h hf he hn β col p hp
  · intro f n he hf hn co α μ hμ hband
    rcases Nat.lt_or_ge n 2 with h | h
    · rcases Nat.lt_or_ge n 1 with h' | h'
      · have hn0 : n = 0 := by omega
        rw [a0 hn0 he hf hn co α μ hμ hband]
        exact receiverAction_prepared_congr D g (j+1) V0 V co (fun β => (hV0 hn0 β co).symm) α μ
      · have hn1 : n = 1 := by omega
        rw [a1 hn1 he hf hn co α μ hμ hband]
        exact receiverAction_prepared_congr D g (j+1) V1 V co (fun β => (hV1 hn1 β co).symm) α μ
    · rw [a2 h he hf hn co α μ hμ hband]
      exact receiverAction_prepared_congr D g (j+1) V2 V co (fun β => (hV2 h β co).symm) α μ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
