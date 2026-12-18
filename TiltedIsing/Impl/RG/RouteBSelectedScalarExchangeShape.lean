-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileRegroup
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarZeroExteriorRegroup
import all TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
import all TiltedIsing.Impl.Reference.PlaneLatticeFamily

/-! # The exchanged two-source cut as a scalar shape -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- Complement the charges and exchange the two already ordered fast blocks,
keeping the vertex and source ordinals. -/
@[expose] def SelectedPlaneShape.exchangeScalarBlocks {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) :=
  { s with
    legs := fun v i => (((s.legs v i).1.1, !(s.legs v i).1.2), (s.legs v i).2)
    pick := exchangedPick s.pick
    black := fun i => by
      dsimp only
      rw [exchangedPick_inl s.pick i]
      exact congrArg (! ·) (s.white i)
    white := fun i => by
      dsimp only
      rw [exchangedPick_inr_inl s.pick i]
      exact congrArg (! ·) (s.black i)
    black_ordered := by simpa only [exchangedPick_inl] using s.white_ordered
    white_ordered := by simpa only [exchangedPick_inr_inl] using s.black_ordered
    output := fun i => i.elim0 }

/-- Reapplying the exchange restores the original scalar shape. -/
theorem SelectedPlaneShape.exchangeScalarBlocks_exchangeScalarBlocks {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    s.exchangeScalarBlocks.exchangeScalarBlocks = s := by
  refine packet9RouteBScalarShape_eq_of_words _ _ rfl HEq.rfl ?_ (fun _ => rfl)
  apply heq_of_eq
  funext v l
  simp only [exchangeScalarBlocks, Bool.not_not, Prod.eta]

/-- The exchange acts on the complete Gaussian occurrence family, so
its Wick sign is the one used by the exchanged scalar cut. -/
theorem SelectedPlaneShape.exchangeScalarBlocks_occurrenceFamily {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    selectedPlaneOccurrenceFamily s.exchangeScalarBlocks =
      exchangedFamily (selectedPlaneOccurrenceFamily s) := by
  let S := slotEnum s.q 0
  let E := jetKernelOneStepInputEnum s.fields
  let A := jetKernelOneStepInputFamily s.fields
  let e := (S.symm.trans s.pick).trans E
  have hs : ((S.symm.trans (exchangedPick s.pick)).trans E) =
      (slotExchange s.q 0).trans e := by
    apply Equiv.ext
    intro i
    obtain ⟨l, rfl⟩ := S.surjective i
    change E (exchangedPick s.pick (S.symm (S l))) = e (slotExchange s.q 0 (S l))
    rw [Equiv.symm_apply_apply, slotExchange_slotEnum]
    change E (s.pick (blockExchange s.q 0 l)) =
      E (s.pick (S.symm (S (blockExchange s.q 0 l))))
    rw [Equiv.symm_apply_apply]
  change firstTreeOccurrenceRelabel A ((S.symm.trans (exchangedPick s.pick)).trans E) =
    firstTreeOccurrenceRelabel (firstTreeOccurrenceRelabel A e) (slotExchange s.q 0)
  rw [hs]
  apply GaussianOccurrenceFamily.ext_words_owner
  · funext v
    simp only [firstTreeOccurrenceRelabel, List.map_map] <;> rfl
  · rfl

/-- Read the exchanged cut in the ordinary scalar allocation convention
with complementary charges on the coefficient table. -/
theorem routeB_scalarCutRow_eq_profileMatching_exchangeBlocks
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (q : ReferenceSamplingPlane)
    (s : SelectedP180ScalarShape) (W : SelectedPlaneWords) (col : Colour)
    (σ : Equiv.Perm (Fin s.q)) :
    let p : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
    let κ : Fin 0 ⊕ Fin 2 → ReferenceSamplingPlane := Sum.elim Fin.elim0 ![p,-p]
    let Wflip : SelectedPlaneWords := fun f n β co =>
      W f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co
    ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
      routeBScalarCutRow D g j q s (selectedPlaneVertexInput s W col) σ =
      routeBScalarProfileMatchingRow D g j s.exchangeScalarBlocks κ 1
        (selectedPlaneVertexInput s.exchangeScalarBlocks Wflip col) σ := by
  intro p κ Wflip
  have hb : selectedPlaneBlackColour s.exchangeScalarBlocks = selectedPlaneWhiteColour s := by
    funext i
    unfold selectedPlaneBlackColour selectedPlaneWhiteColour
    change (s.legs ((exchangedPick s.pick) (.inl i)).1
      ((exchangedPick s.pick) (.inl i)).2).1.1 =
        (s.legs (s.pick (.inr (.inl i))).1 (s.pick (.inr (.inl i))).2).1.1
    rw [exchangedPick_inl s.pick i]
  have hw : selectedPlaneWhiteColour s.exchangeScalarBlocks = selectedPlaneBlackColour s := by
    funext i
    unfold selectedPlaneBlackColour selectedPlaneWhiteColour
    change (s.legs ((exchangedPick s.pick) (.inr (.inl i))).1
      ((exchangedPick s.pick) (.inr (.inl i))).2).1.1 =
        (s.legs (s.pick (.inl i)).1 (s.pick (.inl i)).2).1.1
    rw [exchangedPick_inr_inl s.pick i]
  have hv : selectedPlaneVertexInput s.exchangeScalarBlocks Wflip col =
      selectedPlaneVertexInput s W col := by
    funext v
    unfold selectedPlaneVertexInput
    change W _ _ (fun i => (((s.legs v i).1.1, !(!(s.legs v i).1.2)), (s.legs v i).2)) _ = _
    simp only [Bool.not_not, Prod.eta] <;> rfl
  unfold routeBScalarProfileMatchingRow routeBScalarCutRow
  rw [s.exchangeScalarBlocks_occurrenceFamily, hb, hw, hv]
  simp only [one_mul, mul_assoc]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
