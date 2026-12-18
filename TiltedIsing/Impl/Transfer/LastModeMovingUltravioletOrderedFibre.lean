-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPinnedOrder
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRelativeGauge
import Mathlib.Tactic

/-! # Alternation of the relative moving bulk fibre after removing its gauge -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Removing the physical vertex phases from a regular planar fibre
makes the fibre alternating in the complete ordered quotient word.
This includes permutations that change the position of the root,
and uses the actual moving first-step coefficient at every input lift
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBulkRowFibre_div_gauge_reorder
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (r : ℝ) (sites : ℕ ≃ HexCoord) (p : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (pos : Fin (n + 2) → HexCoord ⧸ rgPeriodLattice T.basis)
    (colour : Fin (n + 2) → Bool) (σ : Equiv.Perm (Fin (n + 2)))
    (hbalanced : (Finset.univ.filter fun l => colour l = true).card =
      (Finset.univ.filter fun l => colour l = false).card) :
    let Γ := rgPeriodLattice T.basis
    let row (u : Fin (n + 2) → HexCoord ⧸ Γ) (b : Fin (n + 2) → Bool) :
        TorusFirstStepImageRow Γ n := (b, fun j => u j.succ - u 0)
    let gauge (q : TorusFirstStepImageRow Γ n) :=
      ∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q j, q.1 j)
    let lift (u : Fin (n + 2) → HexCoord ⧸ Γ) (Z : Fin (p.1 + 1) → Γ) :
        FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨p.1, fun j => (firstBulkTranslatePattern
        ((Z j).val - infraredTorusImageEquiv Γ (u 0, 0)) (p.2 j).1, (p.2 j).2)⟩
    let readout u b :=
      (∑' z : (Fin (p.1 + 1) → Γ) × (Fin (n + 1) → Γ),
        lastMode_movingBulkRowTerm Q L M D member r sites T y n (row u b) (z.2, lift u z.1)) /
          gauge (row u b)
    readout (pos ∘ σ) (colour ∘ σ) = (σ.sign : ℂ) * readout pos colour := by
  intro Γ row gauge lift readout
  let I := Fin (p.1 + 1) → Γ
  let rep (u : HexCoord ⧸ Γ) := infraredTorusImageEquiv Γ (u, 0)
  let phase (u : Fin (n + 2) → HexCoord ⧸ Γ) (b : Fin (n + 2) → Bool) :=
    ∏ j, torusFirstStepImageVertexPhase y (rep (u j), b j)
  let input (Z : I) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
    ⟨p.1, fun j => firstBulkInputTranslation (Z j).val (p.2 j)⟩
  let pinned (u : Fin (n + 2) → HexCoord ⧸ Γ) (b : Fin (n + 2) → Bool) :=
    ∑' z : I × {δ : Fin (n + 2) → Γ // δ 0 = 0},
      (∏ j, torusFirstStepImageBoundaryCharacter T y (b j) (z.2.val j)) *
      initialEndpoint_orderedSupport
        (movingFirstStepSignedGlobalCoefficient Q L M D member r sites (input z.1))
        (fun j => torusFirstStepImageOutputOccurrence (rep (u j) + (z.2.val j).val, b j))
  have hreadout (u : Fin (n + 2) → HexCoord ⧸ Γ) (b : Fin (n + 2) → Bool)
      (hb : (Finset.univ.filter fun l => b l = true).card =
        (Finset.univ.filter fun l => b l = false).card) :
      readout u b = pinned u b / phase u b := by
    let E := lastModeUltravioletRelativeOutputLifts Γ (u 0) (fun j => u j.succ)
    let offset := ∏ j, torusFirstStepImageTwist T y n b j (E ⟨0, rfl⟩ j)
    have hpos : Fin.cons (α := fun _ => HexCoord ⧸ Γ) (u 0) (fun j => u j.succ) = u := Fin.cons_self_tail _
    have hphase : phase u b * offset = gauge (row u b) := by
      simpa only [phase, rep, hpos] using lastMode_ultravioletRelativeVertexPhases T y n
        (u 0) (fun j => u j.succ) b hb
    have hp (v : Fin (n + 2) → FieldOccurrence) :
        @Finset.image (Fin (n + 2)) FieldOccurrence
          (fun x y => LinearOrder.toDecidableEq x y) v Finset.univ = Finset.univ.image v := by
      ext w
      simp only [Finset.mem_image]
    have hfibre : offset * pinned u b =
        ∑' z : I × (Fin (n + 1) → Γ),
          lastMode_movingBulkRowTerm Q L M D member r sites T y n (row u b) (z.2, lift u z.1) := by
      have h := lastMode_movingBulkRowFibre_eq_pinned Q L M D member r sites T y p n b (u 0)
        (fun j => u j.succ)
      dsimp only at h
      rw [hpos] at h
      have hlift (Z : I) : lift u Z =
          ⟨p.1, fun j => (firstBulkTranslatePattern ((Z j).val + -rep (u 0)) (p.2 j).1, (p.2 j).2)⟩ := by
        simp only [lift, rep, sub_eq_add_neg]
      simp only [hlift, row, rep]
      rw [← h]
      apply congrArg (offset * ·)
      apply tsum_congr
      intro z
      simp only [initialEndpoint_orderedSupport, hp, input, rep]
      rfl
    have ho : offset ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ =>
        ((torusFirstStepImageTwist T y n b j).val_isUnit _).ne_zero
    change _ / gauge (row u b) = _
    rw [← hfibre, ← hphase, mul_comm (phase u b) offset, mul_div_mul_left _ _ ho]
  have hbal' : (Finset.univ.filter fun l => (colour ∘ σ) l = true).card =
      (Finset.univ.filter fun l => (colour ∘ σ) l = false).card := by
    have hcard (c : Bool) : (Finset.univ.filter fun l => (colour ∘ σ) l = c).card =
        (Finset.univ.filter fun l => colour l = c).card := by
      apply Finset.card_bij (fun l _ => σ l)
      · simp
      · exact fun _ _ _ _ h => σ.injective h
      · intro l hl
        exact ⟨σ.symm l, by simpa using hl, σ.apply_symm_apply l⟩
    rw [hcard, hcard]
    exact hbalanced
  have hphase : phase (pos ∘ σ) (colour ∘ σ) = phase pos colour :=
    Equiv.prod_comp σ (fun j => torusFirstStepImageVertexPhase y (rep (pos j), colour j))
  have hpin : pinned (pos ∘ σ) (colour ∘ σ) = (σ.sign : ℂ) * pinned pos colour :=
    lastMode_movingPlanarOrderedFibre_reorder Q L M D member r sites p T y (rep ∘ pos)
      colour 0 0 σ hbalanced
  rw [hreadout _ _ hbal', hreadout _ _ hbalanced, hphase, hpin, mul_div_assoc]

end TiltedIsing.Impl.Transfer
