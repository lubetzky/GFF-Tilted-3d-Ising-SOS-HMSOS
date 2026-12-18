-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRow
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReanchoredFibre

/-! # The absolute-position representation of a regular moving bulk row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- In the signed moving bulk row, the first external leg can be kept at
its absolute representative. The character at the relative representative
offset accounts for the change of origin (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBulkRowFibre_eq_pinned
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord) (T : RGTorusShape) (y : Fin 3 → ℂ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (n : ℕ) (colour : Fin (n + 2) → Bool)
    (root : HexCoord ⧸ rgPeriodLattice T.basis)
    (tail : Fin (n + 1) → HexCoord ⧸ rgPeriodLattice T.basis) :
    let Γ := rgPeriodLattice T.basis
    let J := {δ : Fin (n + 2) → Γ // δ 0 = 0}
    let x (j : Fin (n + 2)) : HexCoord :=
      infraredTorusImageEquiv Γ (Fin.cons (α := fun _ => HexCoord ⧸ Γ) root tail j, 0)
    let row : TorusFirstStepImageRow Γ n := (colour, fun j => tail j - root)
    let E := lastModeUltravioletRelativeOutputLifts Γ root tail
    let offset := ∏ j, torusFirstStepImageTwist T y n colour j (E ⟨0, rfl⟩ j)
    let lift (Z : Fin (i.1 + 1) → Γ) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨i.1, fun j => firstBulkInputTranslation (Z j).val (i.2 j)⟩
    let centred (Z : Fin (i.1 + 1) → Γ) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨i.1, fun j => (firstBulkTranslatePattern ((Z j).val + -x 0) (i.2 j).1, (i.2 j).2)⟩
    let word (δ : J) j := torusFirstStepImageOutputOccurrence (x j + (δ.val j).val, colour j)
    offset * (∑' z : (Fin (i.1 + 1) → Γ) × J,
      (∏ j, torusFirstStepImageBoundaryCharacter T y (colour j) (z.2.val j)) *
        (initialEndpoint_orderingSign (word z.2) *
          movingFirstStepSignedGlobalCoefficient Q L M D member r sites (lift z.1)
            (Finset.univ.image (word z.2)))) =
      ∑' z : (Fin (i.1 + 1) → Γ) × (Fin (n + 1) → Γ),
        lastMode_movingBulkRowTerm Q L M D member r sites T y n row (z.2, centred z.1) := by
  intro Γ J x row E offset lift centred word
  have h := lastMode_movingPlanarOrderedFibre_reanchor Q L M D member r sites i Γ
    root tail colour (torusFirstStepImageTwist T y n colour)
  have hchar (δ : J) :
      (∏ j, torusFirstStepImageBoundaryCharacter T y (colour j) (δ.val j)) =
        ∏ j, torusFirstStepImageTwist T y n colour j (δ.val j.succ) := by
    rw [Fin.prod_univ_succ, δ.property, AddChar.map_zero_eq_one, one_mul]
    rfl
  have hlift (Z : Fin (i.1 + 1) → Γ) :
      (⟨i.1, fun j => (firstBulkTranslatePattern ((Z j).val + 0) (i.2 j).1, (i.2 j).2)⟩ :
        FirstTreeInputTupleIndex FirstTreeCanonicalInput) = lift Z := by
    simp only [add_zero]
    rfl
  simp only [hlift] at h
  refine Eq.trans ?_ h
  congr 1
  apply tsum_congr
  intro z
  rw [hchar]

/-- Reindex a nontrivial absolute word by its row degree, preserving the
character at the chosen first leg (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBulkRowFibre_eq_pinned_of_degree
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord) (T : RGTorusShape) (y : Fin 3 → ℂ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (n k : ℕ) (deg : k = n + 2) (colour : Fin k → Bool)
    (position : Fin k → HexCoord ⧸ rgPeriodLattice T.basis) :
    let Γ := rgPeriodLattice T.basis
    let pin : Fin k := ⟨0, by omega⟩
    let J := {δ : Fin k → Γ // δ pin = 0}
    let x (j : Fin k) := infraredTorusImageEquiv Γ (position j, 0)
    let col := colour ∘ finCongr deg.symm
    let root := position pin
    let tail (j : Fin (n + 1)) := position (finCongr deg.symm j.succ)
    let row : TorusFirstStepImageRow Γ n := (col, fun j => tail j - root)
    let E := lastModeUltravioletRelativeOutputLifts Γ root tail
    let offset := ∏ j, torusFirstStepImageTwist T y n col j (E ⟨0, rfl⟩ j)
    let lift (Z : Fin (i.1 + 1) → Γ) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨i.1, fun j => firstBulkInputTranslation (Z j).val (i.2 j)⟩
    let centred (Z : Fin (i.1 + 1) → Γ) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨i.1, fun j => (firstBulkTranslatePattern ((Z j).val + -x pin) (i.2 j).1, (i.2 j).2)⟩
    let word (δ : J) j := torusFirstStepImageOutputOccurrence (x j + (δ.val j).val, colour j)
    offset * (∑' z : (Fin (i.1 + 1) → Γ) × J,
      (∏ j, torusFirstStepImageBoundaryCharacter T y (colour j) (z.2.val j)) *
        (initialEndpoint_orderingSign (word z.2) *
          movingFirstStepSignedGlobalCoefficient Q L M D member r sites (lift z.1)
            (Finset.univ.image (word z.2)))) =
      ∑' z : (Fin (i.1 + 1) → Γ) × (Fin (n + 1) → Γ),
        lastMode_movingBulkRowTerm Q L M D member r sites T y n row (z.2, centred z.1) := by
  subst k
  intro Γ pin J x col root tail row E offset lift centred word
  have he : Fin.cons (α := fun _ => HexCoord ⧸ Γ) (position 0) (fun j => position j.succ) =
      position := Fin.cons_self_tail _
  have h := lastMode_movingBulkRowFibre_eq_pinned Q L M D member r sites T y i n colour
    (position 0) (fun j => position j.succ)
  simp only [he] at h
  dsimp only [offset, row, E, tail, root, col, centred, lift, word, x, J, Γ, pin]
  exact h

end TiltedIsing.Impl.Transfer
