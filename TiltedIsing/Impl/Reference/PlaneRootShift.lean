-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneHistoryReadout
public import TiltedIsing.Impl.Reference.PlaneWickReadout
import Mathlib.Tactic

/-! # The plane history rows do not depend on the root of the placement

Step (b4-datum). The placement of the blocks of a history in
`nativePositionHistoryPlacement` is rooted at one vertex. The vertex translations of two roots
satisfy the same equations along every tree line (the black end minus the white end of the line
is the selected displacement minus the offset of the incoming slots), hence differ by a constant
vector, since the tree is connected. The plane density and the reanchored retained positions are
invariant under a common translation of all blocks, so the plane history row, and the summed plane
history rows `planeHistoryRowSum`, do not depend on the root. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The vertex translations of the placement of a history rooted at `root`. -/
@[expose] noncomputable def nativePositionPlacementTranslation
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (x : Fin H.1.val.toList.length → ℝ × ℝ) : Fin (r+1) → ℝ × ℝ :=
  let S := H.1.val
  let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
  let hJ := (wickSpanningTrees_isTree H.1.property).connected
  let I := {i : Fin (r+1) // i ≠ root}
  let p := renormalizedAnchorParent J hJ root
  let k := jetKernelOneStepParentLineIndex S H.1.property root
  let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
  let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
  let fwd (i : I) : Bool := decide ((b i).1 = i.val)
  let off (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
  continuumTreeTranslation root (fun i => J.dist i root) p
    (renormalizedAnchorParent_decreases J hJ root) fwd 0 (fun i => -x (k i)) off

theorem nativePositionHistoryPlacement_eq_translation
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (x : Fin H.1.val.toList.length → ℝ × ℝ) :
    nativePositionHistoryPlacement A pick H root y x =
      fun i l => y i l + nativePositionPlacementTranslation A pick H root y x i := rfl

/-- Every tree line of the history gives the same equation for the vertex translations of every
root. -/
theorem nativePositionPlacementTranslation_line
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (x : Fin H.1.val.toList.length → ℝ × ℝ) (ℓ : Fin H.1.val.toList.length) :
    nativePositionPlacementTranslation A pick H root y x
        (pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val ℓ))).1 -
      nativePositionPlacementTranslation A pick H root y x
        (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val ℓ)))).1 +
      (y (pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val ℓ))).1
          (.inl (pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val ℓ))).2) -
        y (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val ℓ)))).1
          (.inl (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val ℓ)))).2)) =
      -x ℓ := by
  obtain ⟨T, h⟩ := H
  let S := T.val
  let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
  let hJ := (wickSpanningTrees_isTree T.property).connected
  obtain ⟨v, rfl⟩ := (jetKernelOneStepParentLineIndex S T.property root).surjective ℓ
  have hdiff := continuumTreeTranslation_difference root (fun i => J.dist i root)
    (renormalizedAnchorParent J hJ root) (renormalizedAnchorParent_decreases J hJ root)
    (fun i : {i : Fin (r+1) // i ≠ root} =>
      decide ((pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
        (jetKernelOneStepParentLineIndex S T.property root i)))).1 = i.val))
    0 (fun i => -x (jetKernelOneStepParentLineIndex S T.property root i))
    (fun i => y (pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
        (jetKernelOneStepParentLineIndex S T.property root i)))).1
        (.inl (pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
        (jetKernelOneStepParentLineIndex S T.property root i)))).2) -
      y (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding h.val
        (jetKernelOneStepParentLineIndex S T.property root i))))).1
        (.inl (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding h.val
        (jetKernelOneStepParentLineIndex S T.property root i))))).2)) v
  have hend := jetKernelOneStep_parent_line_endpoints S T.property root A.blackVertex
    A.whiteVertex h v
  beta_reduce at hdiff
  set Z := nativePositionPlacementTranslation A pick ⟨T, h⟩ root y x with hZ
  have hdiff' : (if decide ((pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
        (jetKernelOneStepParentLineIndex S T.property root v)))).1 = v.val) = true then
        Z v.val + ((y (pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v)))).1
            (.inl (pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v)))).2) -
          y (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v))))).1
            (.inl (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v))))).2)) -
          Z (renormalizedAnchorParent J hJ root v))
      else Z (renormalizedAnchorParent J hJ root v) +
        ((y (pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v)))).1
            (.inl (pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v)))).2) -
          y (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v))))).1
            (.inl (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v))))).2)) -
          Z v.val)) = -x (jetKernelOneStepParentLineIndex S T.property root v) := hdiff
  have hend' : s(A.blackVertex (jetKernelOneStepHistoryBlackEmbedding h.val
      (jetKernelOneStepParentLineIndex S T.property root v)),
      A.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding h.val
      (jetKernelOneStepParentLineIndex S T.property root v))) =
      s(v.val, renormalizedAnchorParent J hJ root v) := hend
  rw [← hb, ← hw] at hend'
  clear hend
  generalize (y (pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v)))).1
            (.inl (pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v)))).2) -
          y (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v))))).1
            (.inl (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding h.val
            (jetKernelOneStepParentLineIndex S T.property root v))))).2)) = o at hdiff' ⊢
  generalize (pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val
    (jetKernelOneStepParentLineIndex S T.property root v)))).1 = β at hdiff' hend' ⊢
  generalize (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding h.val
    (jetKernelOneStepParentLineIndex S T.property root v))))).1 = ω at hend' ⊢
  rcases Sym2.eq_iff.mp hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos (by simpa using h1)] at hdiff'
    rw [h1, h2, ← hdiff']
    abel
  · by_cases hβv : β = v.val
    · have hpv : renormalizedAnchorParent J hJ root v = v.val := h1.symm.trans hβv
      rw [if_pos (by simpa using hβv), hpv] at hdiff'
      rw [h1, h2, hpv, ← hdiff']
      abel
    · rw [if_neg (by simpa using hβv)] at hdiff'
      rw [h1, h2, ← hdiff']
      abel

/-- The vertex translations of two roots differ by a constant vector. -/
theorem nativePositionPlacementTranslation_shift
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root root' : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (x : Fin H.1.val.toList.length → ℝ × ℝ) :
    ∃ c : ℝ × ℝ, ∀ i, nativePositionPlacementTranslation A pick H root y x i =
      nativePositionPlacementTranslation A pick H root' y x i + c := by
  obtain ⟨T, h⟩ := H
  let S := T.val
  let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
  have hJ : J.Connected := (wickSpanningTrees_isTree T.property).connected
  set Z := nativePositionPlacementTranslation A pick ⟨T, h⟩ root y x with hZ
  set Z' := nativePositionPlacementTranslation A pick ⟨T, h⟩ root' y x with hZ'
  have hadj : ∀ u v, J.Adj u v → Z u - Z' u = Z v - Z' v := by
    intro u v huv
    have he : s(u, v) ∈ J.edgeSet := huv
    let ℓ := (jetKernelOneStepEdgeListEquiv S).symm ⟨s(u, v), he⟩
    have hℓ : s((S.toList.get ℓ).val.1, (S.toList.get ℓ).val.2) = s(u, v) :=
      congrArg Subtype.val ((jetKernelOneStepEdgeListEquiv S).apply_symm_apply ⟨s(u, v), he⟩)
    have hend := jetKernelOneStep_history_embedding_endpoints S.toList A.blackVertex A.whiteVertex
      h.val (Finset.mem_filter.mp h.property).2 ℓ
    rw [hℓ, ← hb, ← hw] at hend
    have l1 := nativePositionPlacementTranslation_line A pick hb hw ⟨T, h⟩ root y x ℓ
    have l2 := nativePositionPlacementTranslation_line A pick hb hw ⟨T, h⟩ root' y x ℓ
    have hW := add_right_cancel (l1.trans l2.symm)
    generalize (pick (.inl (jetKernelOneStepHistoryBlackEmbedding h.val ℓ))).1 = β at hW hend
    generalize (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding h.val ℓ)))).1 = ω
      at hW hend
    have hβω : Z β - Z' β = Z ω - Z' ω := by
      calc Z β - Z' β = (Z β - Z ω) - (Z' β - Z' ω) + (Z ω - Z' ω) := by abel
        _ = Z ω - Z' ω := by rw [hW]; abel
    rcases Sym2.eq_iff.mp hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hβω
    · rw [← h1, ← h2]; exact hβω.symm
  have hall : ∀ u v, Z u - Z' u = Z v - Z' v := by
    intro u v
    obtain ⟨w⟩ := hJ.preconnected u v
    induction w with
    | nil => rfl
    | cons hadj' _ ih => exact (hadj _ _ hadj').trans ih
  refine ⟨Z root - Z' root, fun i => ?_⟩
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (hall i root)

/-- A change of the root translates the whole placement by a constant vector. -/
theorem nativePositionHistoryPlacement_root_shift
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root root' : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (x : Fin H.1.val.toList.length → ℝ × ℝ) :
    ∃ c : ℝ × ℝ, nativePositionHistoryPlacement A pick H root y x =
      fun i l => nativePositionHistoryPlacement A pick H root' y x i l + c := by
  obtain ⟨c, hc⟩ := nativePositionPlacementTranslation_shift A pick hb hw H root root' y x
  refine ⟨c, ?_⟩
  funext i l
  rw [nativePositionHistoryPlacement_eq_translation, nativePositionHistoryPlacement_eq_translation]
  simp only [hc, add_assoc]

/-- The plane history row does not depend on the root of the placement. -/
theorem planeHistoryRow_root_independent
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root root' : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) :
    nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H root χ ψ dirs
        keepSource anchor U factor =
      nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H root' χ ψ dirs
        keepSource anchor U factor := by
  rw [nativePositionPlacedHistoryRow_plane, nativePositionPlacedHistoryRow_plane]
  have h1 : (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2))) =
      fun p => 1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root' p.1 p.2)) := by
    funext p
    obtain ⟨c, hc⟩ := nativePositionHistoryPlacement_root_shift A pick hb hw H root root' p.1 p.2
    rw [hc, planeHistoryDensityAt_translate]
  have h2 : (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root p.1 p.2))) =
      fun p => referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root' p.1 p.2)) := by
    funext p
    obtain ⟨c, hc⟩ := nativePositionHistoryPlacement_root_shift A pick hb hw H root root' p.1 p.2
    rw [hc, referenceUV_reanchor_placedRetained_translate]
  rw [h1, h2]

/-- The summed plane history rows do not depend on the root of the placement. -/
theorem planeHistoryRowSum_root_independent
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i) (root root' : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) :
    planeHistoryRowSum D g j A pick root χ ψ dirs keepSource anchor U factor =
      planeHistoryRowSum D g j A pick root' χ ψ dirs keepSource anchor U factor := by
  unfold planeHistoryRowSum
  exact Finset.sum_congr rfl fun H _ =>
    planeHistoryRow_root_independent D g j A pick hb hw H root root' χ ψ dirs keepSource anchor U
      factor

/-- The finite-mass input `hint` of the plane readouts does not depend on the root of the
placement: the placed densities at two roots agree pointwise. -/
theorem planeHistoryDensity_placement_root_independent
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root root' : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)) (factor : ℂ) :
    (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2))) =
      fun p => 1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root' p.1 p.2)) := by
  funext p
  obtain ⟨c, hc⟩ := nativePositionHistoryPlacement_root_shift A pick hb hw H root root' p.1 p.2
  rw [hc, planeHistoryDensityAt_translate]

end

end TiltedIsing.Impl.Reference.Packet7R1
