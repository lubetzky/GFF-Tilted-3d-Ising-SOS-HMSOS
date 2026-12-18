-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellRows
public import TiltedIsing.Impl.Reference.ContinuumOrientedPlacement
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines

/-! # Placing one mixed history in either shell -/

public section
open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Place whole labelled blocks by the selected white-minus-black tree
displacements. Source slots use the same vertex translations as the
fields and never enter the displacement constraints. -/
@[expose] noncomputable def nativePositionHistoryPlacement
    {r q t : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (x : Fin H.1.val.toList.length → ℝ × ℝ) :
    ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ :=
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
  let Z := continuumTreeTranslation root (fun i => J.dist i root) p
    (renormalizedAnchorParent_decreases J hJ root) fwd 0 (fun i => -x (k i)) off
  fun i l => y i l + Z i

/-- The placed blocks depend measurably on the incoming positions and the
selected line displacements. -/
theorem nativePositionHistoryPlacement_measurable
    {r q t : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1)) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin H.1.val.toList.length → ℝ × ℝ
    Measurable (fun p : Y × X => nativePositionHistoryPlacement A pick H root p.1 p.2) := by
  intro Y X
  have hy (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) :
      Measurable (fun p : Y × X => p.1 i l) := by
    exact (measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro l
  unfold nativePositionHistoryPlacement
  refine (hy i l).add ?_
  apply continuumTreeTranslation_measurable _ _ _ _ _ _ measurable_const
  · intro k
    exact ((measurable_pi_apply _).comp measurable_snd).neg
  · intro k
    exact (hy _ _).sub (hy _ _)

/-- A connected history of the two-sector recursion on explicit retained
occurrence labels. Geometry supplies the covariance, tree translation
measure and output pin. The same field and source placements are used
in both instances. -/
@[expose] noncomputable def nativePositionPlacedHistoryRow
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (geometry : NativePositionShellGeometry)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) :
    VectorMeasure ((Fin t ⊕ Fin m) → ℝ × ℝ) ℂ :=
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin H.1.val.toList.length → ℝ × ℝ
  let shifted (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let pos (p : Y × X) (k : Σ i, Fin (f i)) := shifted p k.1 (.inl k.2)
  nativePositionConnectedHistoryRow geometry A H.1.val H.2.val χ ψ
    (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
    (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)
    anchor
    (fun p i => pos p (pick (.inl i)))
    (fun p i => pos p (pick (.inr (.inl i))))
    (fun p => Sum.elim (fun i => pos p (pick (.inr (.inr i))))
      (fun l => shifted p (keepSource l).1 (.inr (keepSource l).2)))
    (referenceUV_coefficientProduct U) factor

/-- The common placed history is linear in its scalar coefficient,
including the rooted logarithm factorial and input field factors. -/
theorem nativePositionPlacedHistoryRow_factor
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (geometry : NativePositionShellGeometry)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) :
    nativePositionPlacedHistoryRow geometry A pick H root χ ψ dirs keepSource anchor U factor =
      factor • nativePositionPlacedHistoryRow geometry A pick H root χ ψ dirs keepSource anchor U 1 := by
  unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow pinnedHistoryPushforward
  rw [← VectorMeasure.map_smul, ← MeasureTheory.withDensityᵥ_smul]
  dsimp only
  congr 2
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, one_mul]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
