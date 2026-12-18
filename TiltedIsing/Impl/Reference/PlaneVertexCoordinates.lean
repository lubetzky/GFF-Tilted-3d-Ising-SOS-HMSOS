-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellPlacement
public import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # Vertex-translation coordinates of a placed history

Step (b1) of the plane readout, piece 2.  The placement of a history in `nativePositionHistoryPlacement`
is parametrized by the selected tree-line displacements `x`.  Its image is also described by the
translations `Z` of the non-root vertices.  The oriented tree coordinates preserve Lebesgue measure,
so every integral over the line displacements of a translation-invariant functional of the placed
positions is an integral over the vertex translations, whatever the tree and the history. -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

section generic

/-- Extend the translations of the non-root vertices by zero at the root. -/
@[expose] def extendTranslation {n : ℕ} (root : Fin (n + 1))
    (Z : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) (j : Fin (n + 1)) : ℝ × ℝ :=
  if hj : j ≠ root then Z ⟨j, hj⟩ else 0

/-- The oriented line displacements of vertex translations (child minus parent, with offsets). -/
@[expose] def orientedLineCoordinates {n : ℕ} (root : Fin (n + 1))
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d Z : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ)
    (i : {i : Fin (n + 1) // i ≠ root}) : ℝ × ℝ :=
  if fwd i then Z i + (d i - extendTranslation root Z (p i))
  else extendTranslation root Z (p i) + (d i - Z i)

/-- Two vertex placements with the same oriented line differences and the same root value agree. -/
theorem placement_unique_of_difference {n : ℕ} (root : Fin (n + 1)) (rank : Fin (n + 1) → ℕ)
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d y : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) (z z' : Fin (n + 1) → ℝ × ℝ)
    (h : ∀ i : {i : Fin (n + 1) // i ≠ root},
      (if fwd i then z i.val + (d i - z (p i)) else z (p i) + (d i - z i.val)) = y i)
    (h' : ∀ i : {i : Fin (n + 1) // i ≠ root},
      (if fwd i then z' i.val + (d i - z' (p i)) else z' (p i) + (d i - z' i.val)) = y i)
    (hroot : z root = z' root) (i : Fin (n + 1)) : z i = z' i := by
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases hi : i = root
    · subst i; exact hroot
    · let k : {i : Fin (n + 1) // i ≠ root} := ⟨i, hi⟩
      have hk := ih (p k) (hp k)
      have e1 := h k
      have e2 := h' k
      change z i = z' i
      cases hf : fwd k
      · rw [hf] at e1 e2
        simp only [Bool.false_eq_true, ite_false] at e1 e2
        have a1 : z i = z (p k) + d k - y k := by rw [← e1]; abel
        have a2 : z' i = z' (p k) + d k - y k := by rw [← e2]; abel
        rw [a1, a2, hk]
      · rw [hf] at e1 e2
        simp only [ite_true] at e1 e2
        have a1 : z i = y k - d k + z (p k) := by rw [← e1]; abel
        have a2 : z' i = y k - d k + z' (p k) := by rw [← e2]; abel
        rw [a1, a2, hk]

/-- The extension of the root-relative positions of a placement is the placement relative to its
root. -/
theorem extendTranslation_sub_root {n : ℕ} (root : Fin (n + 1)) (z : Fin (n + 1) → ℝ × ℝ)
    (j : Fin (n + 1)) :
    extendTranslation root (fun i => z i.val - z root) j = z j - z root := by
  unfold extendTranslation
  by_cases hj : j = root
  · subst j; simp
  · simp [hj]

/-- A placement with oriented line differences `y` has the root-relative translations whose
oriented line coordinates are `y`. -/
theorem orientedLineCoordinates_sub_root {n : ℕ} (root : Fin (n + 1))
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d y : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) (z : Fin (n + 1) → ℝ × ℝ)
    (h : ∀ i : {i : Fin (n + 1) // i ≠ root},
      (if fwd i then z i.val + (d i - z (p i)) else z (p i) + (d i - z i.val)) = y i) :
    orientedLineCoordinates root p fwd d (fun i => z i.val - z root) = y := by
  funext i
  rw [← h i]
  unfold orientedLineCoordinates
  rw [extendTranslation_sub_root]
  cases fwd i <;> simp <;> abel

/-- The oriented line coordinates are injective in the vertex translations. -/
theorem orientedLineCoordinates_injective {n : ℕ} (root : Fin (n + 1)) (rank : Fin (n + 1) → ℕ)
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) :
    Function.Injective (orientedLineCoordinates root p fwd d) := by
  intro Z Z' hZ
  have hrel (W : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) (i : {i : Fin (n + 1) // i ≠ root}) :
      (if fwd i then extendTranslation root W i.val + (d i - extendTranslation root W (p i))
        else extendTranslation root W (p i) + (d i - extendTranslation root W i.val)) =
        orientedLineCoordinates root p fwd d W i := by
    unfold orientedLineCoordinates
    have : extendTranslation root W i.val = W i := by simp [extendTranslation, i.property]
    rw [this]
  have hext := placement_unique_of_difference root rank p hp fwd d
    (orientedLineCoordinates root p fwd d Z) (extendTranslation root Z) (extendTranslation root Z')
    (hrel Z) (by rw [hZ]; exact hrel Z') (by simp [extendTranslation]) 
  funext i
  have := hext i.val
  simpa [extendTranslation, i.property] using this

/-- The oriented line coordinates are measurable. -/
theorem orientedLineCoordinates_measurable {n : ℕ} (root : Fin (n + 1))
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) :
    Measurable (orientedLineCoordinates root p fwd d) := by
  apply Measurable.of_eval
  intro i
  have hext (j : Fin (n + 1)) : Measurable (fun Z : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ =>
      extendTranslation root Z j) := by
    unfold extendTranslation
    by_cases hj : j = root
    · simp [hj]
    · have hj' : j ≠ root := hj
      have : (fun Z : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ => dite (j ≠ root) (fun hj => Z ⟨j, hj⟩) (fun _ => (0 : ℝ × ℝ))) = fun Z => Z ⟨j, hj'⟩ := by
        funext Z; rw [dite_eq_left hj']
      rw [this]
      exact measurable_pi_apply _
  unfold orientedLineCoordinates
  cases fwd i
  · exact (hext _).add (measurable_const.sub (measurable_pi_apply i))
  · exact (measurable_pi_apply i).add (measurable_const.sub (hext _))

/-- The oriented line coordinates preserve Lebesgue measure. -/
theorem orientedLineCoordinates_measurePreserving {n : ℕ} (root : Fin (n + 1))
    (rank : Fin (n + 1) → ℕ) (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) :
    MeasurePreserving (orientedLineCoordinates root p fwd d)
      (Measure.pi fun _ : {i : Fin (n + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ)))
      (Measure.pi fun _ : {i : Fin (n + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ))) := by
  have : (volume : Measure (ℝ × ℝ)).IsNegInvariant := inferInstance
  exact referencePlanar_measurePreserving_orientedTreeCoordinates (volume : Measure (ℝ × ℝ))
    root 0 rank hr p hp d fwd

/-- Change of variables from the oriented line coordinates to the vertex translations. -/
theorem integral_orientedLineCoordinates {n : ℕ} (root : Fin (n + 1))
    (rank : Fin (n + 1) → ℕ) (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ({i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) → E) :
    ∫ w, G w ∂Measure.pi (fun _ : {i : Fin (n + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ))) =
      ∫ Z, G (orientedLineCoordinates root p fwd d Z)
        ∂Measure.pi (fun _ : {i : Fin (n + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ))) := by
  have hemb : MeasurableEmbedding (orientedLineCoordinates root p fwd d) :=
    (orientedLineCoordinates_measurable root p fwd d).measurableEmbedding
      (orientedLineCoordinates_injective root rank p hp fwd d)
  exact ((orientedLineCoordinates_measurePreserving root rank hr p hp fwd d).integral_comp hemb G).symm

/-- Reindexing and negating the line displacements preserves Lebesgue measure. -/
theorem integral_neg_reindex {ι : Type*} [Fintype ι] {m : ℕ} (k : ι ≃ Fin m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : (ι → ℝ × ℝ) → E) :
    ∫ x : Fin m → ℝ × ℝ, G (fun i => -x (k i)) ∂Measure.pi (fun _ : Fin m => (volume : Measure (ℝ × ℝ))) =
      ∫ w, G w ∂Measure.pi (fun _ : ι => (volume : Measure (ℝ × ℝ))) := by
  have hneg : MeasurePreserving (MeasurableEquiv.neg (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_neg _
  have h := measurePreserving_arrowCongr' (fun _ : Fin m => (volume : Measure (ℝ × ℝ)))
    (fun _ : ι => (volume : Measure (ℝ × ℝ))) k.symm (MeasurableEquiv.neg (ℝ × ℝ))
    (fun _ => hneg)
  exact h.integral_comp' G

/-- The tree placement of oriented line coordinates is the extension of the vertex translations,
up to the value at the root. -/
theorem continuumTreeTranslation_orientedLineCoordinates {n : ℕ} (root : Fin (n + 1))
    (rank : Fin (n + 1) → ℕ) (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d Z : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) (i : Fin (n + 1)) :
    continuumTreeTranslation root rank p hp fwd 0 (orientedLineCoordinates root p fwd d Z) d i =
      extendTranslation root Z i +
        continuumTreeTranslation root rank p hp fwd 0 (orientedLineCoordinates root p fwd d Z) d root := by
  set z := continuumTreeTranslation root rank p hp fwd 0 (orientedLineCoordinates root p fwd d Z) d
    with hz
  have hdiff (k : {i : Fin (n + 1) // i ≠ root}) :
      (if fwd k then z k.val + (d k - z (p k)) else z (p k) + (d k - z k.val)) =
        orientedLineCoordinates root p fwd d Z k :=
    continuumTreeTranslation_difference root rank p hp fwd 0 _ d k
  have hrel (k : {i : Fin (n + 1) // i ≠ root}) :
      (if fwd k then extendTranslation root Z k.val + (d k - extendTranslation root Z (p k))
        else extendTranslation root Z (p k) + (d k - extendTranslation root Z k.val)) =
        orientedLineCoordinates root p fwd d Z k := by
    unfold orientedLineCoordinates
    have : extendTranslation root Z k.val = Z k := by simp [extendTranslation, k.property]
    rw [this]
  have hshift (k : {i : Fin (n + 1) // i ≠ root}) :
      (if fwd k then (z k.val - z root) + (d k - (z (p k) - z root))
        else (z (p k) - z root) + (d k - (z k.val - z root))) =
        orientedLineCoordinates root p fwd d Z k := by
    rw [← hdiff k]
    cases fwd k <;> simp <;> abel
  have := placement_unique_of_difference root rank p hp fwd d _ (fun j => z j - z root)
    (extendTranslation root Z) hshift hrel (by simp [extendTranslation]) i
  rw [← this]
  abel

/-- Integral of a translation-invariant functional of the tree placement over the line
displacements equals the integral over the vertex translations. -/
theorem integral_continuumTreeTranslation_lineCoordinates {n m : ℕ} (root : Fin (n + 1))
    (rank : Fin (n + 1) → ℕ) (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) (k : {i : Fin (n + 1) // i ≠ root} ≃ Fin m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (Fin (n + 1) → ℝ × ℝ) → E) (hF : ∀ (c : ℝ × ℝ) z, F (fun j => z j + c) = F z) :
    ∫ x : Fin m → ℝ × ℝ, F (continuumTreeTranslation root rank p hp fwd 0 (fun i => -x (k i)) d)
        ∂Measure.pi (fun _ : Fin m => (volume : Measure (ℝ × ℝ))) =
      ∫ Z, F (extendTranslation root Z)
        ∂Measure.pi (fun _ : {i : Fin (n + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ))) := by
  rw [integral_neg_reindex k (fun w => F (continuumTreeTranslation root rank p hp fwd 0 w d)),
    integral_orientedLineCoordinates root rank hr p hp fwd d]
  apply integral_congr_ae
  filter_upwards with Z
  have h := continuumTreeTranslation_orientedLineCoordinates root rank p hp fwd d Z
  have : continuumTreeTranslation root rank p hp fwd 0 (orientedLineCoordinates root p fwd d Z) d =
      fun j => extendTranslation root Z j +
        continuumTreeTranslation root rank p hp fwd 0 (orientedLineCoordinates root p fwd d Z) d root :=
    funext h
  rw [this]
  exact hF _ _

/-- Integrability transfers along the change of variables to oriented line coordinates. -/
theorem integrable_orientedLineCoordinates {n : ℕ} (root : Fin (n + 1))
    (rank : Fin (n + 1) → ℕ) (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ)
    {E : Type*} [NormedAddCommGroup E]
    (G : ({i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) → E) :
    Integrable (fun Z => G (orientedLineCoordinates root p fwd d Z))
        (Measure.pi (fun _ : {i : Fin (n + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ)))) ↔
      Integrable G
        (Measure.pi (fun _ : {i : Fin (n + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ)))) := by
  have hemb : MeasurableEmbedding (orientedLineCoordinates root p fwd d) :=
    (orientedLineCoordinates_measurable root p fwd d).measurableEmbedding
      (orientedLineCoordinates_injective root rank p hp fwd d)
  exact (orientedLineCoordinates_measurePreserving root rank hr p hp fwd d).integrable_comp_emb hemb

/-- Integrability transfers along the reindexing and negation of the line displacements. -/
theorem integrable_neg_reindex {ι : Type*} [Fintype ι] {m : ℕ} (k : ι ≃ Fin m)
    {E : Type*} [NormedAddCommGroup E] (G : (ι → ℝ × ℝ) → E) :
    Integrable (fun x : Fin m → ℝ × ℝ => G (fun i => -x (k i)))
        (Measure.pi (fun _ : Fin m => (volume : Measure (ℝ × ℝ)))) ↔
      Integrable G (Measure.pi (fun _ : ι => (volume : Measure (ℝ × ℝ)))) := by
  have hneg : MeasurePreserving (MeasurableEquiv.neg (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_neg _
  have h := measurePreserving_arrowCongr' (fun _ : Fin m => (volume : Measure (ℝ × ℝ)))
    (fun _ : ι => (volume : Measure (ℝ × ℝ))) k.symm (MeasurableEquiv.neg (ℝ × ℝ))
    (fun _ => hneg)
  exact h.integrable_comp_emb (MeasurableEquiv.arrowCongr' k.symm (MeasurableEquiv.neg (ℝ × ℝ))).measurableEmbedding

/-- Integrability of a translation-invariant functional of the tree placement is the same in the
line displacements and in the vertex translations. -/
theorem integrable_continuumTreeTranslation_lineCoordinates {n m : ℕ} (root : Fin (n + 1))
    (rank : Fin (n + 1) → ℕ) (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (d : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ) (k : {i : Fin (n + 1) // i ≠ root} ≃ Fin m)
    {E : Type*} [NormedAddCommGroup E]
    (F : (Fin (n + 1) → ℝ × ℝ) → E) (hF : ∀ (c : ℝ × ℝ) z, F (fun j => z j + c) = F z) :
    Integrable (fun x : Fin m → ℝ × ℝ =>
        F (continuumTreeTranslation root rank p hp fwd 0 (fun i => -x (k i)) d))
        (Measure.pi (fun _ : Fin m => (volume : Measure (ℝ × ℝ)))) ↔
      Integrable (fun Z => F (extendTranslation root Z))
        (Measure.pi (fun _ : {i : Fin (n + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ)))) := by
  refine (integrable_neg_reindex k
    (fun w => F (continuumTreeTranslation root rank p hp fwd 0 w d))).trans ?_
  refine (integrable_orientedLineCoordinates root rank hr p hp fwd d
    (fun w => F (continuumTreeTranslation root rank p hp fwd 0 w d))).symm.trans ?_
  have hfun : (fun Z => F (continuumTreeTranslation root rank p hp fwd 0
      (orientedLineCoordinates root p fwd d Z) d)) = fun Z => F (extendTranslation root Z) := by
    funext Z
    have h := continuumTreeTranslation_orientedLineCoordinates root rank p hp fwd d Z
    have : continuumTreeTranslation root rank p hp fwd 0 (orientedLineCoordinates root p fwd d Z) d =
        fun j => extendTranslation root Z j +
          continuumTreeTranslation root rank p hp fwd 0 (orientedLineCoordinates root p fwd d Z) d root :=
      funext h
    rw [this]
    exact hF _ _
  rw [hfun]

end generic

/-- The positions of the blocks after translating block `i` by `Z i` (the root block stays put). -/
@[expose] def nativePositionVertexPlacement {r : ℕ} {f src : Fin (r + 1) → ℕ} (root : Fin (r + 1))
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (Z : {i : Fin (r + 1) // i ≠ root} → ℝ × ℝ) :
    ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ :=
  fun i l => y i l + extendTranslation root Z i

/-- Every integral of a translation-invariant functional of a placed history over the selected
line displacements is an integral over the vertex translations. -/
theorem integral_nativePositionHistoryPlacement {r q t : ℕ} {f src : Fin (r + 1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r + 1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) → E)
    (hF : ∀ (c : ℝ × ℝ) pos, F (fun i l => pos i l + c) = F pos) :
    ∫ x, F (nativePositionHistoryPlacement A pick H root y x)
        ∂Measure.pi (fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))) =
      ∫ Z, F (nativePositionVertexPlacement root y Z)
        ∂Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ))) := by
  classical
  have hJ := (wickSpanningTrees_isTree H.1.property).connected
  have hr : ∀ i : Fin (r + 1), i ≠ root →
      (forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1) (fun e => e.1.2)
        H.1.val).dist root root <
      (forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1) (fun e => e.1.2)
        H.1.val).dist i root := by
    intro i hi
    rw [SimpleGraph.dist_self]
    exact Nat.pos_of_ne_zero fun h0 =>
      (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).elim hi
        (fun hn => hn (hJ.preconnected i root))
  unfold nativePositionHistoryPlacement
  dsimp only
  exact integral_continuumTreeTranslation_lineCoordinates root _ hr _ _ _ _ _
    (fun z => F (fun i l => y i l + z i)) (fun c z => by
      have e : (fun i l => y i l + (z i + c)) = (fun i l => (y i l + z i) + c) := by
        funext i l; exact (add_assoc _ _ _).symm
      change F (fun i l => y i l + (z i + c)) = F (fun i l => y i l + z i)
      rw [e]; exact hF c _)

/-- Integrability of a translation-invariant functional of a placed history is the same in the
line displacements and in the vertex translations. -/
theorem integrable_nativePositionHistoryPlacement {r q t : ℕ} {f src : Fin (r + 1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r + 1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    {E : Type*} [NormedAddCommGroup E]
    (F : (∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) → E)
    (hF : ∀ (c : ℝ × ℝ) pos, F (fun i l => pos i l + c) = F pos) :
    Integrable (fun x => F (nativePositionHistoryPlacement A pick H root y x))
        (Measure.pi (fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))) ↔
      Integrable (fun Z => F (nativePositionVertexPlacement root y Z))
        (Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ)))) := by
  classical
  have hJ := (wickSpanningTrees_isTree H.1.property).connected
  have hr : ∀ i : Fin (r + 1), i ≠ root →
      (forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1) (fun e => e.1.2)
        H.1.val).dist root root <
      (forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1) (fun e => e.1.2)
        H.1.val).dist i root := by
    intro i hi
    rw [SimpleGraph.dist_self]
    exact Nat.pos_of_ne_zero fun h0 =>
      (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).elim hi
        (fun hn => hn (hJ.preconnected i root))
  unfold nativePositionHistoryPlacement
  dsimp only
  exact integrable_continuumTreeTranslation_lineCoordinates root _ hr _ _ _ _ _
    (fun z => F (fun i l => y i l + z i)) (fun c z => by
      have e : (fun i l => y i l + (z i + c)) = (fun i l => (y i l + z i) + c) := by
        funext i l; exact (add_assoc _ _ _).symm
      change F (fun i l => y i l + (z i + c)) = F (fun i l => y i l + z i)
      rw [e]; exact hF c _)

end TiltedIsing.Impl.Reference.Packet7R1
