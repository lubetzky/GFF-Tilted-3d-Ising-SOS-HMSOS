-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
public import TiltedIsing.Impl.RG.ReferencePlanarTorusInputWeight
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
public import TiltedIsing.Impl.Reference.ContinuumOrientedPlacement
import TiltedIsing.Impl.Reference.ContinuumPlacedHistory
import Mathlib.Tactic

/-! # Central displacement chart and its spatial test envelope -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Reconstruct positions from the selected white-minus-black
displacements. Both the density and the retained torus test use the
same chart, and the spatial envelope stays at the incoming radius. -/
theorem labelledPlacementChart_displacements_and_weight
    {r q n : ℕ} {f : Fin (r+1) → ℕ} (T R κ : ℝ) (hκ : 0 ≤ κ)
    [Fact (0 < T)] [Fact (0 < R*T)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (hb : A.blackVertex = fun i => (pick (.inl i)).1)
    (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ)
    (anchor : Fin n ⊕ Fin 0) :
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
      (fun e => e.1.2) S
    let hJ := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J hJ root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let off (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let Z (v : I → ℝ × ℝ) :=
      continuumTreeTranslation root (fun i => J.dist i root) p
        (renormalizedAnchorParent_decreases J hJ root) fwd 0 v off
    let pos (v : I → ℝ × ℝ) (k : Σ i, Fin (f i)) := y k.1 (.inl k.2) + Z v k.1
    let input (x : Fin S.toList.length → ℝ × ℝ) (i : I) := -x (k i)
    let out (x : Fin S.toList.length → ℝ × ℝ) : (Fin n ⊕ Fin 0) → ℝ × ℝ :=
      Sum.elim (fun l => pos (input x) (pick (.inr (.inr l)))) Fin.elim0
    (∀ x h, pos (input x) (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)))) -
      pos (input x) (pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val h))) = x h) ∧
    ∀ (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (M : ℝ), 0 ≤ M →
      (∀ z, ‖F z‖ₑ ≤ ENNReal.ofReal M *
        referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l)) →
      ∀ x, ‖F (referenceUV_wrapReanchor T anchor (out x))‖ₑ ≤
        (ENNReal.ofReal M * ∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l)) *
        ∏ h : Fin S.toList.length,
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x h) 0) := by
  classical
  intro S J hJ I p k b w off fwd Z pos input out
  have hδ (v : I → ℝ × ℝ) (i : I) : pos v (b i) - pos v (w i) = v i := by
    have hEnds : ((b i).1 = i.val ∧ (w i).1 = p i) ∨
        ((b i).1 = p i ∧ (w i).1 = i.val) := by
      have h := Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root
        A.blackVertex A.whiteVertex H.2 i)
      simpa only [hb, hw, b, w] using h
    have he := continuumTreeTranslation_difference root (fun i => J.dist i root) p
      (renormalizedAnchorParent_decreases J hJ root) fwd 0 v off i
    change (if fwd i then Z v i.val + (off i - Z v (p i))
      else Z v (p i) + (off i - Z v i.val)) = _ at he
    rcases hEnds with ⟨hb',hw'⟩ | ⟨hb',hw'⟩
    · have hf : fwd i = true := by simp [fwd, hb']
      simp [hf] at he
      calc
        _ = Z v i.val + (off i - Z v (p i)) := by
          simp only [pos, hb', hw', off]
          abel
        _ = _ := he
    · have hn : (b i).1 ≠ i.val := hb'.trans_ne (renormalizedAnchorParent_adj J hJ root i).ne.symm
      have hf : fwd i = false := decide_eq_false_iff_not.mpr hn
      simp [hf] at he
      calc
        _ = Z v (p i) + (off i - Z v i.val) := by
          simp only [pos, hb', hw', off]
          abel
        _ = _ := he
  constructor
  · intro x h
    have he := hδ (input x) (k.symm h)
    change _ - _ = -x (k (k.symm h)) at he
    simp only [b, w, k.apply_symm_apply] at he
    rw [← neg_sub, he, neg_neg]
  · intro F M hM₀ hM x
    let v := input x
    have hW (v : ℝ × ℝ) :
        referenceUV_steinerEdgeWeight κ (R • -v) 0 =
          referenceUV_steinerEdgeWeight κ (R • v) 0 := by
      simp [referenceUV_steinerEdgeWeight]
    let b' (i : Fin q) : Σ k, Fin (f k) ⊕ Fin 0 :=
      ⟨(pick (.inl i)).1, .inl (pick (.inl i)).2⟩
    let w' (i : Fin q) : Σ k, Fin (f k) ⊕ Fin 0 :=
      ⟨(pick (.inr (.inl i))).1, .inl (pick (.inr (.inl i))).2⟩
    have slots := planarHistory_parentLineSlots root S H.1.property
      b' w' A.blackVertex A.whiteVertex hb hw H.2
    dsimp only at slots
    choose a f' fw hblack hwhite using slots
    have hdisplacement (i : I) :
        (if fw i then (y i.val (f' i) + Z v i.val) - (y (p i) (a i) + Z v (p i))
         else (y (p i) (a i) + Z v (p i)) - (y i.val (f' i) + Z v i.val)) = v i := by
      let Fpos (k : Σ k, Fin (f k) ⊕ Fin 0) := y k.1 k.2 + Z v k.1
      have h := hδ v i
      change Fpos (b' (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i))) -
        Fpos (w' (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))) = v i at h
      rw [hblack i, hwhite i] at h
      cases hi : fw i <;> simpa only [hi, Bool.false_eq_true, ite_false, ite_true, Fpos] using h
    let outSlots : Fin n ⊕ Fin 0 → Σ k, Fin (f k) ⊕ Fin 0 :=
      Sum.elim (fun l => ⟨(pick (.inr (.inr l))).1, .inl (pick (.inr (.inr l))).2⟩) Fin.elim0
    have hrank (i : Fin (r+1)) (hi : i ≠ root) : J.dist root root < J.dist i root := by
      rw [SimpleGraph.dist_self]
      exact hJ.pos_dist_of_ne hi
    letI : Nonempty (Fin n ⊕ Fin 0) := ⟨anchor⟩
    have h := referencePlanar_scaledWrappedTest_le_tree_of_torusInputs
      T R κ hκ root (fun i => J.dist i root) hrank p
      (renormalizedAnchorParent_decreases J hJ root) y (Z v) outSlots a f' fw anchor F M hM₀ hM
    dsimp only at h
    simp_rw [hdisplacement] at h
    have hOut : (fun l => y (outSlots l).1 (outSlots l).2 + Z v (outSlots l).1) =
        Sum.elim (fun l => pos v (pick (.inr (.inr l)))) Fin.elim0 := by
      funext l
      cases l with
      | inl l => rfl
      | inr l => exact Fin.elim0 l
    rw [hOut] at h
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (mul_nonneg hM₀
      (Finset.prod_nonneg fun _ _ => by unfold referenceUV_steinerWeight; positivity)),
      ENNReal.ofReal_mul hM₀,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerWeight; positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerEdgeWeight; positivity),
      ofReal_norm] at h'
    have hprod :
        (∏ i : I, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • v i) 0)) =
          ∏ h : Fin S.toList.length,
            ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x h) 0) := by
      dsimp [v, input]
      simp_rw [hW]
      exact k.prod_comp (fun h => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x h) 0))
    rw [hprod] at h'
    exact h'

end TiltedIsing.Impl.Reference.Packet7R1
