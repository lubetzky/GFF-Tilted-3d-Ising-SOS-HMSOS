-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledPlacedBound
public import TiltedIsing.Impl.Reference.LabelledPlacementChart
import TiltedIsing.Impl.Reference.ContinuumPlacedHistory
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # The native labelled tree chart with retained source addresses -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann

/-- Reconstruct positions from the selected white-minus-black
displacements. Both the density and the retained torus test use the
same chart and the incoming spatial envelope. Source slots are carried
by their vertex translation and never enter the contraction displacements. -/
theorem nativeLabelledPlacementChart_retainedSources
    {r q n m : ℕ} {f src : Fin (r+1) → ℕ} (T R κ : ℝ) (hκ : 0 ≤ κ)
    [Fact (0 < T)] [Fact (0 < R*T)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (hb : A.blackVertex = fun i => (pick (.inl i)).1)
    (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin m) :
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
    let out (x : Fin S.toList.length → ℝ × ℝ) : (Fin n ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun l => pos (input x) (pick (.inr (.inr l))))
        (fun l => y (keepSource l).1 (.inr (keepSource l).2) + Z (input x) (keepSource l).1)
    (∀ x h, pos (input x) (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)))) -
      pos (input x) (pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val h))) = x h) ∧
    ∀ (F : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ) (M : ℝ), 0 ≤ M →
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
    let b' (i : Fin q) : Σ k, Fin (f k) ⊕ Fin (src k) :=
      ⟨(pick (.inl i)).1, .inl (pick (.inl i)).2⟩
    let w' (i : Fin q) : Σ k, Fin (f k) ⊕ Fin (src k) :=
      ⟨(pick (.inr (.inl i))).1, .inl (pick (.inr (.inl i))).2⟩
    have slots := planarHistory_parentLineSlots root S H.1.property
      b' w' A.blackVertex A.whiteVertex hb hw H.2
    dsimp only at slots
    choose a f' fw hblack hwhite using slots
    have hdisplacement (i : I) :
        (if fw i then (y i.val (f' i) + Z v i.val) - (y (p i) (a i) + Z v (p i))
         else (y (p i) (a i) + Z v (p i)) - (y i.val (f' i) + Z v i.val)) = v i := by
      let Fpos (k : Σ k, Fin (f k) ⊕ Fin (src k)) := y k.1 k.2 + Z v k.1
      have h := hδ v i
      change Fpos (b' (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i))) -
        Fpos (w' (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))) = v i at h
      rw [hblack i, hwhite i] at h
      cases hi : fw i <;> simpa only [hi, Bool.false_eq_true, ite_false, ite_true, Fpos] using h
    let outSlots : Fin n ⊕ Fin m → Σ k, Fin (f k) ⊕ Fin (src k) :=
      Sum.elim (fun l => ⟨(pick (.inr (.inr l))).1, .inl (pick (.inr (.inr l))).2⟩)
        (fun l => ⟨(keepSource l).1, .inr (keepSource l).2⟩)
    have hrank (i : Fin (r+1)) (hi : i ≠ root) : J.dist root root < J.dist i root := by
      rw [SimpleGraph.dist_self]
      exact hJ.pos_dist_of_ne hi
    letI : Nonempty (Fin n ⊕ Fin m) := ⟨anchor⟩
    have h := referencePlanar_scaledWrappedTest_le_tree_of_torusInputs
      T R κ hκ root (fun i => J.dist i root) hrank p
      (renormalizedAnchorParent_decreases J hJ root) y (Z v) outSlots a f' fw anchor F M hM₀ hM
    dsimp only at h
    simp_rw [hdisplacement] at h
    have hOut : (fun l => y (outSlots l).1 (outSlots l).2 + Z v (outSlots l).1) =
        Sum.elim (fun l => pos v (pick (.inr (.inr l))))
          (fun l => y (keepSource l).1 (.inr (keepSource l).2) + Z v (keepSource l).1) := by
      funext l
      cases l with
      | inl l => rfl
      | inr l => rfl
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

/-- The signed density of one labelled torus history has an incoming-radius
weighted section bound on the central tree chart. The scale power charges
exactly the derivatives on the contracted slots. Retained source slots
enter the incoming and outgoing spatial weights without becoming Wick slots. -/
theorem selectedLabelledPlacement_chartSection_retainedSources_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ {L : ℝ}, 0 < L →
        ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {r q n m s : ℕ} {f src : Fin (r+1) → ℕ}
          (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)) (E : Fin n → GeneratorSpace m)
          (a : Finset (Fin (2*m)))
          (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
          (hb : A.blackVertex = fun i => (pick (.inl i)).1)
          (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
          (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
          (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
          (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin s) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
          (∀ i l, (dirs i l).length ≤ 2) →
          let T := (c/2)*L
          ∀ [Fact (0 < T)] [Fact (0 < R*T)]
          (F : ((Fin n ⊕ Fin s) → ℝ × ℝ) → ℂ) (M : ℝ), 0 ≤ M →
          (∀ z, ‖F z‖ₑ ≤ ENNReal.ofReal M *
            referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l)) →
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
          let out (x : Fin S.toList.length → ℝ × ℝ) : (Fin n ⊕ Fin s) → ℝ × ℝ :=
            Sum.elim (fun l => pos (input x) (pick (.inr (.inr l))))
              (fun l => y (keepSource l).1 (.inr (keepSource l).2) + Z (input x) (keepSource l).1)
          let bk (h : Fin q) := pick (.inl h)
          let wk (h : Fin q) := pick (.inr (.inl h))
          let d (h : Fin q) := dirs (bk h).1 (bk h).2
          let e (h : Fin q) := dirs (wk h).1 (wk h).2
          let μ := (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))
          (∫⁻ x, ‖F (referenceUV_wrapReanchor T anchor (out x)) *
            referenceUV_markedDensity A id id E
              (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
                (pos (input x) ∘ bk) (pos (input x) ∘ wk) d e)
              a S H.2.val‖ₑ ∂Measure.pi (fun _ : Fin S.toList.length => μ)) ≤
            ((ENNReal.ofReal M * ∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l)) *
              ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ n E)‖ₑ) *
              (ENNReal.ofReal (B/R)^S.toList.length *
                ENNReal.ofReal (((384/Real.pi^2)*R)^(q-S.toList.length)) *
                ENNReal.ofReal ((2*R)^((∑ h, (d h).length) + (∑ h, (e h).length)))) := by
  obtain ⟨B, κ₀, hB, hκ₀, hSection⟩ :=
    selectedOrdinaryLabelledPlacement_weightedSection_le_of_displacements P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D c R hz L hL κ hκ hκ' r q n m s f src A E a pick hb hw H root y keepSource anchor χ ψ dirs hd
    T _ _ F M hM hF S J hJ I p k b w off fwd Z pos input out bk wk d e μ
  have hchart := nativeLabelledPlacementChart_retainedSources T R κ hκ A pick hb hw H root y keepSource anchor
  exact hSection i g j hz hL κ hκ hκ' A E a S H.2.val χ ψ d e
    (fun h => by
      have h₁ := hd (bk (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).1
        (bk (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).2
      have h₂ := hd (wk (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).1
        (wk (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).2
      exact Nat.add_le_add h₁ h₂)
    (fun x => pos (input x) ∘ bk) (fun x => pos (input x) ∘ wk) hchart.1
    (fun x => F (referenceUV_wrapReanchor T anchor (out x)))
    (ENNReal.ofReal M * ∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l))
    (hchart.2 F M hM hF)

end TiltedIsing.Impl.Reference.Packet7R1
