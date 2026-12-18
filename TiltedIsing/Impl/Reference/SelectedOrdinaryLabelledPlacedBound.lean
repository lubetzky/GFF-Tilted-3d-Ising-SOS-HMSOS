-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledSection
public import TiltedIsing.Impl.Reference.LabelledPlacementChart
public import TiltedIsing.Impl.Reference.LabelledHistoryDifferenceMass
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Incoming spatial mass of the actual labelled history on its torus chart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann

/-- The signed density of one labelled torus history has an incoming-radius
weighted section bound on the central tree chart. The scale power charges
exactly the derivatives on the contracted slots. -/
theorem selectedOrdinaryLabelledPlacement_chartSection_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ {L : ℝ}, 0 < L →
        ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {r q n m : ℕ} {f : Fin (r+1) → ℕ}
          (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)) (E : Fin n → GeneratorSpace m)
          (a : Finset (Fin (2*m)))
          (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
          (hb : A.blackVertex = fun i => (pick (.inl i)).1)
          (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
          (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
          (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ)
          (anchor : Fin n ⊕ Fin 0) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
          (∀ i l, (dirs i l).length ≤ 2) →
          let T := (c/2)*L
          ∀ [Fact (0 < T)] [Fact (0 < R*T)]
          (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (M : ℝ), 0 ≤ M →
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
          let out (x : Fin S.toList.length → ℝ × ℝ) : (Fin n ⊕ Fin 0) → ℝ × ℝ :=
            Sum.elim (fun l => pos (input x) (pick (.inr (.inr l)))) Fin.elim0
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
  intro i g j D c R hz L hL κ hκ hκ' r q n m f A E a pick hb hw H root y anchor χ ψ dirs hd
    T _ _ F M hM hF S J hJ I p k b w off fwd Z pos input out bk wk d e μ
  have hchart := labelledPlacementChart_displacements_and_weight T R κ hκ A pick hb hw H root y anchor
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
