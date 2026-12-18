-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedSelectedLines
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows

/-! # Mixed selected-line price on the original Wick histories -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- In the original BBF edge list the parent indices of the ordinary
vertices select exactly the integrated lines. All other selected lines
pay their pointwise covariance price. -/
theorem stagedMixedHistorySelectedLines_lintegral_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L),
        let D := packet7C3SelectedChart P i
        let r := ((2 : ℝ)^j)⁻¹
        let T := (packet7InitialRadius D / 2) * L
        letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        ‖z‖ ≤ 1 / 2 → 1 ≤ r * L →
        ∀ {m q p : ℕ} (b w : Fin q → Fin (m + 1))
          (H : JetKernelOneStepWickHistories b w) (root : Fin (m + 1))
          (o : Fin p ↪ {v : Fin (m + 1) // v ≠ root}),
          let S := H.1.val
          let k := o.trans (jetKernelOneStepParentLineIndex S H.1.property root).toEmbedding
          let b' := jetKernelOneStepHistoryBlackEmbedding H.2.val
          let w' := jetKernelOneStepHistoryWhiteEmbedding H.2.val
          ∀ (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)),
          let δ l := (d (b' l)).length + (e (w' l)).length
          (∀ l, δ l ≤ 4) →
          let ov : Fin p ↪ Fin (m + 1) := o.trans (Function.Embedding.subtype _)
          let sh (x : Fin p → ReferenceUVSquareTorus T) v :=
            referenceUV_squareCellLift T (stagedOrdinaryShift ov x v)
          let C (x : Fin p → ReferenceUVSquareTorus T) :=
            torusCovarianceAtRatio D z j L χ ψ (fun l => u l + sh x (b l)) (fun l => v l + sh x (w l)) d e
          (∫⁻ x : Fin p → ReferenceUVSquareTorus T, ‖contractionCovarianceProduct (C x) H.2.val‖ₑ
            ∂Measure.pi (fun _ : Fin p => volume)) ≤
            (∏ l ∈ Finset.univ.filter (fun l => l ∉ Set.range k),
              ENNReal.ofReal (((384 / Real.pi ^ 2) * r) * (2 * r) ^ δ l)) *
            ∏ a, ENNReal.ofReal (B * r ^ δ (k a) / r) := by
  classical
  obtain ⟨B, hB, hLine⟩ := stagedMixedSelectedLines_lintegral_le_atRatio P
  refine ⟨B, hB, ?_⟩
  intro i z j L hL D r T hz hSide m q p b w H root o S k b' w' χ ψ u v d e δ hδ ov sh C
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let graph := forestEdgeSetGraph (fun e : ForestPair (Fin (m + 1)) => e.1.1)
    (fun e => e.1.2) S
  let hGraph := (wickSpanningTrees_isTree H.1.property).connected
  let par (a : Fin p) := renormalizedAnchorParent graph hGraph root (o a)
  let rank (a : Fin (m + 1)) := graph.dist a root
  have hRank (a : Fin p) : rank (par a) < rank (ov a) :=
    renormalizedAnchorParent_decreases graph hGraph root (o a)
  have hEnds (a : Fin p) :
      (b (b' (k a)) = ov a ∧ w (w' (k a)) = par a) ∨
      (b (b' (k a)) = par a ∧ w (w' (k a)) = ov a) :=
    Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root b w H.2 (o a))
  have hBound := hLine i z j L hL hz hSide ov k (b ∘ b') (w ∘ w') par rank hRank hEnds
    (χ ∘ b') (ψ ∘ w') (u ∘ b') (v ∘ w') (d ∘ b') (e ∘ w') hδ
  refine le_trans (le_of_eq ?_) hBound
  apply lintegral_congr
  intro x
  simp_rw [← ofReal_norm]
  rw [jetKernelOneStep_history_covariance_prod, Complex.norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  exact Finset.prod_congr rfl fun l _ => by
    simp only [C, sh, b', w', Function.comp_apply]
    rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
