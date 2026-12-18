-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryReindex
import Mathlib.Tactic

/-! # The absolute rows on equivalent colour enumerations -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The tree history is carried injectively to the other colour
enumerations, keeping its selected line product and absolute residual
integral. Dimensions may differ before identifying the colour blocks
by the supplied equivalences. -/
theorem vacuumPlanar_historyEmbedding_of_colourEquivs
    {q q' : ℕ} {V : Type*} [Fintype V] [LinearOrder V] (S : Finset (ForestPair V))
    (b w : Fin q ≃ Fin q') (vb vw : Fin q' → V) (C : Matrix (Fin q') (Fin q') ℂ) :
    let X := {h // h ∈ compatibleContractionHistories S.toList (vb ∘ b) (vw ∘ w)}
    let Y := {h // h ∈ compatibleContractionHistories S.toList vb vw}
    ∃ E : X ↪ Y, ∀ h : X,
      contractionCovarianceProduct (C.submatrix b w) h.val =
        contractionCovarianceProduct C (E h).val ∧
      ‖outerResidualIntegral S (vb ∘ b) (vw ∘ w) h.val (C.submatrix b w)‖ =
        ‖outerResidualIntegral S vb vw (E h).val C‖ := by
  classical
  have hq : q = q' := by simpa only [Fintype.card_fin] using Fintype.card_congr b
  subst q'
  intro X Y
  have hex (h : X) : ∃ z : Y,
      contractionHistoryBlack z.val = (contractionHistoryBlack h.val).map b ∧
      contractionHistoryWhite z.val = (contractionHistoryWhite h.val).map w ∧
      contractionCovarianceProduct (C.submatrix b w) h.val = contractionCovarianceProduct C z.val ∧
      ‖outerResidualIntegral S (vb ∘ b) (vw ∘ w) h.val (C.submatrix b w)‖ =
        ‖outerResidualIntegral S vb vw z.val C‖ := by
    obtain ⟨z,hb,hw,B,W,hB,hW⟩ :=
      vacuumPlanar_contractionHistory_exists_reindex_residual b.toEmbedding w.toEmbedding h.val
    have hcomp : ContractionHistoryCompatible S.toList (vb ∘ b) (vw ∘ w) h.val :=
      Finset.mem_filter.mp h.property |>.2
    have hz : z ∈ compatibleContractionHistories S.toList vb vw := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [jetKernelOneStep_history_compatible_slots] at hcomp ⊢
      simpa only [hb, hw, List.zipWith_map, Function.comp_def, Equiv.toEmbedding_apply] using hcomp
    refine ⟨⟨z,hz⟩,hb,hw,?_,?_⟩
    · simp only [jetKernelOneStep_history_covariance_slots, hb, hw, List.zipWith_map,
        Matrix.submatrix_apply, Equiv.toEmbedding_apply]
    · exact vacuumPlanar_outerResidualIntegral_norm_eq_of_reindex S b.toEmbedding w.toEmbedding
        vb vw C h.val z B W hB hW
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro h k hfk
    apply Subtype.ext
    apply jetKernelOneStep_history_slots_injective
    refine Prod.ext ?_ ?_
    · apply (List.map_injective_iff.mpr b.injective)
      rw [← (hf h).1, ← (hf k).1, hfk]
    · apply (List.map_injective_iff.mpr w.injective)
      rw [← (hf h).2.1, ← (hf k).2.1, hfk]
  exact ⟨⟨f,hinj⟩,fun h => (hf h).2.2⟩

end TiltedIsing.Impl.RG.Packet3

