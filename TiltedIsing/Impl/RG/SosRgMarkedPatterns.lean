-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMarkedInputSixClassNode
public import TiltedIsing.Impl.RG.HmsosRgPatternBridge
import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBoundsSixClassTranslation
import TiltedIsing.Impl.RG.MarkedWitnessEntropy

/-! # The fixed-label SOS marks on the generic torus carrier -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Filter Topology
open scoped Classical
noncomputable section

/-- The physical fixed-label SOS family, counted without duplicates on the RG torus. -/
def sosRgMarkedPatterns (β : ℝ) {n a b : ℕ+} (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b) : Finset (RGTorusPattern T) :=
  Finset.univ.filter fun P =>
    periodicTilePattern n a b (hmsosRgPattern T n a b hL P.val) ∈
      sosMarkedInput_sixClassFamily_node β n a b

theorem mem_sosRgMarkedPatterns {β : ℝ} {n a b : ℕ+} {T : RGTorusShape}
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b) (P : RGTorusPattern T) :
    P ∈ sosRgMarkedPatterns β T hL ↔
      periodicTilePattern n a b (hmsosRgPattern T n a b hL P.val) ∈
        sosMarkedInput_sixClassFamily_node β n a b := by
  simp [sosRgMarkedPatterns]

theorem sosRgMarkedPatterns_size {β : ℝ} {n a b : ℕ+} {T : RGTorusShape}
    {hL : rgPeriodLattice T.basis = diagonalLattice n a b} {P : RGTorusPattern T}
    (hP : P ∈ sosRgMarkedPatterns β T hL) :
    historyBudget β ≤ (rgTorusPatternSize P : ℝ) := by
  have hs := ((mem_sosRgMarkedPatterns hL P).mp hP).1
  rw [periodicTilePattern_card_black (hmsosRgPattern_black T n a b hL P.val),
    hmsosRgPattern_card] at hs
  exact hs

private theorem sosMarkedInput_translate (β : ℝ) (n a b : ℕ+)
    (W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n a b))))
    (hW : W ∈ sosMarkedInput_sixClassFamily_node β n a b) (t : HexCoord) :
    W.image (Sym2.map (canonicalVertexTranslation n a b t)) ∈
      sosMarkedInput_sixClassFamily_node β n a b := by
  obtain ⟨hsize, root, p, hp, ho⟩ := hW
  let q := hmsosRgSixClassTranslatePresentation p t
  let V := W.image (Sym2.map (canonicalVertexTranslation n a b t))
  have hq : q.tiles = V := by
    change periodicTilePattern n a b
      (canonicalPatternTranslation t (p.physicalSubpattern p.tiles)) = _
    rw [hmsosRgSixClass_periodicTilePattern_translate,
      p.physicalSubpattern_pattern p.tiles (Finset.Subset.refl _), hp]
  have hs : W.card = V.card := q.size_eq.symm.trans (congrArg Finset.card hq)
  change historyBudget β ≤ V.card ∧ _
  rw [← hs]
  refine ⟨hsize, _, q, hq, ?_⟩
  change p.orientations = _
  exact ho

theorem sosRgMarkedPatterns_translation {β : ℝ} {n a b : ℕ+} {T : RGTorusShape}
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b) (P Q : RGTorusPattern T)
    (hPQ : rgTorusTranslationRelated T P Q) :
    P ∈ sosRgMarkedPatterns β T hL ↔ Q ∈ sosRgMarkedPatterns β T hL := by
  obtain ⟨t, ht⟩ := hmsosRgPattern_translation T n a b hL P Q hPQ
  let W := hmsosRgPattern T n a b hL P.val
  let V := hmsosRgPattern T n a b hL Q.val
  have hforward : periodicTilePattern n a b V =
      (periodicTilePattern n a b W).image (Sym2.map (canonicalVertexTranslation n a b t)) := by
    change periodicTilePattern n a b (hmsosRgPattern T n a b hL Q.val) = _
    rw [ht, hmsosRgSixClass_periodicTilePattern_translate]
  have hback : periodicTilePattern n a b W =
      (periodicTilePattern n a b V).image (Sym2.map (canonicalVertexTranslation n a b (-t))) := by
    have h : canonicalPatternTranslation (-t) V = W := by
      dsimp only [V, W]
      rw [ht, canonicalPatternTranslation_inverse]
    rw [← hmsosRgSixClass_periodicTilePattern_translate, h]
  rw [mem_sosRgMarkedPatterns, mem_sosRgMarkedPatterns]
  change periodicTilePattern n a b W ∈ _ ↔ periodicTilePattern n a b V ∈ _
  exact ⟨fun h => hforward ▸ sosMarkedInput_translate β n a b _ h t,
    fun h => hback ▸ sosMarkedInput_translate β n a b _ h (-t)⟩

theorem sosRgMarkedPatterns_count :
    ∃ c : ℝ, 0 < c ∧ ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+},
        historyRadius β ≤ c * flatTorusSystole n a b →
        ∀ (T : RGTorusShape) (hL : rgPeriodLattice T.basis = diagonalLattice n a b)
          (x : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ),
        ((rgTorusRootedPatterns T x m (fun P => P ∈ sosRgMarkedPatterns β T hL)).ncard : ℝ) ≤
          Real.exp (rate β * m) := by
  obtain ⟨C, c, _, hc, h⟩ := rootedMarkedWitnesses_uniformEntropy
  let rate := markedWitnessUniformRate C c sosMarkedWitnessConstant
  obtain ⟨hr, h⟩ := h sosMarkedWitnessConstant sosMarkedWitnessConstant_properties.1.le
  refine ⟨c, hc, rate, hr, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with β h hβ
  intro n a b hsys T hL x m
  let S := rgTorusRootedPatterns T x m (fun P => P ∈ sosRgMarkedPatterns β T hL)
  change (S.ncard : ℝ) ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨P, hP⟩ := hS
    have hB := sosRgMarkedPatterns_size hP.2.1
    rw [hP.1] at hB
    have hm : 0 < m := by exact_mod_cast (historyBudget_pos hβ).trans_le hB
    let f : S → rootedMarkedWitnesses sosMarkedWitnessConstant β n a b m
        (rgQuotientVertexEquiv hL x) := fun Q => by
      let V := hmsosRgPattern T n a b hL Q.val.val
      refine ⟨periodicTilePattern n a b V, ?_, ?_, ?_⟩
      · exact sosMarkedInput_sixClassFamily_subset_envelope β n a b
          ((mem_sosRgMarkedPatterns hL Q.val).mp Q.property.2.1)
      · rw [periodicTilePattern_card_black (hmsosRgPattern_black T n a b hL Q.val.val),
          hmsosRgPattern_card]
        exact Q.property.1
      · letI sosMarkedQuotientVertexDecidableEq :
            DecidableEq (QuotientHexVertex (diagonalLattice n a b)) := Classical.decEq _
        have hs : rgQuotientVertexEquiv hL x ∈ periodicPatternSupport n a b V := by
          dsimp only [V]
          rw [hmsosRgPattern_support]
          exact Finset.mem_image.mpr ⟨x, Q.property.2.2, rfl⟩
        simpa only [periodicTilePattern_support] using hs
    have hf : Function.Injective f := by
      intro Q R he
      apply Subtype.ext
      apply Subtype.ext
      apply hmsosRgPattern_injective T n a b hL
      exact periodicTilePattern_injective_black (hmsosRgPattern_black T n a b hL Q.val.val)
        (hmsosRgPattern_black T n a b hL R.val.val) (congrArg Subtype.val he)
    obtain ⟨hfin, hc⟩ := h n a b ⟨m, hm⟩ (rgQuotientVertexEquiv hL x) hsys hB
    letI finiteRootedWitnesses :
        Finite (rootedMarkedWitnesses sosMarkedWitnessConstant β n a b m
          (rgQuotientVertexEquiv hL x)) := hfin
    rw [← Nat.card_coe_set_eq]
    exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans hc
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty, Nat.cast_zero]
    exact Real.exp_nonneg _

end
end TiltedIsing.Impl.RG
