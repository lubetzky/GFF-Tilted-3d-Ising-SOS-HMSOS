-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareRawTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import Mathlib.Tactic

/-! # Prepared higher-degree unary contours at shell one -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem barePrepared_highSymbol (z : ℝ) (P : TreeWords) {d : ℕ} (hd : 2 ≤ d)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    TreeWords.symbol (P.flatMap (prepareWord z)) d γ k =
      rescaleEven z d * TreeWords.symbol P d γ k := by
  classical
  induction P with
  | nil => simp [TreeWords.symbol]
  | cons M P ih =>
    have hM : (prepareWord z M).symbol d γ k =
        rescaleEven z d * TreeWords.symbol [M] d γ k := by
      by_cases h : M.1 = d
      · rcases M with ⟨v, W⟩
        change v = d at h
        subst v
        obtain ⟨q, rfl⟩ : ∃ q, d = q + 2 := ⟨d - 2, by omega⟩
        simp [prepareWord, TreeWords.symbol, mul_assoc]
      · have hR : ((prepareWord z M).symbol d γ) k = 0 := by
          unfold TreeWords.symbol
          apply List.sum_eq_zero
          intro c hc
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hc
          exact dite_eq_right (by rw [prepareWord_mem_degree hB]; exact h)
        rw [hR]
        simp [TreeWords.symbol, h]
    have hp := TreeWords.symbol_append_eq (prepareWord z M) (P.flatMap (prepareWord z)) d γ k
    have hP := TreeWords.symbol_append_eq ([M] : TreeWords) P d γ k
    rw [List.flatMap_cons, hp, hM, ih, ← mul_add]
    congr 1
    exact hP.symm

private theorem bareUnary_prepared_highSymbol (a z : ℝ) (e : BareEndpoint)
    {d : ℕ} (hd : d < e.degree) (hHigh : 2 ≤ d) (w : ℝ)
    (p : ShellTree.Positions 0 ⟨0, fun _ => e⟩)
    (γ : Fin (2 * (d + 1)) → Fin 4) :
    TreeWords.symbol ((ShellTree.words a 0 (fun _ => (w, 0)) ⟨0, fun _ => e⟩ 0 p).flatMap
      (prepareWord z)) d γ =
      fun k => rescaleEven z d * topPlacementFastSymbol a (fun _ : Fin 1 => e)
        (fun i : Fin 0 => Fin.elim0 i) d γ k := by
  funext k
  rw [barePrepared_highSymbol z _ hHigh]
  have hp : topPlacementEquiv (fun _ : Fin 1 => e) p = (fun i => Fin.elim0 i) :=
    funext fun i => Fin.elim0 i
  have hu := top_words_eq_append a w (fun _ : Fin 1 => e) p
  dsimp only at hu
  change ShellTree.words a 0 (fun _ => (w, 0)) ⟨0, fun _ => e⟩ 0 p =
    (e.words a 0 ++ contractFastWords 0 0
      (placedBareMonomial a (fun _ : Fin 1 => e) (topPlacementEquiv (fun _ : Fin 1 => e) p))) at hu
  rw [hu, hp]
  apply congrArg (rescaleEven z d * ·)
  rw [TreeWords.symbol_append_eq]
  have he : (e.words a 0).symbol d γ k = 0 := by
    simp [BareEndpoint.words, TreeWords.symbol, ne_of_gt hd]
  rw [he, zero_add, contractFastWords_symbol_top]
  rfl

/-- The prepared shell-one fibre of one bare contour, below its highest
valence and above the localized degrees, agrees on the common packet
with the complete signed printed placement value. -/
theorem printedPreparedShellOneBareFibre_hasSum_lowerPreparedHigh (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r →
      ∀ (e : BareEndpoint) (d : ℕ), d < e.degree → 2 ≤ d → ∀ (q : Probe 1 (2 * (d + 1))),
      let S := printedPreparedShellOneSeed D a z
      let τ : ShellTree 0 := ⟨0, fun _ => e⟩
      let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
      HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
        (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
          ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) := by
  obtain ⟨r, hr, H⟩ := printedPreparedBare_sum_lowerSector_printedFast D
  refine ⟨r, hr, ?_⟩
  intro a z ha e d hd hHigh q S τ past
  have h := printedPreparedShellOneBareFibre_hasSum_lowerHighSector D a z e d hd hHigh q
  change HasSum _ (∑ i : PrintedPreparedBareUnarySector e d, rescaleEven z d *
    ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).lowForm (2 * d)
      (preparedParentCellProbe D q)) at h
  rw [← Finset.mul_sum, H a ha e d hd q] at h
  let uniquePosition : Unique (τ.Positions 0) :=
    ⟨⟨((), fun i => Fin.elim0 i)⟩, fun x => Prod.ext (Subsingleton.elim _ _)
      (funext fun i => Fin.elim0 i)⟩
  have hPair (γ : Fin (2 * (d + 1)) → Fin 4) :
      (∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) =
      rescaleEven z d * torusPairing (preparedParentChargeProbe q γ)
        (topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) d γ) := by
    rw [tsum_fintype, Fintype.sum_unique, bareUnary_prepared_highSymbol a z e hd hHigh]
    exact torusPairing_const_mul (n := 2 * d + 1) (preparedParentChargeProbe q γ)
      (rescaleEven z d) _
  simp only [hPair, ← Finset.mul_sum]
  rwa [mul_left_comm]

end TiltedIsing.Impl.Reference.GMT17Printed
