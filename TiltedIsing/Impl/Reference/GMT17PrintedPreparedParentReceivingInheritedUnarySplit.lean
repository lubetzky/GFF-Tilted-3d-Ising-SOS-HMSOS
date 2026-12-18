-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketNormalization
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredForest
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeValue

/-! # The signed printed split of a positive-shell inherited unary fibre -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The original child words, prepared at the receiving ratio of a unary
tree, still indexed by the placements of that child. -/
noncomputable def preparedInheritedUnaryWords (a : ℝ) {j : ℕ} (s : ShellHistory (j + 1))
    (τ : ShellTree j) (p : τ.Positions j) : TreeWords :=
  (τ.words a j (s ∘ Fin.castSucc) 0 p).flatMap (prepareWord (s (Fin.last (j + 1))).2)

/-- The part of the printed unary fibre with a nonempty fast complement.
It retains the complete signed contraction of the prepared child at each
placement. -/
noncomputable def preparedInheritedUnaryFastWords (a : ℝ) {j : ℕ} (s : ShellHistory (j + 1))
    (τ : ShellTree j) (p : τ.Positions j) : TreeWords :=
  contractFastChildren (j + 1) (s (Fin.last (j + 1))).2 (s := 0)
    (fun _ => preparedInheritedUnaryWords a s τ p)

private theorem inheritedUnary_words_eq_append (a : ℝ) {j : ℕ} (s : ShellHistory (j + 1))
    (τ : ShellTree j) (p : τ.Positions j) :
    ShellTree.words a (j + 1) s (.inl τ) 0 p =
      preparedInheritedUnaryWords a s τ p ++ preparedInheritedUnaryFastWords a s τ p := by
  change contractChildren (j + 1) (s (Fin.last (j + 1))).2 (s := 0)
    (fun _ => preparedInheritedUnaryWords a s τ p) = _
  rw [contractChildren, ite_eq_left rfl]
  rfl

/-- The two parts of the actual printed unary placement series have
separate absolute majorants from D4, at every guarded receiving shell. -/
theorem preparedInheritedUnary_symbolMass_summable
    (a : ℝ) {j : ℕ} (s : ShellHistory (j + 1))
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (τ : ShellTree j) (d : ℕ) :
    Summable (fun p : τ.Positions j => (preparedInheritedUnaryWords a s τ p).symbolMass d) ∧
    Summable (fun p : τ.Positions j => (preparedInheritedUnaryFastWords a s τ p).symbolMass d) := by
  let T : ShellTree (j + 1) := .inl τ
  obtain ⟨_, _, h⟩ := T.symbolMass_placement_bound a (j + 1) s hZ hD d
  have hs := T.summable_symbolMass_of_placement_bound a (j + 1) s 0 d (h 0)
  change Summable (fun p : τ.Positions j => (T.words a (j + 1) s 0 p).symbolMass d) at hs
  have hsum (p : τ.Positions j) :
      (T.words a (j + 1) s 0 p).symbolMass d =
        (preparedInheritedUnaryWords a s τ p).symbolMass d +
        (preparedInheritedUnaryFastWords a s τ p).symbolMass d := by
    rw [inheritedUnary_words_eq_append, TreeWords.symbolMass_append_eq]
  constructor
  · refine hs.of_nonneg_of_le (fun p => TreeWords.symbolMass_nonneg _ _) (fun p => ?_)
    rw [hsum]
    exact le_add_of_nonneg_right (TreeWords.symbolMass_nonneg _ _)
  · refine hs.of_nonneg_of_le (fun p => TreeWords.symbolMass_nonneg _ _) (fun p => ?_)
    rw [hsum]
    exact le_add_of_nonneg_left (TreeWords.symbolMass_nonneg _ _)

/-- The original unary words split into the prepared carry and a
contraction with a nonempty fast complement, on any probe. -/
theorem preparedInheritedUnary_rawFibre_eq_add
    (a : ℝ) {j l : ℕ} (s : ShellHistory (j + 1))
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (τ : ShellTree j) (d : ℕ) (q : Probe l (2 * (d + 1))) :
    (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions j,
      torusPairing (preparedParentChargeProbe q γ)
        ((ShellTree.words a (j + 1) s (.inl τ) 0 p).symbol d γ)) =
      (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions j,
        torusPairing (preparedParentChargeProbe q γ) ((preparedInheritedUnaryWords a s τ p).symbol d γ)) +
      (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions j,
        torusPairing (preparedParentChargeProbe q γ)
          ((preparedInheritedUnaryFastWords a s τ p).symbol d γ)) := by
  let count : Countable (τ.Positions j) := τ.countable_positions j
  obtain ⟨hP, hF⟩ := preparedInheritedUnary_symbolMass_summable a s hZ hD τ d
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  let Q := preparedParentChargeProbe q γ
  have hP' := (treeWords_hasSum_torusPairing_of_symbolMass
    (preparedInheritedUnaryWords a s τ) Q hP).summable
  have hF' := (treeWords_hasSum_torusPairing_of_symbolMass
    (preparedInheritedUnaryFastWords a s τ) Q hF).summable
  calc
    _ = ∑' p : τ.Positions j, (
        torusPairing Q ((preparedInheritedUnaryWords a s τ p).symbol d Q.color) +
        torusPairing Q ((preparedInheritedUnaryFastWords a s τ p).symbol d Q.color)) := by
      apply tsum_congr
      intro p
      let P := preparedInheritedUnaryWords a s τ p
      let F := preparedInheritedUnaryFastWords a s τ p
      have happ : (ShellTree.words a (j + 1) s (.inl τ) 0 p).symbol d γ = (P ++ F : TreeWords).symbol d γ :=
        congrArg (fun W : TreeWords => W.symbol d γ) (inheritedUnary_words_eq_append a s τ p)
      have hlin : (P ++ F : TreeWords).symbol d γ = fun k => P.symbol d γ k + F.symbol d γ k :=
        funext (TreeWords.symbol_append_eq P F d γ)
      exact (congrArg (torusPairing Q) (happ.trans hlin)).trans
        (torusPairing_add_continuous Q _ _ (P.continuous_symbol d γ) (F.continuous_symbol d γ))
    _ = _ := hP'.tsum_add hF'

/-- The complete sampled printed unary fibre is the sum of the original
prepared carry and the original fast response on the same outgoing packet.
Each series is absolutely convergent by the signed tree's D4 majorant. -/
theorem preparedInheritedUnary_sampledForestFibre_eq_add
    (D : InfraredShellData) (a : ℝ) {j : ℕ} (s : ShellHistory (j + 1))
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (τ : ShellTree j) (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    preparedParentSampledForestFibre D a j s d q (.inr (.inl τ)) =
      (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions j,
        torusPairing (preparedParentChargeProbe q γ) ((preparedInheritedUnaryWords a s τ p).symbol d γ)) +
      (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions j,
        torusPairing (preparedParentChargeProbe q γ)
          ((preparedInheritedUnaryFastWords a s τ p).symbol d γ)) := by
  let T : ShellTree (j + 1) := .inl τ
  change (∑ γ, ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
    (T.sampledForestSymbol D a j s p d γ)) = _
  have he (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions j) :
      T.sampledForestSymbol D a j s p d γ =
        (ShellTree.words a (j + 1) s (.inl τ) 0 p).symbol d γ := by
    funext k
    exact (T.sampledForestSymbol_eq D a j s hz p d γ k).trans
      ((T.signedForestSymbol_eq_folded a (j + 1) s hz p d γ k).trans
        (T.foldedParentSymbol_eq_words a (j + 1) s hz p d γ k))
  simp_rw [he]
  exact preparedInheritedUnary_rawFibre_eq_add a s hZ hD τ d q

end TiltedIsing.Impl.Reference.GMT17Printed
