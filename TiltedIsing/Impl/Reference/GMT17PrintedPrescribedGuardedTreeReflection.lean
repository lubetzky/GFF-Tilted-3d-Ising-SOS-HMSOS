-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchHorizontal
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedUnaryFastFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchConservingPlacements
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedMixedPairing
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedConservingTreeTest
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedContractionReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import TiltedIsing.Impl.Reference.GMT17PrintedDressingDomain
import Mathlib.Tactic

/-! # Reflection on the complete signed trees of the prescribed history -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The reflected unary preparation commutes with the full contracted
placement sum on active conserving momenta, including the all-slow carry. -/
theorem printedUnary_horizontalConserving_of_childSymbols {j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hz : |(s (Fin.last _)).2| < 1)
    (hD : ∀ i, dressingDefined i.val (s i).2) (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (τ : ShellTree j) (hChild : τ.HorizontalConserving a j (s ∘ Fin.castSucc)) :
    ShellTree.HorizontalConserving a (j + 1) s (Sum.inl τ) := by
  classical
  let : Countable (τ.Positions j) := τ.countable_positions j
  let z := (s (Fin.last _)).2
  let P := branchRawWords a j (s ∘ Fin.castSucc) τ true
  let Q := branchRawWords a j (s ∘ Fin.castSucc) τ false
  have hQ : PlacedWordControl (τ.placementWeight j) Q (τ.valenceCap j) :=
    τ.words_placedWordControl a j _ (fun i => hZ i.castSucc) (fun i => hD i.castSucc)
  have hP : PlacedWordControl (τ.placementWeight j) P (τ.valenceCap j) := hQ.horizontal
  have hw := τ.summable_placementWeight_inv_pow j
  have hEq (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1))
      (hk : ∀ i, torusConservingMomenta c p i ∈ allowedModes (j + 1)) :
      (∑' t, (P 0 t).symbol d c (torusConservingMomenta c p)) =
      ∑' t, (Q 0 t).symbol d c (torusConservingMomenta c p) :=
    hChild d c p hk
  intro d c p k hk
  have hs (H : Position → τ.Positions j → TreeWords)
      (hH : PlacedWordControl (τ.placementWeight j) H (τ.valenceCap j)) :
      Summable (fun t => TreeWords.symbol ((H 0 t).flatMap (prepareWord z)) d c k) :=
    (((hH.prepare z).summable_symbolMass hw 0 d).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_treeWords_symbol_le _ d c k)).of_norm
  have hCarry := printedPreparedUnaryCarry_conserving_of_childSymbols hP hQ hw D z hEq d c p hk
  obtain ⟨b, hFastP, hFastQ⟩ := printedPreparedUnaryFast_conserving_hasSum_of_childSymbols
    hP hQ hw D z (by simpa using hz) hEq c p
    (fun i => positiveAllowedModes_subset (Nat.succ_pos j) (Nat.le_succ _) (hk i))
  let C (H : Position → τ.Positions j → TreeWords) (t : τ.Positions j) :=
    contractChildren (j + 1) z (s := 0) (fun _ => (H 0 t).flatMap (prepareWord z))
  have hSplit (H : Position → τ.Positions j → TreeWords) (t : τ.Positions j) :
      (C H t).symbol d c k =
        TreeWords.symbol ((H 0 t).flatMap (prepareWord z)) d c k +
          (contractFastChildren (j + 1) z (s := 0) (fun _ => (H 0 t).flatMap (prepareWord z))).symbol d c k :=
    TreeWords.symbol_append_eq _ _ d c k
  have hConP := ((hs P hP).hasSum.add hFastP).congr_fun (hSplit P)
  have hConQ := ((hs Q hQ).hasSum.add hFastQ).congr_fun (hSplit Q)
  have hRef (t : τ.Positions j) : (C P t).ResponseEq ((C Q t).map printedHorizontalWord) := by
    intro m R
    exact (printedContractChildren_response_congr (j + 1) z (s := 0)
      (fun _ => printedPreparedPolynomial_horizontal_response z (Q 0 t)) m R).trans
      (printedContractChildren_horizontal_response (j + 1) hz (s := 0)
        (fun _ => (Q 0 t).flatMap (prepareWord z)) m R)
  change (∑' t, TreeWords.symbol ((C Q t).map printedHorizontalWord) d c k) =
    ∑' t, (C Q t).symbol d c k
  calc
    _ = ∑' t, (C P t).symbol d c k :=
      tsum_congr fun t => (responseEq_symbol (hRef t) d c k).symm
    _ = _ := hConP.tsum_eq.trans ((congrArg (· + b) hCarry).trans hConQ.tsum_eq.symm)

/-- Signed unary reflection on the same placement probes as the branch
lemma, using the inherited conserving equality. -/
theorem printedPreparedUnary_horizontal_hasSum_of_childSymbols {j d : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hz : |(s (Fin.last _)).2| < 1)
    (hD : ∀ i, dressingDefined i.val (s i).2) (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (τ : ShellTree j) (hChild : τ.HorizontalConserving a j (s ∘ Fin.castSucc))
    (q : Probe (j + 2) (2 * (d + 1))) :
    let u : ShellTree (j + 1) := Sum.inl τ
    HasSum (placedTreeTest a (j + 1) s d (.inr u) (printedHorizontalProbe q))
      ((∏ i, horizontalFieldSign (q.color i)) * star (Functional.treeValue a (j + 1) s d (.inr u) q)) :=
  printedTree_horizontal_hasSum_of_conserving a s _ q hD hZ
    (printedUnary_horizontalConserving_of_childSymbols D a s hz hD hZ τ hChild)

/-- On the initialized real history, horizontal reflection preserves
the conserving symbol of every whole tree at every guarded depth. -/
theorem printedShellTree_horizontalConserving (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hz₀ : (s 0).2 = 0) (hz : ∀ i, |(s i).2| < 1)
    (hD : ∀ i, dressingDefined i.val (s i).2) (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (τ : ShellTree j) : τ.HorizontalConserving a j s := by
  induction j with
  | zero =>
    obtain ⟨n, es⟩ := τ
    have hs : s = fun _ => ((s 0).1, 0) := by
      funext i
      rw [Fin.eq_zero i]
      exact Prod.ext rfl hz₀
    rw [hs]
    intro d c p k _
    exact printedTopTree_conservingSymbol_horizontal a (s 0).1 es c p
  | succ j ih =>
    have hchild (u : ShellTree j) : u.HorizontalConserving a j (s ∘ Fin.castSucc) :=
      ih (s ∘ Fin.castSucc) hz₀ (fun i => hz i.castSucc)
        (fun i => hD i.castSucc) (fun i => hZ i.castSucc) u
    rcases τ with τ | ⟨n, cs⟩
    · exact printedUnary_horizontalConserving_of_childSymbols D a s (hz _) hD hZ τ (hchild τ)
    · apply printedBranch_horizontalConserving_of_children D a s (hz _) hD hZ cs
      intro i
      cases h : cs i with
      | inl => exact True.intro
      | inr u => exact hchild u

/-- The whole positive-shell printed tree has horizontal conjugate
reflection for every real initialized history with the divisor guards. -/
theorem printedGuardedTree_horizontal (D : InfraredShellData) (a : ℝ) (j d : ℕ)
    (s : ShellHistory (j + 1)) (hz₀ : (s 0).2 = 0)
    (hz : ∀ i, |(s i).2| ≤ 1 / 96)
    (q : Probe (j + 2) (2 * (d + 1))) (τ : GN (j + 1) d) :
    Functional.treeValue a (j + 1) s d τ (printedHorizontalProbe q) =
      (∏ i, horizontalFieldSign (q.color i)) * star (Functional.treeValue a (j + 1) s d τ q) := by
  have hpos (i : Fin (j + 2)) : 0 < 1 + (s i).2 := by
    have h := (abs_le.mp (hz i)).1
    linarith
  have hD (i : Fin (j + 2)) : dressingDefined i.val (s i).2 :=
    fun p _ => (dressedDenominator_pos_of_positive_divisor (j := i.val) (z := (s i).2) (hpos i) p).ne'
  have hZ (i : Fin (j + 2)) : 1 + (s i).2 ≠ 0 := (hpos i).ne'
  rcases τ with h | T
  · have hd := h.down
    subst d
    cases h
    exact printedTrivialTree_horizontal a j s q
  · have h := printedShellTree_horizontalConserving D a (j + 1) s hz₀
      (fun i => (hz i).trans_lt (by norm_num)) hD hZ T
    exact (Functional.treeValue_eq_tsum_placedTreeTest a (j + 1) s d (.inr T)
      (printedHorizontalProbe q)).trans
      (printedTree_horizontal_hasSum_of_conserving a s T q hD hZ h).tsum_eq

/-- Only these two probe sectors enter the readouts of Lemma 5.23 [`lem:reference-localization-comparison`].
Both have field-sign product one. -/
theorem printedGuardedTree_horizontal_on_jetProbes (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1)) (hz₀ : (s 0).2 = 0)
    (hz : ∀ i, |(s i).2| ≤ 1 / 96) :
    (∀ (q : Probe (j + 2) 4), q.color = id → ∀ τ : GN (j + 1) 1,
      Functional.treeValue a (j + 1) s 1 τ (printedHorizontalProbe q) =
        star (Functional.treeValue a (j + 1) s 1 τ q)) ∧
    (∀ (q : Probe (j + 2) 2), q.color = (fun _ => 0) → ∀ τ : GN (j + 1) 0,
      Functional.treeValue a (j + 1) s 0 τ (printedHorizontalProbe q) =
        star (Functional.treeValue a (j + 1) s 0 τ q)) := by
  constructor <;> intro q hq τ
  · have hSign : (∏ i : Fin 4, horizontalFieldSign i) = 1 := by
      norm_num [Fin.prod_univ_four, horizontalFieldSign]
    simpa only [hq, id_eq, hSign, one_mul] using
      printedGuardedTree_horizontal D a j 1 s hz₀ hz q τ
  · have hSign : (∏ _ : Fin 2, horizontalFieldSign 0) = 1 := by simp [horizontalFieldSign]
    simpa only [hq, hSign, one_mul] using
      printedGuardedTree_horizontal D a j 0 s hz₀ hz q τ

end TiltedIsing.Impl.Reference.GMT17Printed
