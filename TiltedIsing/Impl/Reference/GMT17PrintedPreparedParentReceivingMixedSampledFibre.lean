-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeTranslation
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedRecenteredSum
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFibre
import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryQuarticSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import Mathlib.Tactic

/-! # Recenter the actual sampled printed branch and sum its fresh starts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem printedSignedForestSymbol_eq_of_responseEq {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) {P Q : Fin (s + 1) → TreeWords}
    (h : ∀ i, (P i).ResponseEq (Q i))
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    preparedParentSignedForestSymbol j z P c k = preparedParentSignedForestSymbol j z Q c k := by
  rw [← foldedPreparedParentSymbol_eq_signed_forest j z hz P,
    ← foldedPreparedParentSymbol_eq_signed_forest j z hz Q,
    foldedPreparedParentSymbol_eq_contractChildren j z hz P,
    foldedPreparedParentSymbol_eq_contractChildren j z hz Q]
  exact printedContractChildren_response_congr j z h d (wordSymbolMap c k).toMultilinearMap

private noncomputable def printedPlacedBranchChildWords (a : ℝ) (j : ℕ)
    (s : ShellHistory j) (w z : ℝ) (x : Position) :
    ∀ c : Unit ⊕ ShellTree j, PrintedPreparedBranchChildPositions j c → TreeWords
  | .inl _ => fun _ => localWord w x
  | .inr τ => fun p => (τ.words a j s x p).flatMap (prepareWord z)

private theorem printedPlacedBranchChildWords_responseEq (a : ℝ) (j : ℕ)
    (s : ShellHistory j) (w z : ℝ) (x : Position)
    (c : Unit ⊕ ShellTree j) (v : PrintedPreparedBranchChildPositions j c) :
    (printedPlacedBranchChildWords a j s w z x c v).ResponseEq
      ((printedPreparedBranchChildWords a j s w z c v).map (translatePrintedWord x)) := by
  rcases c with _ | τ
  · exact printedFreshWord_translate_response w x
  · exact printedPreparedTreeWords_translate_response a j s τ v x z

private abbrev BranchPlacements {r j : ℕ} (children : Fin (r + 2) → Unit ⊕ ShellTree j) :=
  (∀ i, PrintedPreparedBranchChildPositions j (children i)) × (Fin (r + 1) → Position)

private def branchPositionsEquiv {r j : ℕ} (children : Fin (r + 2) → Unit ⊕ ShellTree j) :
    ShellTree.Positions (j + 1) (.inr ⟨r, children⟩) ≃ BranchPlacements children :=
  (childPositionsEquiv (fun i => PrintedPreparedBranchChildPositions j (children i))).trans
    (Equiv.prodComm _ _)

private noncomputable def recenteredBranchWords {r j : ℕ} (a : ℝ) (s : ShellHistory j)
    (w z : ℝ) (children : Fin (r + 2) → Unit ⊕ ShellTree j)
    (v : BranchPlacements children) (i : Fin (r + 2)) : TreeWords :=
  (printedPreparedBranchChildWords a j s w z (children i) (v.1 i)).map
    (translatePrintedWord (Fin.cases 0 v.2 i))

/-- The joint point sum of the printed prepared children, restricting
each fresh child's physical start to the even sublattice and counting
its two equivalent starts. -/
@[expose] noncomputable def printedPreparedEvenBranchSumOn {r j d l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j) (w z : ℝ)
    (children : Fin (r + 2) → Unit ⊕ ShellTree j) (q : Probe l (2 * (d + 1))) : ℂ :=
  let P := ∀ i, PrintedPreparedBranchPoint a j s w z (children i)
  let fresh := Finset.univ.filter (fun i => (children i).isLeft)
  let pointRow (p : P) := printedPreparedPointForestRowOn (j := j + 1) D (z : ℂ)
    (fun i => branchPointDegree (p i)) (fun u => (branchPointLeg (p u.1) u.2).2)
    (fun u => (branchPointLeg (p u.1) u.2).1) q
    ((((r + 2).factorial : ℂ)⁻¹) * ∏ i, (p i).2.coefficient)
  (2 : ℂ) ^ fresh.card * ∑' u : P × (Fin (r + 2) → Position),
    pointRow u.1 (fun i => if i ∈ fresh then chartCellDisplacement (u.2 i) else u.2 i)

/-- The joint point sum of the printed prepared children, restricting
each fresh child's physical start to the even sublattice and counting
its two equivalent starts. -/
@[expose] noncomputable def printedPreparedEvenBranchSum {r j d : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j) (w z : ℝ)
    (children : Fin (r + 2) → Unit ⊕ ShellTree j) (q : Probe (j + 2) (2 * (d + 1))) : ℂ :=
  printedPreparedEvenBranchSumOn D a s w z children q

private theorem recenteredBranch_hasSum {r j d l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (children : Fin (r + 2) → Unit ⊕ ShellTree j) (hjl : j + 1 ≤ l)
    (q : Probe l (2 * (d + 1))) :
    HasSum (fun v : BranchPlacements children × Position =>
      ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        preparedParentSignedForestAnchor (j + 1) z
          (recenteredBranchWords a s w z children v.1) (preparedParentChargeProbe q γ) v.2)
      (printedPreparedEvenBranchSumOn D a s w z children q) := by
  let B := ∀ i, PrintedPreparedBranchChildPositions j (children i)
  let X := Fin (r + 1) → Position
  let e := Equiv.prodAssoc B X Position
  let f (v : B × (X × Position)) :=
    ∑ γ : Fin (2 * (d + 1)) → Fin 4,
      preparedParentSignedForestAnchor (j + 1) z
        (recenteredBranchWords a s w z children (v.1, v.2.1)) (preparedParentChargeProbe q γ) v.2.2
  have h : HasSum f (printedPreparedEvenBranchSumOn D a s w z children q) :=
    printedPreparedBranch_recenteredAnchor_hasSum_of_packet_le D a s hZ hD w z hz children hjl q
  change HasSum (f ∘ e) _
  exact e.hasSum_iff.mpr h

private theorem sampledForestSymbol_branchWords {r j d : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (children : Fin (r + 2) → Unit ⊕ ShellTree j) (v : BranchPlacements children)
    (c : Fin (2 * (d + 1)) → Fin 4) :
    let here := s (Fin.last (j + 1))
    let x := (Fin.cases 0 v.2 : Fin (r + 2) → Position)
    ShellTree.sampledForestSymbol D a j s (.inr ⟨r, children⟩)
        ((branchPositionsEquiv children).symm v) d c =
      preparedParentSampledForestSymbol D (preparedParentCellFiniteHistory s)
        (fun i => printedPlacedBranchChildWords a j (s ∘ Fin.castSucc) here.1 here.2
          (x i) (children i) (v.1 i)) c := by
  intro here x
  funext k
  unfold ShellTree.sampledForestSymbol
  dsimp only
  apply congrArg (fun L : Fin (r + 2) → TreeWords =>
    preparedParentSampledForestSymbol D (preparedParentCellFiniteHistory s) L c k)
  have hchild (t : Unit ⊕ ShellTree j) (u : Position)
      (p : PrintedPreparedBranchChildPositions j t) :
      (match (motive := (C : Unit ⊕ ShellTree j) → Position →
        (match C with | .inl _ => Unit | .inr T => T.Positions j) → TreeWords) t with
       | .inl _ => fun y _ => localWord here.1 y
       | .inr T => fun y v => (T.words a j (s ∘ Fin.castSucc) y v).flatMap (prepareWord here.2))
        u p = printedPlacedBranchChildWords a j (s ∘ Fin.castSucc) here.1 here.2 u t p := by
    rcases t with _ | T <;> rfl
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp only [Fin.cases_zero, x]
    exact hchild (children 0) 0 (v.1 0)
  · simp only [Fin.cases_succ, x]
    exact (hchild (children l.succ) (0 + v.2 l) (v.1 l.succ)).trans
      (congrArg (fun u => printedPlacedBranchChildWords a j (s ∘ Fin.castSucc) here.1 here.2
        u (children l.succ) (v.1 l.succ)) (zero_add (v.2 l)))

private theorem recenteredBranch_anchor_hasSum {r j d l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (children : Fin (r + 2) → Unit ⊕ ShellTree j) (q : Probe l (2 * (d + 1)))
    (v : BranchPlacements children) (γ : Fin (2 * (d + 1)) → Fin 4) :
    let here := s (Fin.last (j + 1))
    HasSum (fun t => preparedParentSignedForestAnchor (j + 1) here.2
      (recenteredBranchWords a (s ∘ Fin.castSucc) here.1 here.2 children v)
      (preparedParentChargeProbe q γ) t)
      (torusPairing (preparedParentChargeProbe q γ)
        (ShellTree.sampledForestSymbol D a j s (.inr ⟨r, children⟩)
          ((branchPositionsEquiv children).symm v) d γ)) := by
  intro here
  let Q (i : Fin (r + 2)) := printedPlacedBranchChildWords a j (s ∘ Fin.castSucc)
    here.1 here.2 (Fin.cases 0 v.2 i) (children i) (v.1 i)
  let W := recenteredBranchWords a (s ∘ Fin.castSucc) here.1 here.2 children v
  have hW (i : Fin (r + 2)) : (Q i).ResponseEq (W i) :=
    printedPlacedBranchChildWords_responseEq a j (s ∘ Fin.castSucc) here.1 here.2
      (Fin.cases 0 v.2 i) (children i) (v.1 i)
  rw [sampledForestSymbol_branchWords D a s children v γ]
  change HasSum (preparedParentSignedForestAnchor (j + 1) here.2 W (preparedParentChargeProbe q γ))
    (torusPairing (preparedParentChargeProbe q γ)
      (preparedParentSampledForestSymbol D (preparedParentCellFiniteHistory s) Q γ))
  have he : preparedParentSampledForestSymbol D (preparedParentCellFiniteHistory s) Q γ =
      preparedParentSignedForestSymbol (j + 1) here.2 W γ := by
    funext k
    rw [preparedParentSampledForestSymbol_eq D (Nat.succ_pos j) (preparedParentCellFiniteHistory s)
      here.2 hz rfl]
    exact printedSignedForestSymbol_eq_of_responseEq (j + 1) here.2 hz hW γ k
  rw [he]
  exact preparedParentSignedForestAnchor_hasSum (j + 1) here.2 W (preparedParentChargeProbe q γ)

/-- The signed sampled fibre of an actual printed branching tree is
the joint original-point sum with all fresh starts even and a factor
two per fresh endpoint. Earlier prepared trees are at their prescribed
ratios, and their placements, word weights, and stencil terms remain in
the sum. The placement and anchor interchanges use the fixed-tree D4
and joint anchor bounds. -/
theorem printedPreparedBranch_sampledFibre_eq_evenStarts {r j d : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (children : Fin (r + 2) → Unit ⊕ ShellTree j)
    (q : Probe (j + 2) (2 * (d + 1))) :
    let here := s (Fin.last (j + 1))
    preparedParentSampledForestFibre D a j s d q (.inr (.inr ⟨r, children⟩)) =
      printedPreparedEvenBranchSum D a (s ∘ Fin.castSucc) here.1 here.2 children q := by
  classical
  intro here
  let T : ShellTree (j + 1) := .inr ⟨r, children⟩
  let E := branchPositionsEquiv children
  let G (γ : Fin (2 * (d + 1)) → Fin 4) (p : T.Positions (j + 1)) :=
    torusPairing (preparedParentChargeProbe q γ) (T.sampledForestSymbol D a j s p d γ)
  have hrow := recenteredBranch_hasSum (r := r) (j := j) (d := d) D a (s ∘ Fin.castSucc)
    (fun i => hZ i.castSucc) (fun i => hD i.castSucc) here.1 here.2 hz children (Nat.le_succ _) q
  have hp (v : BranchPlacements children) :=
    hasSum_sum (s := Finset.univ) (fun γ _ => recenteredBranch_anchor_hasSum D a s hz children q v γ)
  have hg (γ : Fin (2 * (d + 1)) → Fin 4) : Summable (G γ) :=
    (T.hasSum_sampledForestSymbol D a j d s hZ hD hz (preparedParentChargeProbe q γ)).summable
  change (∑ γ, ∑' p, G γ p) = _
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun γ _ => hg γ)]
  have h : HasSum ((fun p => ∑ γ, G γ p) ∘ E.symm)
      (printedPreparedEvenBranchSum D a (s ∘ Fin.castSucc) here.1 here.2 children q) :=
    hrow.prod_fiberwise hp
  exact ((E.symm.hasSum_iff).mp h).tsum_eq

/-- The raw signed branch can be paired on the entire incoming
positive shell. The joint anchor sum uses the actual placements, and
the fresh restriction keeps the same weight of two per full cell. -/
theorem printedPreparedBranch_rawFibre_eq_evenStarts_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (children : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1))) :
    let τ : ShellTree (j + 1) := .inr ⟨r, children⟩
    let here := s (Fin.last (j + 1))
    (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions (j + 1),
      torusPairing (preparedParentChargeProbe q γ) ((τ.words a (j + 1) s 0 p).symbol d γ)) =
      printedPreparedEvenBranchSumOn D a (s ∘ Fin.castSucc) here.1 here.2 children q := by
  classical
  intro τ here
  let E := branchPositionsEquiv children
  let G (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions (j + 1)) :=
    torusPairing (preparedParentChargeProbe q γ) (τ.sampledForestSymbol D a j s p d γ)
  have hEq (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions (j + 1)) :
      τ.sampledForestSymbol D a j s p d γ = (τ.words a (j + 1) s 0 p).symbol d γ := by
    funext k
    exact (τ.sampledForestSymbol_eq D a j s hz p d γ k).trans
      ((τ.signedForestSymbol_eq_folded a (j + 1) s hz p d γ k).trans
        (τ.foldedParentSymbol_eq_words a (j + 1) s hz p d γ k))
  let countPositions : Countable (τ.Positions (j + 1)) := τ.countable_positions (j + 1)
  obtain ⟨C, _, hM⟩ := τ.symbolMass_placement_bound a (j + 1) s hZ hD d
  have hMass : Summable (fun p : τ.Positions (j + 1) => (τ.words a (j + 1) s 0 p).symbolMass d) :=
    τ.summable_symbolMass_of_placement_bound a (j + 1) s 0 d (hM 0)
  have hg (γ : Fin (2 * (d + 1)) → Fin 4) : Summable (G γ) := by
    simpa only [G, hEq, show (preparedParentChargeProbe q γ).color = γ from rfl] using
      (treeWords_hasSum_torusPairing_of_symbolMass
      (τ.words a (j + 1) s 0) (preparedParentChargeProbe q γ) hMass).summable
  have hrow := recenteredBranch_hasSum (r := r) (j := j) (d := d) D a (s ∘ Fin.castSucc)
    (fun i => hZ i.castSucc) (fun i => hD i.castSucc) here.1 here.2 hz children hjl q
  have hp (v : BranchPlacements children) :=
    hasSum_sum (s := Finset.univ) (fun γ _ => recenteredBranch_anchor_hasSum D a s hz children q v γ)
  simp_rw [← hEq]
  change (∑ γ, ∑' p, G γ p) = _
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun γ _ => hg γ)]
  have h : HasSum ((fun p => ∑ γ, G γ p) ∘ E.symm)
      (printedPreparedEvenBranchSumOn D a (s ∘ Fin.castSucc) here.1 here.2 children q) :=
    hrow.prod_fiberwise hp
  exact ((E.symm.hasSum_iff).mp h).tsum_eq

end TiltedIsing.Impl.Reference.GMT17Printed
