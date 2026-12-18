-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchConservingPlacements
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedPreparedFourierTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedMixedPairing
import Mathlib.Tactic

/-! # Conserving tests of the unary all-slow carry -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- On the outgoing active conserving tuples the unary all-slow carry
depends only on the summed raw conserving symbols of the child. The
quadratic case uses the diagonal subtraction after the placement sum. -/
theorem printedPreparedUnaryCarry_conserving_of_childSymbols {ι : Type} {w : ι → ℝ}
    {P Q : Position → ι → TreeWords} {N j : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (D : TiltedIsing.Impl.RG.InfraredShellData) (z : ℝ)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k)
    (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1))
    (hk : ∀ i, torusConservingMomenta c p i ∈ allowedModes (j + 2)) :
    let k := torusConservingMomenta c p
    (∑' i, TreeWords.symbol ((P 0 i).flatMap (prepareWord z)) d c k) =
      ∑' i, TreeWords.symbol ((Q 0 i).flatMap (prepareWord z)) d c k := by
  apply printedPreparedSymbol_eq_of_conserving hP hQ hw D z hEq d c p
  · cases d with
    | zero => exact Or.inr (active_conserving_diagonal hk)
    | succ d => exact Or.inl (Nat.succ_pos _)
  · intro i
    exact positiveAllowedModes_subset (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ j + 2) (hk i)

/-- The corresponding test sums for arbitrary outgoing probes, in
particular the ordered quartic and the color-zero diagonal probes. -/
theorem printedPreparedUnaryCarry_hasSum_of_childSymbols {ι : Type} [Countable ι]
    {w : ι → ℝ} {P Q : Position → ι → TreeWords} {N j d : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (D : TiltedIsing.Impl.RG.InfraredShellData) (z : ℝ)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k)
    (q : Probe (j + 2) (2 * (d + 1))) :
    ∃ b : ℂ,
      HasSum (fun i => torusPairing q (TreeWords.symbol ((P 0 i).flatMap (prepareWord z)) d q.color)) b ∧
      HasSum (fun i => torusPairing q (TreeWords.symbol ((Q 0 i).flatMap (prepareWord z)) d q.color)) b :=
  printedTorusPairing_hasSum_of_conservingEquality
    (fun i => (P 0 i).flatMap (prepareWord z)) (fun i => (Q 0 i).flatMap (prepareWord z)) q
    ((hP.prepare z).summable_symbolMass hw 0 d) ((hQ.prepare z).summable_symbolMass hw 0 d)
    (fun p hp => printedPreparedUnaryCarry_conserving_of_childSymbols hP hQ hw D z hEq d q.color p hp)

end TiltedIsing.Impl.Reference.GMT17Printed
