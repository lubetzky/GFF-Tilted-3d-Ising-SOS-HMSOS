-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunFiniteReference
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
public import TiltedIsing.Impl.RG.WardPlaneSide
import Mathlib.Tactic

/-! # Per-pair selected two-run marked row expansions

The lattice and plane rows are kept as separate HasSum statements on the same selected run. Each
row keeps its ordered pair of source colours and its one relative source coordinate; the lattice
uses height momentum, while the plane uses native momentum `packet8Refl p`. The finite-reference
cut calibration remains the separate theorem `finiteReferenceMarkedExpansion_of_jets` (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; two-run ). The row identities below are the expansion obligations to
be supplied by the selected marked occurrence telescope; they are not consequences of the scalar
statement alone.
-/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Height
open TiltedIsing.Impl.Reference
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

local notation "P" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

/-- The ordered lattice row sum for one selected two-source shell, including its `2!` source
polarization and the source's common local reference value. The group rows retain their single
relative source coordinate through `G.position (u 0)`; source slots remain in the order `0,1`.
The quantifier includes both the selected transfer and zero (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/
def selectedLatticeMarkedExpansion {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (ρ : ℝ)
    (L : ℕ → Packet9ScalarGroups 1 Z)
    (pure : ℕ → Fin 3 → Fin 3 → P → ℂ) : Prop :=
  (∀ j, (L j).position = packet9ScalarLatticePosition ∧
    ∀ t col, ((L j).row t col).base = Measure.count) ∧
  ∀ j i t p, p ∈ Metric.ball 0 ρ →
    pairGroupHasSum (L j) ![i, t] p
      (latticeMultiplier (fun z : Z => T.shellPair j ![(z, i), (0, t)]) p)
      (pure j i t p)

/-- The ordered plane row sum for the same selected two-source shell. The exact same local value
`pure j i t p` is used at the lattice and plane endpoints of the comparison. The plane readout is
in native momentum `packet8Refl p`, as required by the stopped-run chart (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]). The retained source ordinal is the one in `SelectedPlaneShape.sourceSlots`, not
just its endpoint vertex.
-/
def selectedPlaneMarkedExpansion {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (g ρ : ℝ)
    (c : Fin 3 → Bool → ℂ)
    (Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (V : ℕ → Packet9ScalarGroups 1 P)
    (pure : ℕ → Fin 3 → Fin 3 → P → ℂ) : Prop :=
  Packet8PlaneShellMultiplier T.native g (packet8NativeBall ρ) c Dpl ∧
  (∀ j, (V j).position = id) ∧
  ∀ j i t p, p ∈ Metric.ball 0 ρ →
    let k := packet8Refl p
    let pk : P := WithLp.toLp 2 ![k.1, k.2]
    pairGroupHasSum (V j) ![i, t] pk (Dpl j i t k) (pure j i t p)

/-- The two selected row expansions assemble into the separate lattice and plane HasSum clauses
used by the consumer. This only assembles the rows; it does not assert that the lattice and
plane local increments agree, nor does it replace the finite-reference calibration. -/
theorem selectedPairRowSums_of_markedExpansions {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (g ρ : ℝ)
    (c : Fin 3 → Bool → ℂ)
    (Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (L : ℕ → Packet9ScalarGroups 1 Z) (V : ℕ → Packet9ScalarGroups 1 P)
    (pure : ℕ → Fin 3 → Fin 3 → P → ℂ)
    (hL : selectedLatticeMarkedExpansion T ρ L pure)
    (hV : selectedPlaneMarkedExpansion T g ρ c Dpl V pure) :
    heightPairRowSums T ρ g c Dpl L V pure ∧
      (∀ j, (L j).position = packet9ScalarLatticePosition) ∧
      (∀ j t col, ((L j).row t col).base = Measure.count) ∧
      (∀ j, (V j).position = id) := by
  rcases hL with ⟨hLpos, hLsum⟩
  rcases hV with ⟨hP5, hVpos, hVsum⟩
  refine ⟨⟨hP5, ?_⟩, (fun j => (hLpos j).1), ?_, hVpos⟩
  · intro j i t p hp
    exact ⟨hLsum j i t p hp, hVsum j i t p hp⟩
  · intro j t col
    exact (hLpos j).2 t col

/-- At the two readout points, separate row sums plus equality of the local increment give the
centered lattice-minus-plane identity. This is the corrected same-cut telescope; a diagonal row
itself need not vanish ( two-run; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem selectedCenteredRowIdentity_of_markedExpansions
    {A B : Type*} [Countable A] [Countable B]
    (LatShell PlaneShell LatLocal PlaneLocal : P → ℂ)
    (Lrow : A → P → ℂ) (Prow : B → P → ℂ)
    (q : P) (E : ℂ)
    (hLq : HasSum (fun a => Lrow a q) (LatShell q - LatLocal q))
    (hL0 : HasSum (fun a => Lrow a 0) (LatShell 0 - LatLocal 0))
    (hPq : HasSum (fun b => Prow b q) (PlaneShell q - PlaneLocal q))
    (hP0 : HasSum (fun b => Prow b 0) (PlaneShell 0 - PlaneLocal 0))
    (hselected : PlaneShell q = E)
    (hloc : LatLocal q - LatLocal 0 = PlaneLocal q - PlaneLocal 0) :
    (LatShell q - E) - (LatShell 0 - PlaneShell 0) =
      (∑' a : A, (Lrow a q - Lrow a 0)) -
        (∑' b : B, (Prow b q - Prow b 0)) := by
  have hLD := (hLq.sub hL0).tsum_eq
  have hPD := (hPq.sub hP0).tsum_eq
  calc
    (LatShell q - E) - (LatShell 0 - PlaneShell 0) =
        ((LatShell q - LatLocal q) - (LatShell 0 - LatLocal 0)) -
          ((PlaneShell q - PlaneLocal q) - (PlaneShell 0 - PlaneLocal 0)) := by
            rw [hselected]
            linear_combination hloc
    _ = (∑' a : A, (Lrow a q - Lrow a 0)) -
        (∑' b : B, (Prow b q - Prow b 0)) := by rw [← hLD, ← hPD]

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
