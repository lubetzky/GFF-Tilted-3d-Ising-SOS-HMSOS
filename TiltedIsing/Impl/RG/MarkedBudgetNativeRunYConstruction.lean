-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunY
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth

/-! # The prescribed expansion attached to the native source action -/

@[expose] public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Packet3
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights} {d : ℝ}

local notation "Z" => ℤ × ℤ

/-- The zero-momentum coefficient of the regenerated one-source bilinear at
scale `j`.  This is stored as the explicit local contact on the next input;
the full raw field difference, including its nonlocal and mixed terms, remains
in the recursively generated prefix. -/
noncomputable def packet8NativeRunYContact
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) : ℂ :=
  let A : CoefficientRgFiniteSource {e} := fun _ => 1
  sourceRGRawBilinearReadout
    (sourceRGRawOneSource
      (fun A => sourceRGSourceFieldDifference T.native T.shells T.prescription
        T.compensated (T.sourceField (E := {e})) j A) A) v w

/-- Y follows the native prescribed ordinary history and corrected source
endpoint. Its positive-shell `source` table records the regenerated contact
of the untrimmed native field recursion, so the singleton trim can be
compared with that recursion without deleting nonlocal cross terms or source
contacts. -/
noncomputable def packet8NativeRunY
    (T : Packet8NativeTrajectoryAt hb hx w d) :
    Item5PrescribedExpansion
      (physicalKernelChart (movingNativeChart T.outer) false) := by
  let D := physicalKernelChart (movingNativeChart T.outer) false
  let h : ℕ → JetFlowLocalVector × ℂ := fun j =>
    (jetFlowLocalEncode (T.prescription.localCoefficients j),
      if j = 0 then 0 else T.prescription.normalization (j - 1) - 1)
  let I : PosWord → Raw := fun p => T.correctedSource (p.1 :: p.2)
  let l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ := fun j e v w =>
    if j = 0 then 0 else packet8NativeRunYContact T j e v w
  let B : Item5Expansion D :=
    { ordinary := T.compensated
      history := h
      initial := I
      source := l }
  exact
    { toItem5Expansion := B
      oldPair := fun j => D.oldUnitPair (B.state j).1
      outgoing := fun j => T.prescription.normalization j - 1 }

/-- The initial native ratio is the source chart's zero-ratio convention. -/
theorem packet8NativeRunY_initialRatio
    (T : Packet8NativeTrajectoryAt hb hx w d) :
    ((packet8NativeRunY T).history 0).2 = 0 := by
  simp [packet8NativeRunY]

/-- The ordinary endpoint is the compensated native interaction used by the
trajectory's untrimmed source recursion. -/
theorem packet8NativeRunY_ordinary
    (T : Packet8NativeTrajectoryAt hb hx w d) :
    (packet8NativeRunY T).ordinary = T.compensated := by
  rfl

/-- The positive-source endpoint is the corrected physical endpoint, with
the distinguished source still in the first position. -/
theorem packet8NativeRunY_initial
    (T : Packet8NativeTrajectoryAt hb hx w d) (p : PosWord) :
    (packet8NativeRunY T).initial p = T.correctedSource (p.1 :: p.2) := by
  simp [packet8NativeRunY]

/-- The prescribed local vector is the trajectory's native coefficient at
every depth. -/
theorem packet8NativeRunY_history_fst
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) :
    ((packet8NativeRunY T).history j).1 =
      jetFlowLocalEncode (T.prescription.localCoefficients j) := by
  simp [packet8NativeRunY]

/-- The second history coordinate records the incoming normalization: it is
zero initially and at depth `j+1` is the divisor used by shell `j`, minus one. -/
theorem packet8NativeRunY_history_snd_succ
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) :
    ((packet8NativeRunY T).history (j + 1)).2 =
      T.prescription.normalization j - 1 := by
  simp [packet8NativeRunY]

/-- The outgoing divisor is the normalization of the current untrimmed
source step, rather than the previous shell's incoming normalization. -/
theorem packet8NativeRunY_outgoing
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) :
    (packet8NativeRunY T).outgoing j = T.prescription.normalization j - 1 := by
  simp [packet8NativeRunY]

/-- Both the next history coordinate and the current outgoing divisor are
the same native normalization increment `z_{j+1}`. -/
theorem packet8NativeRunY_history_outgoing_eq_normalization
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) :
    ((packet8NativeRunY T).history (j + 1)).2 =
        (T.normalization.z (j + 1) : ℂ) ∧
      (packet8NativeRunY T).outgoing j =
        (T.normalization.z (j + 1) : ℂ) := by
  have hn := Packet8NativeTrajectoryAt.prescription_normalization_eq T j
  constructor
  · calc
      ((packet8NativeRunY T).history (j + 1)).2 =
          T.prescription.normalization j - 1 :=
        packet8NativeRunY_history_snd_succ T j
      _ = (T.normalization.z (j + 1) : ℂ) := by rw [hn]; ring
  · calc
      (packet8NativeRunY T).outgoing j = T.prescription.normalization j - 1 :=
        packet8NativeRunY_outgoing T j
      _ = (T.normalization.z (j + 1) : ℂ) := by rw [hn]; ring

/-- Shell zero has no separate local source table; its one-source endpoint is
already included in `initial`. -/
theorem packet8NativeRunY_source_zero
    (T : Packet8NativeTrajectoryAt hb hx w d) (e : CoefficientRgEdge)
    (v w : Fin 2) :
    (packet8NativeRunY T).source 0 e v w = 0 := by
  simp [packet8NativeRunY]

/-- At positive shells the local source table is the zero-momentum readout of
the untrimmed native field difference. -/
theorem packet8NativeRunY_source_succ
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    (packet8NativeRunY T).source (j + 1) e v w =
      packet8NativeRunYContact T (j + 1) e v w := by
  simp [packet8NativeRunY]

/-- On the physical diagonal edges, the retained regenerated contact is
exactly the native density readout at the same positive shell. -/
theorem packet8NativeRunY_contact_eq_density
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (r : Fin 3) (ω : Fin 2) :
    (packet8NativeRunY T).source (j + 1) (0, r) ω ω =
      T.density (j + 1) r ω := by
  simp [packet8NativeRunY, packet8NativeRunYContact,
    Packet8NativeTrajectoryAt.density]

/-- With nonzero incoming divisors, the connected scalar read by Y is the
connected scalar of the actual prepared source input. This keeps the
whole recursively generated singleton field, including its nonlocal cross
terms, visible at the output side of the calibration. -/
theorem packet8NativeRunY_connectedOutput_eq_sourceScalar
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (hdiv : ∀ j, 1 + ((packet8NativeRunY T).history j).2 ≠ 0) (j : ℕ) :
    (packet8NativeRunY T).connectedOutput j =
      (packet8NativeRunY T).toItem5Expansion.scalar j := by
  let Y := packet8NativeRunY T
  let ref : ReferenceScalar := fun k _ _ => Y.outgoing k
  have hrepr : Y = Item5PrescribedExpansion.ofExpansion Y.toItem5Expansion ref := by
    rfl
  change Y.connectedOutput j = Y.toItem5Expansion.scalar j
  rw [hrepr]
  exact Item5PrescribedExpansion.ofExpansion_connectedOutput
    Y.toItem5Expansion ref hdiv j

/-- The matched trajectory's ratio guard supplies every incoming divisor
required by the prescribed expansion, including the initial unit divisor. -/
theorem packet8NativeRunY_nonzeroIncomingDivisors_of_isMatched
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched) :
    ∀ j, 1 + ((packet8NativeRunY T).history j).2 ≠ 0 := by
  intro j
  cases j with
  | zero =>
      simp [packet8NativeRunY]
  | succ k =>
      obtain ⟨e, he, hratios⟩ := hM.ratios
      obtain ⟨hz, _, _, hne⟩ := hratios (k + 1)
      obtain ⟨hhistory, _⟩ :=
        packet8NativeRunY_history_outgoing_eq_normalization T k
      rw [hhistory, ← hz]
      exact hne

/-- Matched trajectories therefore identify Y's connected output with its
actual prepared source scalar without an additional divisor hypothesis. -/
theorem packet8NativeRunY_connectedOutput_eq_sourceScalar_of_isMatched
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched) (j : ℕ) :
    (packet8NativeRunY T).connectedOutput j =
      (packet8NativeRunY T).toItem5Expansion.scalar j :=
  packet8NativeRunY_connectedOutput_eq_sourceScalar T
    (packet8NativeRunY_nonzeroIncomingDivisors_of_isMatched T hM) j

/-- The matched-history ratio guard bounds both stored normalization tables
uniformly at every depth. -/
theorem packet8NativeRunY_ratioBounds_of_isMatched
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched) :
    ∀ j, ‖((packet8NativeRunY T).history j).2‖ < 1 / 96 ∧
      ‖(packet8NativeRunY T).outgoing j‖ < 1 / 96 := by
  obtain ⟨e, he, hratios⟩ := hM.ratios
  have hsmall (n : ℕ) : ‖(T.normalization.z n : ℂ)‖ < 1 / 96 := by
    obtain ⟨hz, _, hsmall, _⟩ := hratios n
    rw [← hz]
    exact hsmall
  intro j
  cases j with
  | zero =>
      constructor
      · simp [packet8NativeRunY]
      · rw [(packet8NativeRunY_history_outgoing_eq_normalization T 0).2]
        exact hsmall 1
  | succ k =>
      constructor
      · rw [(packet8NativeRunY_history_outgoing_eq_normalization T k).1]
        exact hsmall (k + 1)
      · rw [(packet8NativeRunY_history_outgoing_eq_normalization T (k + 1)).2]
        exact hsmall (k + 2)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
