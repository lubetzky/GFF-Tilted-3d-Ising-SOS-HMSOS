-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredEvaluator

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
import TiltedIsing.Impl.RG.JetKernelRelativeReconstruction
import Mathlib.Tactic

/-! # Simultaneous finite recursion on centered placements

At every positive sine shell the ordinary prepared local inputs are
expanded into separate occurrences. A nonempty allocated subword uses
the same source preparation as the production prefix.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The two finite remainders that feed the next shell. At zero these are
the actual prescribed endpoints. -/
structure Item5CenteredState (D : KernelChart) where
  ordinary : JetKernel D.p
  source : PosWord → Raw

namespace Item5CenteredState

variable {D : KernelChart} {j : ℕ}

/-- Old-unit input of the ordinary recursion, including the separate
local carry at positive shells. -/
noncomputable def ordinaryInput (V : Item5CenteredState D) (H : Hist j) : JetKernel D.p :=
  if j = 0 then V.ordinary else (D.oldLocal H).add V.ordinary

/-- The full prepared input at the carry of this shell. -/
noncomputable def prepared (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) : SourceWord → Raw :=
  D.sourceInput (H, V.ordinaryInput H) V.source Γ

/-- Only the empty word at a positive sine shell splits into ordinary
remainder, mass, old slope, kinetic subtraction and quartic components. -/
noncomputable def selection (D : KernelChart) (j : ℕ) (e : SourceWord) : Finset Item5InputComponent :=
  if D.loc = .sine ∧ j ≠ 0 ∧ e = [] then Item5InputComponent.all else {.regular}

/-- The scalar of a prescribed slope includes the incoming normalizer
once. Every nonempty word uses its own unshifted prepared coefficient. -/
noncomputable def component (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord) :
    Item5InputComponent → Item5InputComponent.Value :=
  let c := (H (Fin.last j)).1
  let z := KernelChart.z H
  let s := infraredScale D.shell j
  let ζ := 1 + z
  fun kind => match kind with
    | .regular => ⟨if D.loc = .sine ∧ j ≠ 0 ∧ e = [] then
        (V.ordinary.normalize ζ).value else V.prepared H Γ e, none⟩
    | .mass w => ⟨((jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c.1 w)).normalize ζ).value,
        none⟩
    | .oldSlope w a => ⟨fun _ _ _ => 0,
        some ((w, a), ζ⁻¹ * (c.2.1 w a + z * D.unitJet w a))⟩
    | .kinetic w a => ⟨fun _ _ _ => 0, some ((w, a), ζ⁻¹ * -(z * D.unitJet w a))⟩
    | .quartic => ⟨(jetLocalQuartic D.p c.2.2).value, none⟩

/-- A field-bearing finite row before exterior averaging. Positive and
empty allocations use the same centered sites, color rows and histories. -/
noncomputable def unalternated (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : LatticeWindow) (g : JetKernelOneStepPairingData D.p) (e : SourceWord) : Raw :=
  fun n l x =>
    let color {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (he : d.external = n) :=
      item5CenteredContraction d.family d.mask
        (F.internalAt (fun i : Fin d.external => x (Fin.cast he i)) d.pairs)
        e g.value (selection D j) (fun f _ => V.component H Γ f)
        (fun i => l (Fin.cast he i)) (fun i => x (Fin.cast he i))
    (∑ d ∈ F.self n, color d.val.datum d.property) +
      ∑ d ∈ F.branch n, color d.2.val d.2.property

/-- The field-bearing source step, with one exterior average for the
contracted contribution and a separate identity carry. -/
noncomputable def field (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : LatticeWindow) (g : JetKernelOneStepPairingData D.p) (e : SourceWord) : Raw :=
  fun n a x => V.prepared H Γ e n a x +
    jetKernelOneStepAlternating (V.unalternated H Γ F g e n) a x

/-- Ordinary output on the identical empty-word centered contraction.
The anchored reconstruction supplies the exterior average and restores
the chart character. The identity carry is already a jet kernel. -/
noncomputable def ordinaryField (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : LatticeWindow) (g : JetKernelOneStepPairingData D.p) : JetKernel D.p :=
  (D.input H (V.ordinaryInput H)).add
    (JetKernel.ofRelative D.p (fun n a x => V.unalternated H Γ F g [] (n + 1) a x.val))

/-- A positive connected scalar uses the same child allocations and
center window as the field-bearing shell. -/
noncomputable def scalar (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : LatticeWindow) (g : JetKernelOneStepPairingData D.p) (e : PosWord) : ℂ :=
  ∑ d ∈ F.vacuum,
    item5CenteredContraction d.2.family d.2.mask (F.internal (vacuumPairs d.2))
      (e.1 :: e.2) g.value (selection D j) (fun f _ => V.component H Γ f)
      (fun i => (Fin.cast d.2.vacuum i).elim0) (fun i => (Fin.cast d.2.vacuum i).elim0)

/-- The next state takes exactly the fixed ordinary and source trims.
The higher source orders retain all their field-bearing degrees. -/
noncomputable def next (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : Item5JointWindow) (g : JetKernelOneStepPairingData D.p) : Item5CenteredState D where
  ordinary := D.item5FiniteOrdinaryTrim F j (V.ordinaryField H Γ (F.lattice j) g)
  source e :=
    let K := V.field H Γ (F.lattice j) g (e.1 :: e.2)
    if e.2 = [] then D.item5FiniteSourceTrim (j + 1) (F.sourceTrim j) e.1 K else K

end Item5CenteredState

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The simultaneous recursion through both finite remainders. The
history and the prepared pairing are taken from the same cursor. -/
noncomputable def centeredPrefix (B : Item5PrimitivePrefix D) (F : Item5JointWindow) :
    ℕ → Item5CenteredState D
  | 0 => ⟨B.ordinary, B.initial⟩
  | j + 1 => (centeredPrefix B F j).next (j := j) (fun i => B.history i.val) (B.source j) F (B.paired j)

/-- All earlier centered remainders agree after their primitive tables
have been switched, on the same cutoff. -/
theorem replaceBefore_centeredPrefix (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) {j t : ℕ} (hj : j ≤ t) :
    (X.replaceBefore Y t).centeredPrefix F j = Y.centeredPrefix F j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j < t := Nat.lt_of_succ_le hj
    have hH : (fun i : Fin (j + 1) => (X.replaceBefore Y t).history i.val) =
        fun i => Y.history i.val := by
      funext i
      exact ite_eq_left (i.isLt.trans_le hj)
    have hp : (X.replaceBefore Y t).paired j = Y.paired j := ite_eq_left h
    have hs : (X.replaceBefore Y t).source j = Y.source j := ite_eq_left h
    simp only [centeredPrefix, hH, hp, hs, ih h.le]

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
