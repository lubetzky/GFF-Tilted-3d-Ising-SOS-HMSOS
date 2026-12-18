-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneSourceTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneOrdinaryTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneImageFibre

/-! # Recursive finite prepared plane children and pinned image readouts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

/-- Freeze the physical history and then cut the independent connected,
primitive and sampling sums. The UV covariance correction has its own
window, as do the subsequent native shells. -/
structure PhysicalT3PlanePrefixCutoff where
  correction : PhysicalT3PlaneShellCutoff
  shell : ℕ → PhysicalT3PlaneShellCutoff
  ordinaryTrim : ℕ → PhysicalT3PlaneOrdinaryCutoff
  sourceTrim : ℕ → PhysicalT3PlaneSourceCutoff

/-- The unsubtracted part of preparation. For the empty word the
kinetic coefficient is removed before normalization. -/
@[expose] noncomputable def physicalT3PlanePrepareBefore (D : KernelChart)
    {k : ℕ} (H : Hist k) (V : SourceWord → Raw) : SourceWord → Raw
  | [] => sourceRGRawAdd (V []) ((D.kin k (KernelChart.z H)).smul (-1)).value
  | e :: es => V (e :: es)

/-- The prescribed insertions are already in the new field units. -/
@[expose] noncomputable def physicalT3PlanePrepareLocal (D : KernelChart)
    {k : ℕ} (H : Hist k) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) : SourceWord → Raw
  | [] => (if k = 0 then JetKernel.zero D.p else jetLocalQuartic D.p (H (Fin.last k)).1.2.2).value
  | e :: es => if k ≠ 0 ∧ es = [] then sourceLocal e (l e) else fun _ _ _ => 0

/-- Prepare the raw input with precisely the terms of `sourceInput`. -/
@[expose] noncomputable def physicalT3PlanePrepare (D : KernelChart)
    {k : ℕ} (H : Hist k) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (V : SourceWord → Raw) (w : SourceWord) : Raw :=
  sourceRGRawAdd (sourceRGRawNormalize (1 + KernelChart.z H) (physicalT3PlanePrepareBefore D H V w))
    (physicalT3PlanePrepareLocal D H l w)

/-- On a supplied native state this preparation is the actual
`sourceInput`, including the ordinary branch at the empty source word. -/
theorem physicalT3PlanePrepare_eq_sourceInput (D : KernelChart) {k : ℕ}
    (u : KernelState D k) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (R : PosWord → Raw) :
    physicalT3PlanePrepare D u.1 l (fun w => match w with
      | [] => u.2.value
      | e :: es => R (e,es)) = D.sourceInput u R l := by
  funext w
  cases w <;> rfl

/-- Preserve the lower occurrences when normalizing and inserting the
prescribed terms. The kinetic subtraction and the prescribed insertion
have separate addresses. -/
@[expose] noncomputable def physicalT3PlanePrepareRows (D : KernelChart)
    {k : ℕ} (H : Hist k) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (R : PhysicalT3PlaneCoefficientRows) : PhysicalT3PlaneCoefficientRows :=
  fun w n a x =>
    let prior := match w with
      | [] => (R [] n a x).add (PhysicalT3PlaneRows.single
          (((D.kin k (KernelChart.z H)).smul (-1)).value n a x))
      | e :: es => R (e :: es) n a x
    (prior.scale ((1 + KernelChart.z H)⁻¹ ^ (n / 2))).add
      (PhysicalT3PlaneRows.single (physicalT3PlanePrepareLocal D H l w n a x))

/-- Preparation keeps the finite coefficient sum at every ordered
word, also when the word carries no source. -/
theorem physicalT3PlanePrepareRows_total_of_childTotals
    (D : KernelChart) {k : ℕ} (H : Hist k) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (R : PhysicalT3PlaneCoefficientRows) (V : SourceWord → Raw)
    (h : ∀ w n a x, (R w n a x).total = V w n a x) (w : SourceWord) (n a x) :
    (physicalT3PlanePrepareRows D H l R w n a x).total =
      physicalT3PlanePrepare D H l V w n a x := by
  cases w <;> simp only [physicalT3PlanePrepareRows, physicalT3PlanePrepare,
    physicalT3PlanePrepareBefore, sourceRGRawAdd, sourceRGRawNormalize,
    PhysicalT3PlaneRows.total_add, PhysicalT3PlaneRows.total_scale,
    PhysicalT3PlaneRows.total_single, h]

/-- The finite successor of the plane prefix before preparation. In
the empty branch this cuts the ordinary Taylor remainder of `next`.
In the positive branches it cuts the corresponding term of `sourceNext`. -/
@[expose] noncomputable def physicalT3PlaneNext
    (D : KernelChart) {k : ℕ} (F : PhysicalT3PlanePrefixCutoff) (H : Hist (k+1))
    (U : SourceWord → Raw) : SourceWord → Raw
  | [] => sourceRGRawAdd (D.oldLocal H).value
      (physicalT3PlaneOrdinaryTrim D (k+1) (F.ordinaryTrim k) (U []))
  | [e] => physicalT3PlaneSourceTrim D (k+1) (F.sourceTrim k) e (U [e])
  | e :: f :: es => U (e :: f :: es)

/-- The same three successor branches on the original nested histories. -/
@[expose] noncomputable def physicalT3PlaneNextRows
    (D : KernelChart) {k : ℕ} (F : PhysicalT3PlanePrefixCutoff) (H : Hist (k+1))
    (R : PhysicalT3PlaneCoefficientRows) : PhysicalT3PlaneCoefficientRows
  | [], n, a, x => (PhysicalT3PlaneRows.single ((D.oldLocal H).value n a x)).add
      (physicalT3PlaneOrdinaryTrimRows D (k+1) (F.ordinaryTrim k) R n a x)
  | [e], n, a, x => physicalT3PlaneSourceTrimRows D (k+1) (F.sourceTrim k) e (R [e]) n a x
  | e :: f :: es, n, a, x => R (e :: f :: es) n a x

private theorem physicalT3PlaneNextRows_total
    (D : KernelChart) {k : ℕ} (F : PhysicalT3PlanePrefixCutoff) (H : Hist (k+1))
    (R : PhysicalT3PlaneCoefficientRows) (U : SourceWord → Raw)
    (h : ∀ w n a x, (R w n a x).total = U w n a x) (w : SourceWord) (n a x) :
    (physicalT3PlaneNextRows D F H R w n a x).total = physicalT3PlaneNext D F H U w n a x := by
  cases w with
  | nil =>
    simp only [physicalT3PlaneNextRows, physicalT3PlaneNext, sourceRGRawAdd,
      PhysicalT3PlaneRows.total_add, PhysicalT3PlaneRows.total_single,
      physicalT3PlaneOrdinaryTrimRows_total_of_childTotals _ _ _ _ _ (h [])]
  | cons e es =>
    cases es with
    | nil =>
      exact physicalT3PlaneSourceTrimRows_total_of_childTotals _ _ _ _ _ _ (h [e]) n a x
    | cons f es => exact h (e :: f :: es) n a x

/-- The independently truncated prepared input. The first line is the
fixed UV covariance correction of the compensated outer input.
Subsequent lines use the actual prescribed ratios and locals at each
depth. This evaluator has no BBF row-address argument. -/
@[expose] noncomputable def physicalT3PlanePrepared
    (D : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (k : ℕ) → Hist k)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (gc : JetKernelOneStepPairingData p) (outer : SourceWord → Raw) :
    ℕ → SourceWord → Raw
  | 0 => physicalT3PlanePrepare D (H 0) (l 0) (F.correction.field gc outer)
  | k+1 => physicalT3PlanePrepare D (H (k+1)) (l (k+1))
      (physicalT3PlaneNext D F (H (k+1))
        (F.shell k |>.field (D.pair (H k)) (physicalT3PlanePrepared D F H l gc outer k)))

/-- The nested prepared family places every contracted occurrence
below its own parent slot. It preserves the source allocation, native
output permutation, internal positions and residual deletion history
at every depth, including the UV correction. -/
@[expose] noncomputable def physicalT3PlanePreparedRows
    (D : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (k : ℕ) → Hist k)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (gc : JetKernelOneStepPairingData p) (outer : PhysicalT3PlaneCoefficientRows) :
    ℕ → PhysicalT3PlaneCoefficientRows
  | 0 => physicalT3PlanePrepareRows D (H 0) (l 0) (F.correction.fieldRows gc outer)
  | k+1 => physicalT3PlanePrepareRows D (H (k+1)) (l (k+1))
      (physicalT3PlaneNextRows D F (H (k+1))
        (F.shell k |>.fieldRows (D.pair (H k)) (physicalT3PlanePreparedRows D F H l gc outer k)))

/-- From the finite outer coefficient identity, recursion gives the
prepared child identity at any queried word and plane slot tuple. -/
theorem physicalT3PlanePreparedRows_total_of_outerTotals
    (D : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (k : ℕ) → Hist k)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (gc : JetKernelOneStepPairingData p)
    (outer : SourceWord → Raw) (R : PhysicalT3PlaneCoefficientRows)
    (h : ∀ w n a x, (R w n a x).total = outer w n a x)
    (k : ℕ) (w : SourceWord) (n a x) :
    (physicalT3PlanePreparedRows D F H l gc R k w n a x).total =
      physicalT3PlanePrepared D F H l gc outer k w n a x := by
  induction k generalizing w n with
  | zero =>
    exact physicalT3PlanePrepareRows_total_of_childTotals _ _ _ _ _
      (F.correction.fieldRows_total_of_childTotals gc R outer h) w n a x
  | succ k ih =>
    refine physicalT3PlanePrepareRows_total_of_childTotals _ _ _ _ _ ?_ w n a x
    exact physicalT3PlaneNextRows_total _ _ _ _ _
      ((F.shell k).fieldRows_total_of_childTotals (D.pair (H k)) _ _ ih)

/-- The finite plane readout on a single pinned image. Both independent
evaluators use the same prepared coefficients. The scalar and field
addresses can be taken separately, before querying any other image. -/
theorem physicalT3PlaneReadAtImage_of_outerTotals
    (D : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (k : ℕ) → Hist k)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (gc : JetKernelOneStepPairingData p)
    (outer : SourceWord → Raw) (R : PhysicalT3PlaneCoefficientRows)
    (h : ∀ w n a x, (R w n a x).total = outer w n a x)
    (k : ℕ) (T : RGTorusShape) {m : ℕ} (w : Fin (m + 1) → CoefficientRgEdge)
    (γ : Fin m → rgPeriodLattice T.basis) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let v := List.ofFn (vacuumLiftedSourceEdge T w γ)
    let C := F.shell k
    let g := D.pair (H k)
    let input := physicalT3PlanePrepared D F H l gc outer k
    let rows := physicalT3PlanePreparedRows D F H l gc R k
    (C.scalarRows g rows v).total = C.scalarRead g input v ∧
      (C.fieldRows g rows v n a x).total = C.field g input v n a x := by
  intro v C g input rows
  have hc := physicalT3PlanePreparedRows_total_of_outerTotals D F H l gc outer R h k
  exact ⟨C.scalarRows_total_of_childTotals g rows input hc v,
    C.fieldRows_total_of_childTotals g rows input hc v n a x⟩

end TiltedIsing.Impl.RG.Packet3
