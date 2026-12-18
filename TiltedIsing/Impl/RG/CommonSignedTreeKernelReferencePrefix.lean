-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelReferenceGenerated
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksReferenceBeta

/-! # Consumers of one shared reference-normalized prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Adding back the reference kinetic term recovers the entire physical
slope, including its component parallel to the unit jet. -/
theorem KernelChart.readAtRatio_reassemble_slope (D : KernelChart) {j : ℕ}
    (B : JetKernel D.p) (z : ℂ) :
    (D.readAtRatio (j := j) B z).2.1 + z • D.unitJet =
      (B.localReadout (infraredScale D.shell (j + 1))).slope := by
  exact sub_add_cancel _ _

/-- The sequence of stored coordinates in the reference-generated states. -/
noncomputable def KernelChart.referenceHistory (D : KernelChart)
    (referenceScalar : ReferenceScalar) (V : JetKernel D.p) (v₀ : JetFlowLocalVector)
    (j : ℕ) : JetFlowLocalVector × ℂ :=
  (D.referenceGenerated referenceScalar V v₀ j).1 (Fin.last j)

/-- Restricting the common schedule to a finite prefix recovers exactly
the coordinates of the generated state at that depth. -/
theorem KernelChart.referenceGenerated_prefix_eq (D : KernelChart)
    (referenceScalar : ReferenceScalar) (V : JetKernel D.p) (v₀ : JetFlowLocalVector)
    (j : ℕ) (i : Fin (j + 1)) :
    (D.referenceGenerated referenceScalar V v₀ j).1 i =
      D.referenceHistory referenceScalar V v₀ i.val := by
  induction j with
  | zero =>
    have hi : i.val = 0 := by have h := i.isLt; omega
    rw [show i = Fin.last 0 from Fin.ext hi]
    rfl
  | succ j ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rfl
    · change (D.referenceAdvance referenceScalar (D.referenceGenerated referenceScalar V v₀ j)).1
        k.castSucc = _
      rw [D.referenceAdvance_castSucc]
      exact ih k

/-- The prescribed action on the generated reference history and the
self-consistent construction use the same physical input at every shell.
This allows prescribed-history estimates to be applied directly once the
history is known to be admissible. -/
theorem KernelChart.referenceGenerated_eq_prescribed (D : KernelChart)
    (referenceScalar : ReferenceScalar) (V : JetKernel D.p) (v₀ : JetFlowLocalVector) (j : ℕ) :
    (D.referenceGenerated referenceScalar V v₀ j).2 =
      D.prescribed V (D.referenceHistory referenceScalar V v₀) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let u := D.referenceGenerated referenceScalar V v₀
    let h := D.referenceHistory referenceScalar V v₀
    have hh (k : ℕ) : (u k).1 = fun i => h i.val :=
      funext (D.referenceGenerated_prefix_eq referenceScalar V v₀ k)
    change D.next (u (j + 1)).1 (D.step (u j).1 (u j).2) =
      D.next (fun i => h i.val) (D.step (fun i => h i.val) (D.prescribed V h j))
    rw [hh (j + 1), hh j, show (u j).2 = D.prescribed V h j from ih]

/-- The local and beta observations of a physical action on the common
prefix. Only the quartic and incoming ratios enter the reference scalar.
The other output coordinates are taken from the full action. -/
noncomputable def KernelChart.referenceObservation (D : KernelChart)
    (referenceScalar : ReferenceScalar) {j : ℕ} (H : Hist j) (B : JetKernel D.p) :
    JetFlowLocalVector × (ℂ × ℂ) :=
  let z := referenceScalar j (quarticPrefix H) (ratioPrefix H)
  (D.readAtRatio (j := j) B z, z, D.betaAtReferenceRatio H B z)

/-- On the reference successor, beta is exactly the change in the
stored normalized quartic. The physical observation and the successor
use the same reference prefix. -/
theorem KernelChart.referenceAdvance_beta_eq_quarticChange (D : KernelChart)
    (referenceScalar : ReferenceScalar) {j : ℕ} (u : KernelState D j) :
    ((D.referenceAdvance referenceScalar u).1 (Fin.last (j + 1))).1.2.2 -
      (u.1 (Fin.last j)).1.2.2 =
      (D.referenceObservation referenceScalar u.1 (D.step u.1 u.2)).2.2 := by
  simp only [KernelChart.referenceAdvance, Fin.snoc_last, KernelChart.readAtRatio,
    KernelChart.referenceObservation, KernelChart.betaAtReferenceRatio, quarticIncrement]

/-- Source coefficient laws on the same reference-generated states used by
the physical action and its local observations. -/
def KernelChart.referenceSourceCoefficientLaw (D : KernelChart)
    (referenceScalar : ReferenceScalar) (V : JetKernel D.p) (v₀ : JetFlowLocalVector)
    (R : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (j : ℕ) : Prop :=
  SourceLaw (D.sourcePrefix (D.referenceGenerated referenceScalar V v₀) R l j)

end TiltedIsing.Impl.RG.Packet3
