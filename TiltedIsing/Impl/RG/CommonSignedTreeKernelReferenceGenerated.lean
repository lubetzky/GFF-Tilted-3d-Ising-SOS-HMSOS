-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelHistory

/-! # Kernel history with reference field normalization -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The normalized local quartics through the current shell. -/
def quarticPrefix {j : ℕ} (h : Hist j) : Fin (j + 1) → ℂ :=
  fun i => (h i).1.2.2

/-- The incoming field ratio increments through the current shell. -/
def ratioPrefix {j : ℕ} (h : Hist j) : Fin (j + 1) → ℂ :=
  fun i => (h i).2

/-- A causal scalar readout on quartic and incoming-ratio prefixes. The complex
domain also allows a reference functional extending a real readout. -/
abbrev ReferenceScalar :=
  (j : ℕ) → (Fin (j + 1) → ℂ) → (Fin (j + 1) → ℂ) → ℂ

/-- Agreement required when a complex reference functional is used to
extend a real one. Both evaluations use the same quartic and ratio
prefixes. The agreement is supplied by the reference recursion's owner. -/
def ReferenceScalar.AgreesOnReal (referenceScalar : ReferenceScalar)
    (realScalar : (j : ℕ) → (Fin (j + 1) → ℝ) → (Fin (j + 1) → ℝ) → ℝ) : Prop :=
  ∀ j q z, referenceScalar j (fun i => (q i : ℂ)) (fun i => (z i : ℂ)) =
    (realScalar j q z : ℂ)

/-- Read the outgoing coordinates using the supplied ratio. The quadratic
entries are stored in incoming units, with the reference kinetic term removed
from the slope. The quartic is already in outgoing units. See §5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. -/
noncomputable def KernelChart.readAtRatio (D : KernelChart) {j : ℕ}
    (B : JetKernel D.p) (z : ℂ) : JetFlowLocalVector :=
  let c := B.localReadout (infraredScale D.shell (j + 1))
  (c.nu, c.slope - z • D.unitJet, c.quartic / (1 + z) ^ 2)

/-- Advance the chart using the reference scalar of the current prefixes.
The slope stored here is the residual before division by the outgoing divisor.
The next preparation performs that division on the quadratic and inserts the
normalized quartic once. -/
noncomputable def KernelChart.referenceAdvance (D : KernelChart)
    (referenceScalar : ReferenceScalar) {j : ℕ} (u : KernelState D j) :
    KernelState D (j + 1) :=
  let B := D.step u.1 u.2
  let z := referenceScalar j (quarticPrefix u.1) (ratioPrefix u.1)
  let h := Fin.snoc u.1 (D.readAtRatio (j := j) B z, z)
  (h, D.next h B)

/-- Construct the physical states using a supplied causal reference scalar,
starting at `z₀ = 0`. Each step reads the outgoing locals from the full action.
See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`], for the admissibility argument for the
reference recursion. -/
noncomputable def KernelChart.referenceGenerated (D : KernelChart)
    (referenceScalar : ReferenceScalar) (V : JetKernel D.p) (v₀ : JetFlowLocalVector) :
    (j : ℕ) → KernelState D j
  | 0 => (fun _ => (v₀, 0), V)
  | j + 1 => D.referenceAdvance referenceScalar (D.referenceGenerated referenceScalar V v₀ j)

/-- The scalar stored at the successor is the reference evaluation on the
same prefixes used to compute the physical step. -/
theorem KernelChart.referenceAdvance_ratio (D : KernelChart)
    (referenceScalar : ReferenceScalar) {j : ℕ} (u : KernelState D j) :
    KernelChart.z (D.referenceAdvance referenceScalar u).1 =
      referenceScalar j (quarticPrefix u.1) (ratioPrefix u.1) := by
  simp [KernelChart.referenceAdvance, KernelChart.z]

/-- The successor extends the history used for the current physical action. -/
theorem KernelChart.referenceAdvance_castSucc (D : KernelChart)
    (referenceScalar : ReferenceScalar) {j : ℕ} (u : KernelState D j) (i : Fin (j + 1)) :
    (D.referenceAdvance referenceScalar u).1 i.castSucc = u.1 i := by
  simp [KernelChart.referenceAdvance]

end TiltedIsing.Impl.RG.Packet3
