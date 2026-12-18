-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBetaReadoutDerivative
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! # Localized beta with the reference field ratio -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The quartic increment in the reference field units of §5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. The reference normalization supplies the
outgoing ratio, and the full production action supplies the quartic
coefficient before division. -/
@[expose] noncomputable def KernelChart.betaAtReferenceRatio
    (D : KernelChart) {j : ℕ} (H : Hist j) (B : JetKernel D.p) (zRef : ℂ) : ℂ :=
  quarticIncrement (B.localReadout (infraredScale D.shell (j + 1))).quartic zRef
    (H (Fin.last j)).1.2.2

/-- Apply the quartic readout to an absolutely convergent action differential
and use the independently differentiated reference ratio. In the split of
the proof of Proposition 5.50 [`thm:sharp-source-flow`], the reference recursion supplies the ratio
differential. Fixing it in a prescribed primitive pencil gives `dz = 0`. -/
theorem KernelChart.betaAtReferenceRatio_hasFDerivAt_of_actionDerivative
    (D : KernelChart) {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : Type} (κ b : ℝ) (hκ : 0 < κ) (hb : 1 ≤ b) (H : E → Hist j) (x : E) :
    let s := infraredScale D.shell (j + 1)
    let Q : JetKernelTreeNormParameters :=
      ⟨κ, b, s, zero_lt_one.trans_le hb, div_pos D.shell.dStar.property (by positivity)⟩
    ∀ (B : E → JetKernelTreeFullSpace D.p Q) (dB : E →L[ℂ] JetKernelTreeFullSpace D.p Q)
      (M : I → E → JetKernelTreeFullSpace D.p Q)
      (zRef : E → ℂ) (dz dq : E →L[ℂ] ℂ),
      HasFDerivAt B dB x → (∀ v, HasSum (fun a => M a v) (dB v)) →
      HasFDerivAt zRef dz x → 1 + zRef x ≠ 0 →
      HasFDerivAt (fun y => (H y (Fin.last j)).1.2.2) dq x →
      let l := ((B x).val.localReadout s).quartic
      ∃ dβ : E →L[ℂ] ℂ,
        HasFDerivAt (fun y => D.betaAtReferenceRatio (H y) (B y).val (zRef y)) dβ x ∧
        ∀ v : E, HasSum (fun a =>
          ((1 + zRef x) ^ 2)⁻¹ * (((M a v).val.localReadout s).quartic))
          (dβ v + ((2 * l) / (1 + zRef x) ^ 3) * dz v + dq v) := by
  intro s Q B dB M zRef dz dq hB hM hz hn hq l
  obtain ⟨_, F, _, hF, _⟩ := jetPropagatorMark_readout_clm (p := D.p) Q hκ hb
  let G : JetFlowLocalVector →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
  let L := G.comp F
  have hL (V : JetKernelTreeFullSpace D.p Q) : L V = (V.val.localReadout s).quartic := by
    change G (F V) = _
    rw [hF]
    rfl
  let dl := L.comp dB
  have hl : HasFDerivAt (fun y => ((B y).val.localReadout s).quartic) dl x := by
    simpa only [Function.comp_def, hL, dl] using L.hasFDerivAt.comp x hB
  refine ⟨((1 + zRef x) ^ 2)⁻¹ • dl - ((2 * l) / (1 + zRef x) ^ 3) • dz - dq,
    quarticIncrement_hasFDerivAt_of_readouts hl hz hq hn, ?_⟩
  intro v
  have hsum := (L.hasSum (hM v)).mul_left (((1 + zRef x) ^ 2)⁻¹)
  have he :
      (((1 + zRef x) ^ 2)⁻¹ • dl - ((2 * l) / (1 + zRef x) ^ 3) • dz - dq) v +
        ((2 * l) / (1 + zRef x) ^ 3) * dz v + dq v =
      ((1 + zRef x) ^ 2)⁻¹ * L (dB v) := by
    change _ * L (dB v) - _ * dz v - dq v + _ * dz v + dq v = _
    ring
  rw [he]
  simpa only [hL] using hsum

end TiltedIsing.Impl.RG.Packet3
