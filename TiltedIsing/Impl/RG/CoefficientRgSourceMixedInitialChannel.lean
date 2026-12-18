-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialChannelMass
public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerAllocationSum
public import TiltedIsing.Impl.RG.CoefficientRgSourceOrdinaryChildMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJetTransport
import Mathlib.Tactic

/-! # Ordinary and sourced children in the first sampled infrared shell -/

public section

namespace TiltedIsing.Impl.RG

open Classical Topology Lozenge
open scoped ENNReal NNReal

/-- In a vacuum channel every field is contracted. Rescaling the
pairing removes exactly the product of field powers inserted into the
child kernels, before any spatial sum (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGVacuumChannel_norm_eq_rescaled
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {s : ℝ} (hs : 0 < s) {r q : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + 0) → JetLeg × (ℤ × ℤ))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) :
    let C (P : JetKernelOneStepPairingData p) :=
      jetKernelOneStepCovariance P.value (fun i => z (Fin.castAdd 0 i))
    ‖jetKernelOneStepInputProduct a (fun i α x => (s : ℂ) ^ jetWordOrder α * K i α x) z *
        renormalizedVertexBBFChannel a (C (sourceRGRescaledPairing g s)) h.1.val h.2.val‖ =
      ‖jetKernelOneStepInputProduct a K z *
        renormalizedVertexBBFChannel a (C g) h.1.val h.2.val‖ := by
  intro C
  let L (i : Fin (r + 1)) := ‖K i (fun j => (z ((a.words i).get j)).1)
    (fun j => (z ((a.words i).get j)).2)‖
  have hchan (P : JetKernelOneStepPairingData p) :
      ‖renormalizedVertexBBFChannel a (C P) h.1.val h.2.val‖ =
        ‖sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val (C P)‖ := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    simp only [renormalizedVertexBBFChannel, sourceShellHistoryValue, norm_mul, hε,
      firstTree_unitSign_norm, one_mul]
    have hc := renormalizedExternalExtractionCost_eq_one 0
    unfold renormalizedExternalExtractionCost at hc
    rw [hc, mul_one]
  have hScale := sourceRGCenteredHistory_withChildJetWeight g hs a h z L none none 0 0
  dsimp only at hScale
  simp only [sourceShellHistoryMoveSite, zero_mul, zero_sub, norm_neg, jetWordOrder,
    Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, pow_zero, one_mul] at hScale
  simp only [norm_mul, jetKernelOneStepInputProduct, norm_prod, hchan, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [mul_comm, mul_comm (∏ i, L i)]
  exact hScale

end TiltedIsing.Impl.RG

end
