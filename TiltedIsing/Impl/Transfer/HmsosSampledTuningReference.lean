-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalChart
public import TiltedIsing.Impl.RG.CoefficientRgSampledCompactReferenceBounds
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceRatios
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import Mathlib.Tactic

/-! # Scalar normalization estimates on the common tuning chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The same reference shells give continuity of the sampled normalization
at finite prefixes and the quadratic estimate needed to use the ordinary
shell budget. The positive cutoff ceiling, history radius and constant
precede the selected first step, weight and matching parameter
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem hmsosI103SampledTuningReference_of_supportBound
    (support : ℝ) (hSupport : 0 < support) :
    ∃ (C : JetFlowConstants) (capScale r L m d : ℝ),
      0 < capScale ∧ 0 < r ∧ 0 < L ∧ 0 < m ∧ 0 < d ∧ @JetFlowCalculusBounds coefficientRgReferenceSampler C ∧
    ∀ {I : Type} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
      (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
      (A : HmsosI103SampledPhysicalChartAt I S),
      S.s.val ≤ capScale → S.constants.scale ≤ support * S.s.val →
      (∀ v (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
        SourceRGShellBounds (A.cutoff v) k C.κ C.c₁ C.cΓ (criticalComplexShells (A.cutoff v) z true k)) ∧
      (∀ v, m ≤ ‖linearDispersion (A.cutoff v).shell 0 (jetMomentumBasis 0)‖ ∧
        d ≤ |LinearMap.det (A.cutoff v).A.toLinearEquiv.toLinearMap|) ∧
      ∀ v (l : ℕ → ℝ) e, 0 ≤ e → e ≤ r → (∀ k, |l k| ≤ e) →
        ∀ j, |(criticalCausalNormalization (criticalCanonicalNormalizationJet (A.cutoff v) l)).z (j + 1)| ≤
          L * e ^ 2 := by
  obtain ⟨C, s, m, d, dmax, hs, hm, hd, _, hC, hRef⟩ :=
    coefficientRgSampledCompactReferenceShells_of_supportBound support hSupport
  let X := {t : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    t.2.1.source.chart = kasteleynFamilyChart t.1 ∧
    firstStepFamilyMovingSupportConstant t.2.1.source ≤ support ∧ t.2.1.s₀.val ≤ s ∧
    S2PhysicalChart t.2.1 t.2.2.1 t.2.2.2}
  let D (t : X) := t.val.2.2.2
  have h (t : X) := hRef t.val.1 t.val.2.1 t.property.1 t.property.2.1 t.property.2.2.1
    t.val.2.2.1 (D t) t.property.2.2.2
  obtain ⟨r, L, hr, hL, hRatio⟩ := coefficientRgCanonicalReferenceRatios_of_shellControl
    D (1 / 96) C.κ C.c₁ C.cΓ m (by norm_num) C.κ_pos C.c₁_pos C.cΓ_pos hm
    (fun t => (h t).2.1) (by
      intro t z k hz hk
      rw [criticalCanonicalReferencePairing_eq_complex _ z hz k]
      exact ((h t).2.2.2.2 (fun i => (z i : ℂ)) k
        (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hk)).1.2)
  refine ⟨C, s, r, L, m, d, hs, hr, hL, hm, hd, hC, ?_⟩
  intro I W cap extExponent extBound S A hScale hSupportS
  let t (v : I × DressedSourceParameter S.s.val S.b.val) : X :=
    ⟨⟨(A.weight v).val.toLiquidHoneycombWeights, (S.exactZero (A.weight v)).toFast,
      A.parameter v, A.cutoff v⟩, S.chart_eq (A.weight v), (by
        apply le_of_mul_le_mul_right _ S.s.property
        have h := S.support_le (A.weight v)
        rw [S.s_eq (A.weight v)] at h
        exact h.trans hSupportS), (by
      change (S.exactZero (A.weight v)).s₀.val ≤ s
      rw [S.s_eq (A.weight v)]
      exact hScale), A.physical_chart v⟩
  refine ⟨fun v => (h (t v)).2.2.2.2, fun v => ⟨(h (t v)).2.1, (h (t v)).2.2.1⟩, ?_⟩
  intro v l e he her hl j
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (A.cutoff v) l)
  obtain ⟨hZ, hZratio⟩ := hRatio (t v) l e he her hl
  have hR : |R.Z (j + 1) / R.Z j - 1| ≤ L * e ^ 2 := hZratio j
  have hZ' : 0 < R.Z j := hZ j
  rw [(R.step j).2, mul_comm, mul_div_cancel_right₀ _ hZ'.ne', add_sub_cancel_left] at hR
  exact hR

end TiltedIsing.Impl.Transfer
