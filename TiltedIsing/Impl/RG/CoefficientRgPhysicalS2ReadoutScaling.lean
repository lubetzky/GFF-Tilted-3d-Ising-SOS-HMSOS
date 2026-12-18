-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationBridge
import Mathlib.Tactic

/-! # Compact-uniform S2 from scaling on the causal reference prefixes -/

public section

namespace TiltedIsing.Impl.RG

/-- Scaling the actual unrescaled scalar and quartic readouts along the
base chart's causal prefixes transports the normalization and beta.
The comparison uses only the base histories reached at this coupling,
so it can be applied within the common small-activity region
(the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem normalizedPureReferenceBeta_scaling_of_causalReadouts
    (D D₀ : AdaptedInfraredCutoffData) (Δ t : ℝ) :
    let l : CriticalQuarticHistory := fun _ => Δ * t
    let l₀ : CriticalQuarticHistory := fun _ => t
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
    let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet D₀ l₀)
    let U j := criticalCanonicalReferenceUnrescaled D l R₀.z j
    let U₀ j := criticalCanonicalReferenceUnrescaled D₀ l₀ R₀.z j
    (∀ j, criticalReferenceScalarReadout D j (U j) =
      criticalReferenceScalarReadout D₀ j (U₀ j)) →
    (∀ j, ((U j).localReadout (infraredScale D.shell (j + 1))).quartic.re =
      Δ * ((U₀ j).localReadout (infraredScale D₀.shell (j + 1))).quartic.re) →
    R.z = R₀.z ∧ R.Z = R₀.Z ∧
      ∀ j, normalizedPureReferenceBeta D l j = Δ * normalizedPureReferenceBeta D₀ l₀ j := by
  intro l l₀ R R₀ U U₀ hscalar hquartic
  have hrestrict (z : ℕ → ℝ) (j : ℕ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendPrefix (fun i : Fin (j + 1) => z i.val) k = z k := by
    simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  have hstep (A : AdaptedInfraredCutoffData) (u : CriticalQuarticHistory) (j : ℕ) :
      let P := criticalCausalNormalization (criticalCanonicalNormalizationJet A u)
      P.z (j + 1) = criticalReferenceScalarReadout A j
        (criticalCanonicalReferenceUnrescaled A u P.z j) := by
    intro P
    rw [(P.step j).1]
    change criticalReferenceScalarReadout A j
      (criticalCanonicalReferenceUnrescaled A
        (criticalExtendPrefix (fun i : Fin (j + 1) => u i.val))
        (criticalExtendPrefix (fun i : Fin (j + 1) => P.z i.val)) j) = _
    rw [criticalCanonicalReferenceUnrescaled_congr_prefix A j (hrestrict u j) (hrestrict P.z j)]
  have hratio (j : ℕ) : R.z j = R₀.z j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => rw [R.z_zero, R₀.z_zero]
      | succ j =>
        have hp (k : ℕ) (hk : k ≤ j) : R.z k = R₀.z k :=
          ih k (Nat.lt_succ_of_le hk)
        rw [hstep D l, hstep D₀ l₀,
          criticalCanonicalReferenceUnrescaled_congr_prefix D j (fun _ _ => rfl) hp]
        exact hscalar j
  have hZ (j : ℕ) : R.Z j = R₀.Z j := by
    induction j with
    | zero => rw [R.Z_zero, R₀.Z_zero]
    | succ j ih => rw [(R.step j).2, (R₀.step j).2, ih, hratio]
  refine ⟨funext hratio, funext hZ, fun j => ?_⟩
  unfold normalizedPureReferenceBeta
  simp only [sourceRGAction_localPart_mk]
  change ((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout
    (infraredScale D.shell (j + 1))).quartic.re / (1 + R.z (j + 1)) ^ 2 - l j =
      Δ * (((U₀ j).localReadout (infraredScale D₀.shell (j + 1))).quartic.re /
        (1 + R₀.z (j + 1)) ^ 2 - l₀ j)
  rw [funext hratio, show criticalCanonicalReferenceUnrescaled D l R₀.z j = U j from rfl,
    hquartic]
  dsimp only [l, l₀]
  ring

/-- One physical base chart supplies the S2 bound for all the charts
with the same adapted cutoff once their actual causal-prefix readouts
scale. A common radius for the readout comparison suffices
(the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgPhysicalReferenceBeta_uniform_of_S2_and_causalReadoutScaling
    (hS2 : S2) {X : Type*}
    (D : X → AdaptedInfraredCutoffData) (i₀ : X)
    (w₀ : LiquidHoneycombWeights) (F₀ : DressedDispersionSourceFastFamily)
    (y₀ : DressedSourceParameter F₀.s₀.val F₀.bStar)
    (hsource : F₀.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w₀)
    (hchart : S2PhysicalChart F₀ y₀ (D i₀))
    {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hdet : ∀ i, m ≤ |LinearMap.det (D i).A.toLinearEquiv.toLinearMap|)
    (hreadout : ∀ i t, |t| ≤ r →
      let Δ := |LinearMap.det (D i).A.toLinearEquiv.toLinearMap| /
        |LinearMap.det (D i₀).A.toLinearEquiv.toLinearMap|
      let l : CriticalQuarticHistory := fun _ => Δ * t
      let l₀ : CriticalQuarticHistory := fun _ => t
      let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet (D i₀) l₀)
      let U j := criticalCanonicalReferenceUnrescaled (D i) l R₀.z j
      let U₀ j := criticalCanonicalReferenceUnrescaled (D i₀) l₀ R₀.z j
      ∀ j, criticalReferenceScalarReadout (D i) j (U j) =
        criticalReferenceScalarReadout (D i₀) j (U₀ j) ∧
        ((U j).localReadout (infraredScale (D i).shell (j + 1))).quartic.re =
          Δ * ((U₀ j).localReadout (infraredScale (D i₀).shell (j + 1))).quartic.re) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ i t, |t| ≤ ε → ∀ j,
      |normalizedPureReferenceBeta (D i) (fun _ => t) j| ≤
        C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  let d i := |LinearMap.det (D i).A.toLinearEquiv.toLinearMap|
  let M := m / d i₀
  have hd (i : X) : 0 < d i := hm.trans_le (hdet i)
  have hM : 0 < M := div_pos hm (hd i₀)
  obtain ⟨ε₀, C₀, hε₀, hC₀, hb⟩ := s2At_of_S2 hS2 w₀ F₀ hsource y₀ (D i₀) hchart
  refine ⟨min r ε₀ * M, C₀ / M, mul_pos (lt_min hr hε₀) hM, div_pos hC₀ hM, ?_⟩
  intro i t ht j
  let Δ := d i / d i₀
  have hΔ : 0 < Δ := div_pos (hd i) (hd i₀)
  have hsmall : |t / Δ| ≤ min r ε₀ := by
    rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    exact ht.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hdet i) (hd i₀).le)
      (le_of_lt (lt_min hr hε₀)))
  have h := hreadout i (t / Δ) (hsmall.trans (min_le_left _ _))
  have hβ := (normalizedPureReferenceBeta_scaling_of_causalReadouts (D i) (D i₀) Δ
    (t / Δ) (fun k => (h k).1) (fun k => (h k).2)).2.2 j
  rw [mul_div_cancel₀ t hΔ.ne'] at hβ
  rw [hβ, abs_mul, abs_of_pos hΔ]
  have hb' := hb (t / Δ) (hsmall.trans (min_le_right _ _)) j
  rw [abs_div, abs_of_pos hΔ] at hb'
  calc
    _ ≤ Δ * (C₀ * (|t| / Δ) ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) :=
      mul_le_mul_of_nonneg_left hb' hΔ.le
    _ = (C₀ / Δ) * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by field_simp [hΔ.ne']
    _ ≤ _ := by
      gcongr
      exact div_le_div_of_nonneg_right (hdet i) (hd i₀).le

end TiltedIsing.Impl.RG
