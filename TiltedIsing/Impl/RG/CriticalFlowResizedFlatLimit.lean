-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.GMT17Proposition10
public import TiltedIsing.Impl.Reference.GMT17PrintedComparison
public import TiltedIsing.Impl.Reference.GMT17PrintedFlatLimitResizeMarks
import TiltedIsing.Impl.RG.CriticalFlowReferenceInverse
import all TiltedIsing.Impl.RG.CriticalFlowPrintedAdapter
import all TiltedIsing.Impl.Reference.GMT17PrintedFlatLimit
import all TiltedIsing.Impl.Reference.GMT17PrintedMeasuredLimit
import Mathlib.Tactic

/-! # The all-resize gate applied to the measured and flat histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference.GMT17Printed Weak51 Filter
open scoped Topology

/-- Use a single radius and comparison constant to compare each
prefix of the measured trajectory at every resize. Proposition 10
chooses the trajectory with the desired limiting quartic, and the
uniform history marks transfer its vanishing beta to the constant
history (Lemma 5.23 [`lem:reference-localization-comparison`]; the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem packetFour_flatReferenceLimit_on_resizes_of_proposition10
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Proposition10Input) :
    ∃ S R : ℝ, 0 < S ∧ 0 < R ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
            let D := criticalResizeCutoff base cut hcut
            ∀ t : ℝ, |t| ≤ R → Tendsto (normalizedPureReferenceBeta D (fun _ => t)) atTop (𝓝 0) := by
  obtain ⟨S₀, hS₀, r, C, hr, _, hC, hGate⟩ :=
    printedReferenceLocalizationComparisonV2_on_resizes E support hsupport
  obtain ⟨S₁, e, M, q, hS₁, he, hM, hq, hq₁, hMarks⟩ :=
    printedTaylor_betaMarksV2_on_resizes support hsupport
  obtain ⟨S₂, d, B, hS₂, hd, hB, hDet⟩ :=
    printedPhysicalQuartic_detBounds_on_resizes support hsupport
  obtain ⟨r₀, C₀, θ, F, w, hr₀, hC₀, hθ, _, hF, hCard⟩ := hPrinted
  obtain ⟨R₀, hR₀, hHit⟩ := referenceLimit_hitsCanonicalQuartic_of_printedScalarClauses
    F w hr₀ hC₀ hθ.le hF (fun a ha => (hCard a ha).2.1)
    (fun a ha => (hCard a ha).2.2.1) (fun a ha => (hCard a ha).2.2.2)
  let A := 1 + C₀
  have hA : 0 < A := add_pos one_pos hC₀
  let R := min (min (d * R₀) (d * (r / A))) (e / A)
  refine ⟨min S₀ (min S₁ S₂), R, lt_min hS₀ (lt_min hS₁ hS₂),
    lt_min (lt_min (mul_pos hd hR₀) (mul_pos hd (div_pos hr hA))) (div_pos he hA), ?_⟩
  intro W s b P hs i y base cut hcut D t ht
  simp only [le_min_iff] at hs
  obtain ⟨hAna, hMark, hReal⟩ := hMarks W s b P hs.2.1 i y cut hcut
  obtain ⟨hΔd, _⟩ := hDet W s b P hs.2.2 i y cut hcut
  let Δ := |D.A.toLinearEquiv.toLinearMap.det|
  change d ≤ Δ at hΔd
  have hΔ : 0 < Δ := hd.trans_le hΔd
  have htΔ : |t / Δ| ≤ min R₀ (r / A) := by
    rw [abs_div, abs_of_pos hΔ, le_min_iff]
    refine ⟨(div_le_iff₀ hΔ).mpr ?_, (div_le_iff₀ hΔ).mpr ?_⟩
    · exact (ht.trans ((min_le_left _ _).trans (min_le_left _ _))).trans
        ((mul_le_mul_of_nonneg_right hΔd hR₀.le).trans_eq (mul_comm _ _))
    · exact (ht.trans ((min_le_left _ _).trans (min_le_right _ _))).trans
        ((mul_le_mul_of_nonneg_right hΔd (div_nonneg hr.le hA.le)).trans_eq (mul_comm _ _))
  obtain ⟨a, ha, _, hFa, _, hu⟩ := hHit (t / Δ) (htΔ.trans (min_le_left _ _))
  let l (k : ℕ) := Δ * (w a k / 4)
  let η := A * |t / Δ|
  have hη : η ≤ r := by
    dsimp only [η]
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (htΔ.trans (min_le_right _ _))
  have hPhysical : A * |t| ≤ e := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (ht.trans (min_le_right _ _))
  have hl (k : ℕ) : |l k| ≤ e := by
    change |Δ * (w a k / 4)| ≤ e
    rw [abs_mul, abs_of_pos hΔ]
    refine (mul_le_mul_of_nonneg_left (hu k) hΔ.le).trans ?_
    change Δ * (A * |t / Δ|) ≤ e
    rw [abs_div, abs_of_pos hΔ, mul_left_comm Δ A, mul_div_cancel₀ _ hΔ.ne']
    exact hPhysical
  have ht' : |t| ≤ e :=
    (le_mul_of_one_le_left (abs_nonneg _) (by dsimp [A]; linarith only [hC₀])).trans hPhysical
  have hCal : Δ * (F a / 4) = t := by rw [hFa, mul_div_cancel_left₀ _ (by norm_num), mul_div_cancel₀ _ hΔ.ne']
  let τ := (2 : ℝ) ^ (-θ)
  have hτ : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  have hτ₁ : τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hθ)
  have hClose (k : ℕ) : |l k - t| ≤ (Δ * C₀ * a ^ 2 / 4) * τ ^ k := by
    rw [show l k - t = (Δ / 4) * (w a k - F a) by rw [← hCal]; dsimp only [l]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < Δ / 4)]
    have h := mul_le_mul_of_nonneg_left ((hCard a ha).2.2.2 k) (by positivity : 0 ≤ Δ / 4)
    rw [← Real.rpow_natCast τ k, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact h.trans_eq (by ring)
  have hMeasured : Tendsto (fun j => normalizedPureReferenceBeta D l j / Δ) atTop (𝓝 0) := by
    refine measuredV2_tendsto_of_beta_error (w a) _ (F a) (C * η ^ 2) (hCard a ha).2.2.1 ?_
    intro j
    let u : Fin (j + 1) → ℝ := fun k => w a k.val / 4
    let u' := criticalExtendPrefix u
    let p (k : ℕ) := Δ * u' k
    have hu' (k : ℕ) (hk : k ≤ j) : u' k = w a k / 4 := by
      simp only [u', u, criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
    have hp (k : ℕ) (hk : k ≤ j) : p k = l k := congrArg (Δ * ·) (hu' k hk)
    have hw (k : ℕ) (hk : k ≤ j) : 4 * u' k = w a k := by rw [hu' k hk]; ring
    have ha' : Real.log (1 - 4 * u 0 / 32) = a := by
      have hzero : u' 0 = u 0 := by
        simp only [u', criticalExtendPrefix, dite_eq_left (Nat.zero_lt_succ j), Fin.zero_eta]
      rw [← hzero, hw 0 (Nat.zero_le j), (hCard a ha).2.1,
        show (1 - -32 * (Real.exp a - 1) / 32) = Real.exp a by ring, Real.log_exp]
    obtain ⟨_, _, _, V, ell, z, hPrefix, hCompare⟩ := hGate D
      ⟨W, s, b, P, i, y, cut, hcut, hs.1, rfl⟩ j u η (mul_nonneg hA.le (abs_nonneg _))
      hη (fun k => hu k.val)
    rw [ha'] at hPrefix
    have hIncrement := printedPrescribedPrefix_increment_of_trajectory (hCard a ha).1 hPrefix hw
    have hBeta := normalizedPureReferenceBeta_congr_quarticPrefix D j (fun k hk => (hp k hk).symm)
    rw [hBeta]
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D p)).z
    unfold normalizedPureReferenceBeta
    simp only [sourceRGAction_localPart_mk]
    change |((canonicalReferenceRawQuartic D p ρ j).re / (1 + ρ (j + 1)) ^ 2 - p j) / Δ -
      (w a (j + 1) - w a j) / 4| ≤ _
    rw [sub_div, div_right_comm _ _ Δ, show p j / Δ = u' j from mul_div_cancel_left₀ _ hΔ.ne']
    have h := (hCompare j le_rfl).2
    rw [hIncrement] at h
    rw [sub_div (w a (j + 1)) (w a j) 4]
    exact h
  have hMeasured' : Tendsto (normalizedPureReferenceBeta D l) atTop (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ hΔ.ne', zero_mul] using hMeasured.mul_const Δ
  exact flatTaylorBetaV2_tendsto_of_marks D he hM.le hq.le (hq₁.trans criticalTailRatio_lt_one)
    hAna hMark hReal l t _ τ (by positivity) hτ hτ₁ hl ht' hClose hMeasured'

end TiltedIsing.Impl.RG.Packet3
