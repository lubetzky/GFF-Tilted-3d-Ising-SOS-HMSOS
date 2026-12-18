-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGateRevised
public import TiltedIsing.Impl.RG.CriticalFlowPrintedAdapter
import all TiltedIsing.Impl.RG.CriticalFlowPrintedAdapter
import all TiltedIsing.Impl.RG.CriticalFlowUniformScalarContinuity
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets

/-! # Physical schedules from the versioned printed comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Filter
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.GMT17Native
open scoped Topology

private theorem physicalIncrement_le_of_canonicalIncrement
    {Δ M Q d u v E : ℝ} (hΔ : 0 < Δ) (hM : Δ ≤ M) (hE : 0 ≤ E)
    (h : |Q / Δ / d - u - v| ≤ E) :
    |Q / d - Δ * u - Δ * v| ≤ M * E := by
  have heq : Q / d - Δ * u - Δ * v = Δ * (Q / Δ / d - u - v) := by
    rw [mul_sub, mul_sub, ← mul_div_assoc, mul_div_cancel₀ _ hΔ.ne']
  rw [heq, abs_mul, abs_of_pos hΔ]
  exact (mul_le_mul_of_nonneg_left h hΔ.le).trans (mul_le_mul_of_nonneg_right hM hE)

/-- The genuine GMT17 Proposition 10 trajectory gives the prescribed physical schedule
for the versioned comparison. In Lemma 5.23 [`lem:reference-localization-comparison`]; the proof of Lemma 5.23 [`lem:reference-localization-comparison`], the printed
limit is (4t/Δ), the finite physical history is (Δw_k/4), and each
canonical comparison error acquires one factor of (Δ). The scale and
amplitude caps are fixed before the member and depth. -/
theorem physicalPacketFour_trajectoryComparison_of_printedLocalizationV2
    (support : ℝ) (hsupport : 0 < support) (S : ℝ) (hS : 0 < S)
    (hLocalization : ReferenceLocalizationComparisonV2 (physicalPacketFourNativeCharts support S))
    (hPrinted : GMT17Proposition10Input) :
    PhysicalPacketFourTrajectoryComparison support := by
  obtain ⟨r,C,hr,_,hC,hGate⟩ := hLocalization
  obtain ⟨rP,CP,θ,F,w,hrP,hCP,hθ,_,hF,hProp⟩ := hPrinted
  obtain ⟨e,he,hSelect⟩ := referenceLimit_hitsCanonicalQuartic_of_printedScalarClauses
    F w hrP hCP hθ.le hF (fun a ha => (hProp a ha).2.1)
    (fun a ha => (hProp a ha).2.2.1) (fun a ha => (hProp a ha).2.2.2)
  obtain ⟨SR,rR,hSR,hrR,hRe⟩ := physicalPacketFour_referenceBeta_eq_re_prefix_on_member support hsupport
  obtain ⟨I,M,SD,_,_,_,_,hI,hM,hSD,_,_,_,_,hChart⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let A := 1 + CP
  let m := (2 * I ^ 2)⁻¹
  let U := 2 * M ^ 2
  have hA : 0 < A := add_pos one_pos hCP
  have hm : 0 < m := by dsimp only [m]; positivity
  let R := min (m * min e (r / A)) (rR / A)
  refine ⟨min S (min SR SD), R, A, lt_min hS (lt_min hSR hSD),
    lt_min (mul_pos hm (lt_min he (div_pos hr hA))) (div_pos hrR hA), hA, ?_⟩
  intro W s b P hs i y D t ht
  have hD : D ∈ physicalPacketFourNativeCharts support S :=
    ⟨W,s,b,P,i,y,hs.trans (min_le_left _ _),rfl⟩
  have hSR' : s.val ≤ SR := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hSD' : s.val ≤ SD := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hOps := hChart i.val (P.fast i) rfl (P.support_eq i).le hSD' y (P.O i y) (P.chart i y)
  let Δ := |D.A.toLinearEquiv.toLinearMap.det|
  have hΔlo : m ≤ Δ := coefficientRgAdaptedChart_det_lower_of_inverseNorm _ hI hOps.1
  have hΔhi : Δ ≤ U := packetFour_det_le_of_opNorm D.A.toContinuousLinearMap hM.le hOps.2.1
  have hΔ : 0 < Δ := hm.trans_le hΔlo
  have htΔ : |t / Δ| ≤ min e (r / A) := by
    rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    exact (ht.trans (min_le_left _ _)).trans (by
      rw [mul_comm m]
      exact mul_le_mul_of_nonneg_left hΔlo (le_min he.le (div_nonneg hr.le hA.le)))
  have htR : A * |t| ≤ rR := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (ht.trans (min_le_right _ _))
  obtain ⟨a,ha,_,_,hLim,hBound⟩ := hSelect (t/Δ) (htΔ.trans (min_le_left _ _))
  let l₀ (k : ℕ) := w a k / 4
  let l (k : ℕ) := Δ * l₀ k
  let η := A * |t / Δ|
  have hη : η ≤ r := by
    change A * |t / Δ| ≤ r
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (htΔ.trans (min_le_right _ _))
  have hl (k : ℕ) : |l k| ≤ A * |t| := by
    change |Δ * l₀ k| ≤ _
    rw [abs_mul, abs_of_pos hΔ]
    calc
      _ ≤ Δ * (A * |t / Δ|) := mul_le_mul_of_nonneg_left (hBound k) hΔ.le
      _ = _ := by rw [abs_div, abs_of_pos hΔ]; field_simp
  have hlim : Tendsto l atTop (𝓝 t) := by
    simpa only [l, l₀, mul_div_cancel₀ _ hΔ.ne'] using hLim.const_mul Δ
  refine ⟨l, U * (C * η ^ 2), hlim, hl, fun j => ?_⟩
  let u : Fin (j + 1) → ℝ := fun k => l₀ k.val
  let u' := criticalExtendPrefix u
  let p (k : ℕ) := Δ * u' k
  have hp₀ (k : ℕ) (hk : k ≤ j) : u' k = l₀ k := by
    simp only [u', u, criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  have hp (k : ℕ) (hk : k ≤ j) : p k = l k := congrArg (Δ * ·) (hp₀ k hk)
  have hw (k : ℕ) (hk : k ≤ j) : 4 * u' k = w a k := by
    rw [hp₀ k hk]
    dsimp only [l₀]
    ring
  have ha' : Real.log (1 - 4 * u 0 / 32) = a := by
    have hw₀ : u' 0 = u 0 := by
      simp only [u', criticalExtendPrefix, dite_eq_left (Nat.zero_lt_succ j), Fin.zero_eta]
    rw [← hw₀, hw 0 (Nat.zero_le j), (hProp a ha).2.1,
      show (1 - -32 * (Real.exp a - 1) / 32) = Real.exp a by ring, Real.log_exp]
  obtain ⟨_,_,_,V,ell,z,hPrefix,hCompare⟩ :=
    hGate D hD j u η (mul_nonneg hA.le (abs_nonneg _)) hη (fun k => hBound k.val)
  rw [ha'] at hPrefix
  have hIncrement := printedPrescribedPrefix_increment_of_trajectory (hProp a ha).1 hPrefix hw
  have hBeta : (coefficientRgComplexReferencePrefixBeta D j (fun k => (l k.val : ℂ))).re =
      normalizedPureReferenceBeta D p j :=
    (hRe W s b P hSR' i y l (fun k => (hl k).trans htR) j).symm.trans
      (normalizedPureReferenceBeta_congr_quarticPrefix D j (fun k hk => (hp k hk).symm))
  let a₂ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hpow : a₂ ^ j = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
    rw [← Real.rpow_natCast a₂ j, show a₂ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) from rfl,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D p)).z
  have hCanonical : |(canonicalReferenceRawQuartic D p ρ j).re / Δ / (1 + ρ (j + 1)) ^ 2 -
      u' j - (l₀ (j + 1) - l₀ j)| ≤ C * η ^ 2 * a₂ ^ j := by
    rw [hpow]
    simpa only [hIncrement, l₀] using (hCompare j le_rfl).2
  have hPhysical := physicalIncrement_le_of_canonicalIncrement hΔ hΔhi (by positivity) hCanonical
  rw [hBeta]
  unfold normalizedPureReferenceBeta
  simp only [sourceRGAction_localPart_mk]
  change |(canonicalReferenceRawQuartic D p ρ j).re / (1 + ρ (j + 1)) ^ 2 - p j -
    (l (j + 1) - l j)| ≤ _
  rw [show l (j + 1) - l j = Δ * (l₀ (j + 1) - l₀ j) by simp only [l, mul_sub]]
  exact hPhysical.trans_eq (mul_assoc _ _ _).symm

end TiltedIsing.Impl.RG.Packet3
