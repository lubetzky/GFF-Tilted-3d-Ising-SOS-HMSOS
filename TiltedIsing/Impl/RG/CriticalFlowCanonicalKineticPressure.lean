-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticUniform
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticUniform
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import Mathlib.Tactic

/-! # The zero-source bulk kinetic pressure on the native member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Weak51

/-- The normalized kinetic pressure of the actual history is quadratic
in its uniformly bounded quartic activity. This uses the same common
geometric caps as the kinetic remainder, at the beginning of the native
history, independently of torus and twist (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem physicalT3_nativeKineticDensity_le_on_member_of_quarticBound
    (support : ℝ) (hsupport : 0 < support) :
    ∃ cap e₀ C : ℝ, 0 < cap ∧ 0 < e₀ ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := movingNativeChart (P.O i y)
          ∀ (V : JetKernel A.shell.p)
            (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
            PhysicalT3ReferenceHistory A V u →
            ∀ e : ℝ, 0 ≤ e → e ≤ e₀ →
            (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
            let z j := KernelChart.z (u j).1
            let Z := criticalComplexCumulativeNormalization z
            ‖((2 * Real.pi)^2 : ℝ)⁻¹ * ∑' j, physicalT3NativeKineticDensity A z Z j‖ ≤
              C * e^2 := by
  obtain ⟨I₀, U, capJets, A₀, R, E, Q, hI₀, hU, hcapJets, _, _, hE, _, hjets⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let I := 2 * I₀
  let M := 4 * E
  let c := I₀⁻¹
  let L := 2 * U
  let r := min 1 (c / (2 * M))
  let margin := M / c + 2 * M * L / c^2 + 2 * M * L^2 / c^3
  let d := min (1 / (margin * I)) (min (Real.pi / I) (r / (2 * I)))
  have hI : 0 < I := by dsimp [I]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hc : 0 < c := inv_pos.mpr hI₀
  have hL : 0 < L := by dsimp [L]; positivity
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hmargin : 0 < margin := by dsimp [margin]; positivity
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hd₁ : margin * I * d ≤ 1 :=
    mul_comm d (margin * I) ▸
      (le_div_iff₀ (mul_pos hmargin hI)).mp (min_le_left _ _)
  have hdπ : I * d ≤ Real.pi := by
    have h : d ≤ Real.pi / I := (min_le_right _ _).trans (min_le_left _ _)
    simpa only [mul_comm I d] using (le_div_iff₀ hI).mp h
  have hdr : I * d ≤ r / 2 := by
    have h : d ≤ r / (2 * I) := (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (show 0 < 2 * I by positivity)).mp h
    linarith
  obtain ⟨capRatio, e₀, K, hcapRatio, he₀, hK, hratio⟩ :=
    physicalT3_nativeReferenceRatio_le_of_quarticBound support hsupport
  obtain ⟨C, hC, hTail⟩ :=
    physicalT3_nativeKineticDensity_tail_le_of_chartBounds M c L U I (d/2)
      hM hc hL hU.le hI.le (by positivity)
  let Q := (2 * Real.pi)^2
  let C' := (1 + C) * K * (d/2)^2 / Q
  have hC' : 0 < C' := by dsimp only [C', Q]; positivity
  refine ⟨min capJets (min capRatio d), min e₀ (Real.sqrt (1 / (4 * K))), C',
    lt_min hcapJets (lt_min hcapRatio hd), lt_min he₀ (Real.sqrt_pos.2 (by positivity)), hC', ?_⟩
  intro W s b P hs i y A
  have hChart := P.chart i y
  obtain ⟨hInv, hMap, hDeriv, _⟩ := hjets i.val (P.fast i) rfl (P.support_eq i).le
    (hs.trans (min_le_left _ _)) y (P.O i y) hChart
  have hInv' : 2 * ‖A.A.symm.toContinuousLinearMap‖ ≤ I :=
    mul_le_mul_of_nonneg_left hInv (by norm_num)
  have hHess (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 A.shell.D x‖ ≤ M := by
    have h := hDeriv 0 x
    norm_num [Nat.factorial] at h
    change ‖iteratedFDeriv ℝ 2 (P.O i y).shell.D x‖ ≤ 4 * E
    linarith
  have hLin (w : Fin 2) (q : ℝ × ℝ) : c * ‖q‖ ≤ ‖linearDispersion A.shell w q‖ := by
    have h := A.A.symm.toContinuousLinearMap.le_opNorm (A.A q)
    change ‖A.A.symm (A.A q)‖ ≤ ‖A.A.symm.toContinuousLinearMap‖ * ‖A.A q‖ at h
    rw [A.A.symm_apply_apply] at h
    rw [adaptedLinearDispersion_norm]
    have h' := h.trans (mul_le_mul hInv (momentumProductNorm_le _) (norm_nonneg _) hI₀.le)
    unfold c
    rwa [inv_mul_eq_div, div_le_iff₀ hI₀, mul_comm]
  have hDiff (w : Fin 2) : ‖A.shell.differential w‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound _ hL.le
    intro q
    change ‖linearDispersion A.shell w q‖ ≤ L * ‖q‖
    rw [adaptedLinearDispersion_norm]
    have h := momentumNorm_le_sqrt_two_mul_productNorm (A.A q)
    have hnorm := (A.A.toContinuousLinearMap.le_opNorm q).trans
      (mul_le_mul_of_nonneg_right hMap (norm_nonneg q))
    have htwo : Real.sqrt 2 ≤ 2 :=
      by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact h.trans ((mul_le_mul htwo hnorm (norm_nonneg _) (by norm_num)).trans_eq
      (by unfold L; ring))
  have hScale : A.shell.dStar.val ≤ d := by
    change (P.O i y).shell.dStar.val / 2 ≤ d
    rw [hChart.1]
    change s.val / 2 ≤ d
    linarith [hs.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hLocal (w : Fin 2) : I * d / 2 < shellLocalRadius A.shell.toShellDispersionData w :=
    (show I * d / 2 < r / 2 by linarith).trans_le (nativeKinetic_localRadius_ge A hM hc hHess hLin w)
  intro V u hHist e he he₀' hQuartic z Z
  have hz (j : ℕ) : ‖z j‖ ≤ K * e^2 ∧ ‖z j‖ < 1/96 :=
    hratio W s b P (hs.trans ((min_le_right ..).trans (min_le_left ..))) i y V u hHist e
      he (he₀'.trans (min_le_left ..)) hQuartic j
  have hε : K * e^2 ≤ 1/4 := by
    have h := pow_le_pow_left₀ he (he₀'.trans (min_le_right ..)) 2
    rw [Real.sq_sqrt (by positivity)] at h
    calc
      K * e^2 ≤ K * (1 / (4 * K)) := mul_le_mul_of_nonneg_left h hK.le
      _ = 1/4 := by field_simp
  have hHistGuard := physicalT3_nativeKineticHistory_guards_of_ratios A z hScale hI.le
    (show 0 ≤ margin by dsimp only [margin]; positivity) hd₁ (by linarith [Real.pi_pos]) hLocal
    (fun j => (hz (j+1)).1.trans hε)
  obtain ⟨_, hSum⟩ := hTail A hMap hInv' hHess hLin hDiff z Z (K * e^2)
    (by positivity) hε (fun j => by
      obtain ⟨hZ, _, hRadius, hCurv, _, hLocal'⟩ := hHistGuard j
      exact ⟨(hz (j+1)).1, hZ, hRadius, hCurv, hLocal'⟩)
  have hScale₁ : infraredScale A.shell 1 ≤ d/2 := by
    change A.shell.dStar.val / (2:ℝ)^1 ≤ d/2
    simpa only [pow_one] using div_le_div_of_nonneg_right hScale (by norm_num : (0:ℝ) ≤ 2)
  have hbound : ‖∑' j, physicalT3NativeKineticDensity A z Z j‖ ≤
      C * (K * e^2) * (infraredScale A.shell 1)^2 := by
    simpa only [zero_add] using hSum 0
  change ‖((Q⁻¹ : ℝ) : ℂ) * _‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [Q]; positivity)]
  calc
    _ ≤ Q⁻¹ * (C * (K * e^2) * (infraredScale A.shell 1)^2) :=
      mul_le_mul_of_nonneg_left hbound (by dsimp only [Q]; positivity)
    _ ≤ Q⁻¹ * ((1+C) * (K * e^2) * (d/2)^2) := by
      gcongr
      · linarith
      · exact div_nonneg A.shell.dStar.property.le (by positivity)
    _ = C' * e^2 := by dsimp only [C']; ring

end TiltedIsing.Impl.RG.Packet3
