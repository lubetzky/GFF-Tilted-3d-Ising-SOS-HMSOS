-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceCausalRatio
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder
import Mathlib.Tactic

/-! # Uniform kinetic grid error on the native packet member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Weak51

noncomputable section

/-- The linear and Hessian bounds give a common radius for the native
dispersion at both centers. The radius uses the product norm for the
Taylor estimate and the Euclidean momentum norm in its admissibility
test. -/
private theorem nativeKinetic_localRadius_ge
    (A : AdaptedInfraredCutoffData) {M c : ℝ} (hM : 0 < M) (hc : 0 < c)
    (hHess : ∀ x, ‖iteratedFDeriv ℝ 2 A.shell.D x‖ ≤ M)
    (hLin : ∀ w q, c * ‖q‖ ≤ ‖linearDispersion A.shell w q‖)
    (w : Fin 2) :
    min 1 (c / (2 * M)) / 2 ≤ shellLocalRadius A.shell.toShellDispersionData w := by
  apply shellLocalRadius_ge_half_min_one_of_uniform_lower_bounds
    (fun _ : Unit => A.shell.toShellDispersionData) (c / (2 * M)) (c / 4)
    (by positivity) (by positivity) _ ()
  intro _ v q hq
  have hq' : ‖q‖ < c / (2 * M) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hq
  have hTaylor := infrared_quadratic_taylor_bound A.shell.D_gevreyTwo.1 M hM.le
    hHess (A.shell.p v) q
  rw [A.shell.zero v, sub_zero, (A.shell.hasDifferential v).fderiv] at hTaylor
  have hmomentum : momentumNorm q ≤ 2 * ‖q‖ :=
    (momentumNorm_le_sqrt_two_mul_productNorm q).trans
      (mul_le_mul_of_nonneg_right (by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]) (norm_nonneg _))
  have hsmall : M * ‖q‖ ≤ c / 2 := by
    have h := (lt_div_iff₀ (show 0 < 2 * M by positivity)).mp hq'
    linarith
  have hTaylor' :
      ‖A.shell.D (A.shell.p v + q) - linearDispersion A.shell v q‖ ≤ (c / 2) * ‖q‖ :=
    hTaylor.trans (by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have hD : (c / 2) * ‖q‖ ≤ ‖A.shell.D (A.shell.p v + q)‖ := by
    linarith [hLin v q, norm_le_insert'
      (linearDispersion A.shell v q) (A.shell.D (A.shell.p v + q)),
      norm_sub_rev (linearDispersion A.shell v q) (A.shell.D (A.shell.p v + q))]
  have hmass := mul_le_mul_of_nonneg_left hmomentum (show 0 ≤ c / 4 by positivity)
  change c / 4 * momentumNorm q ≤ ‖A.shell.D (A.shell.p v + q)‖ ∧
    c / 4 * momentumNorm q ≤ ‖linearDispersion A.shell v q‖
  have hmass' : c / 4 * momentumNorm q ≤ c / 2 * ‖q‖ :=
    hmass.trans_eq (by ring)
  exact ⟨hmass'.trans hD, hmass'.trans ((by
    gcongr
    linarith : c / 2 * ‖q‖ ≤ c * ‖q‖).trans (hLin v q))⟩

/-- The kinetic grid error on the supplied packet is quadratic in the
quartic activity of its actual history. The scale ceiling pays the
linear, Hessian, curvature, and local radius margins for both flavors.
The same complex density is used for every torus and twist, and the kept
product retains the inverse-square field normalization. -/
theorem physicalT3_nativeKineticRemainder_uniform_on_member_of_quarticBound
    (support H lo hi : ℝ) (hsupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) :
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
            let Δkin := ((2 * Real.pi)^2 : ℝ)⁻¹ * ∑' j, physicalT3NativeKineticDensity A z Z j
            ∀ {T : RGTorusShape}, rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
              ∀ (G : CoefficientRgSampledPhysicalGrid T) (selected : Fin 2 → Fin G.modes) (J : ℕ),
              PhysicalT3TerminalGeometry G A u selected J lo hi →
              let f := physicalT3NativeGridKineticLog G A z Z
              let kinetic := (∑ j ∈ Finset.range J, ∑ i, f j i) -
                physicalT3NativeSelectedKineticResidual G A z Z J selected
              let kept := ∑ j ∈ Finset.range J, ∑ i ∈ Finset.univ \ Finset.univ.image selected, f j i
              ‖kinetic - (rgTorusVolume T : ℂ) * Δkin‖ ≤ C * e ^ 2 ∧
                Complex.exp kept = ((Z J)^2)⁻¹ * Complex.exp kinetic := by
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
  obtain ⟨capRatio, e₀, C, hcapRatio, he₀, hC, hkin⟩ :=
    physicalT3_nativeKineticRemainder_of_quarticBound support H lo hi I M c L U d
      hsupport hH hlo hI hM hc hL hU hd hd₁ (by linarith [Real.pi_pos])
  refine ⟨min capJets (min capRatio d), e₀, C,
    lt_min hcapJets (lt_min hcapRatio hd), he₀, hC, ?_⟩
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
  exact hkin W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) i y
    hMap hInv' hHess hLin hDiff hScale hLocal

end

end TiltedIsing.Impl.RG.Packet3
