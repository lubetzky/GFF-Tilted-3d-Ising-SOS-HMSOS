-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticDeletion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceResidualPeriodic
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKinetic
import all TiltedIsing.Impl.Transfer.DeletedDeterminantComparison
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # Complex native kinetic remainder after deletion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Transfer MeasureTheory

noncomputable section

private theorem nativeKineticPieces_integrable
    (A : AdaptedInfraredCutoffData) (j : ℕ) (z Z : ℂ) (w : Fin 2)
    (r : ℝ) (hz : ‖z‖ ≤ 1 / 4)
    (hr : ∀ q, nativeAdaptedInfraredCutoff A j q ≠ 0 →
      ‖physicalT3NativeKineticResidual A j z Z w q‖ ≤ r) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let q := fun k : FourierTorus => lastModeCenteredMomentum (k - rgFourierProjection (A.shell.p w))
    Integrable (fun k => Complex.log (1 + z * (nativeAdaptedInfraredCutoff A j (q k) : ℂ))) ∧
      Integrable (physicalT3NativePeriodicKineticResidual A j z Z w) := by
  intro period q
  let _ := period
  let χ := nativeAdaptedInfraredCutoff A j
  let a := fun p => z * (χ p : ℂ)
  let L := linearDispersion A.shell w
  let R := fun p => localDispersion A.shell w p - L p
  have ha : Measurable a :=
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (nativeAdaptedInfraredCutoff_spec A j).1.continuous.measurable)
  have hL : Measurable L := (A.shell.differential w).continuous.measurable
  have hR : Measurable R :=
    (A.shell.D_gevreyTwo.1.continuous.comp (continuous_const.add continuous_id)).measurable.sub hL
  have hres : Measurable (physicalT3NativeKineticResidual A j z Z w) :=
    (Complex.measurable_log.comp (measurable_const.add (ha.div (measurable_const.add
      (hR.div (measurable_const.mul hL)))))).sub
      (Complex.measurable_log.comp (measurable_const.add ha))
  have hcenter (p : AddCircle (2 * Real.pi)) :
      Measurable (fun k : AddCircle (2 * Real.pi) =>
        (AddCircle.equivIco (2 * Real.pi) (-Real.pi) (k - p)).val) :=
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (2 * Real.pi) (-Real.pi)).measurable.comp
      (measurable_id.sub_const p))
  have hq : Measurable q := by
    unfold q lastModeCenteredMomentum
    exact ((hcenter (rgFourierProjection (A.shell.p w)).1).comp measurable_fst).prodMk
      ((hcenter (rgFourierProjection (A.shell.p w)).2).comp measurable_snd)
  constructor
  · refine (integrable_const (2 * ‖z‖)).mono'
      ((Complex.measurable_log.comp (measurable_const.add (ha.comp hq))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k => ?_)
    have hχ := lastMode_adaptedCutoff_bounds (physicalNativeShellChart A) j (q k)
    have hsize : ‖a (q k)‖ ≤ ‖z‖ := by
      change ‖z * (χ (q k) : ℂ)‖ ≤ ‖z‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ χ (q k) from hχ.1)]
      exact mul_le_of_le_one_right (norm_nonneg _) hχ.2.1
    have hlog := witnessLog_one_add_sub_le (u := a (q k)) (v := 0)
      (hsize.trans (hz.trans (by norm_num))) (by norm_num)
    simp only [add_zero, Complex.log_one, sub_zero] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_left hsize (by norm_num))
  · change Integrable (fun k => physicalT3NativeKineticResidual A j z Z w (q k))
    refine (integrable_const (max 0 r)).mono' (hres.comp hq).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => ?_)
    by_cases h : χ (q k) = 0
    · simp [physicalT3NativeKineticResidual, show nativeAdaptedInfraredCutoff A j (q k) = 0 from h]
    · exact (hr (q k) h).trans (le_max_right ..)

/-- The truncated complex kinetic grid sum, with the selected curvature terms
removed, differs from its infinite bulk density by a uniform error.
The factor from the two smooth plateau values is kept outside the complex
exponential. The normalization and both selected indices are those of the
native stop. -/
theorem physicalT3_nativeKineticRemainder_of_chartBounds
    (H lo hi I M c L U S d B a : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hI : 0 < I)
    (hM : 0 < M) (hc : 0 < c) (hL : 0 < L) (hU : 0 < U) (hS : 0 ≤ S)
    (hd : 0 < d) (hB : 0 < B) (ha₀ : 0 ≤ a) (ha₂ : a < 2) :
    let margin := M / c + 2 * M * L / c^2 + 2 * M * L^2 / c^3
    ∃ C > 0, ∀ (A : AdaptedInfraredCutoffData),
      ‖A.A.toContinuousLinearMap‖ ≤ U → 2 * ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
      (∀ x, ‖iteratedFDeriv ℝ 2 A.shell.D x‖ ≤ M) →
      (∀ w q, c * ‖q‖ ≤ ‖linearDispersion A.shell w q‖) →
      (∀ w, ‖A.shell.differential w‖ ≤ L) →
      A.shell.dStar.val ≤ d →
      ∀ (z Z : ℕ → ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 4 →
      (∀ j, let s := infraredScale A.shell (j+1)
        ‖z (j+1)‖ ≤ ε ∧ Z j ≠ 0 ∧ ‖Z j‖⁻¹ ≤ B * a^j ∧
        s ≤ S * ‖Z j‖ ∧ margin * I * s ≤ ‖Z j‖ / 2 ∧ I * s < Real.pi ∧
        ∀ w, I * s < shellLocalRadius A.shell.toShellDispersionData w) →
      let Δkin := ((2 * Real.pi)^2 : ℝ)⁻¹ * ∑' j, physicalT3NativeKineticDensity A z Z j
      ∀ {T : RGTorusShape}, rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      ∀ (G : CoefficientRgSampledPhysicalGrid T)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
        (selected : Fin 2 → Fin G.modes) (J : ℕ),
      PhysicalT3TerminalGeometry G A u selected J lo hi →
      let f := physicalT3NativeGridKineticLog G A z Z
      let kinetic := (∑ j ∈ Finset.range J, ∑ i, f j i) -
        physicalT3NativeSelectedKineticResidual G A z Z J selected
      let kept := ∑ j ∈ Finset.range J, ∑ i ∈ Finset.univ \ Finset.univ.image selected, f j i
      ‖kinetic - (rgTorusVolume T : ℂ) * Δkin‖ ≤ C * ε ∧
        Complex.exp kept = ((criticalComplexCumulativeNormalization z J)^2)⁻¹ * Complex.exp kinetic := by
  intro margin
  obtain ⟨Csm, hCsm, hSmooth⟩ := physicalT3_nativeSmoothGridLog_sumError_le_of_chartBounds
    H U I lo hH hU hI hlo
  obtain ⟨Cr, hCr, hResidual⟩ := physicalT3_nativeResidualGrid_sumError_le_of_chartBounds
    H lo I M c L U S d B a hH hlo hI hM hc hL hU.le hS hd hB ha₀ ha₂
  obtain ⟨Cs, hCs, hSelected⟩ := physicalT3_nativeSelectedKineticResidual_le_of_chartBounds
    M c L U I S d B a hM hc hL hU.le hI.le hS hd hB ha₀ ha₂
  obtain ⟨Ct, hCt, hTail⟩ := physicalT3_nativeKineticDensity_tail_le_of_chartBounds
    M c L U I S hM hc hL hU.le hI.le hS
  obtain ⟨Cj, hCj, hJet⟩ := physicalT3_nativeKineticResidual_jets_of_chartBounds
    M c L U I S hM hc hL hU.le hI.le hS
  let Q := (2 * Real.pi)^2
  let Ctail := (H^2 / 2) * Q⁻¹ * Ct * hi^2
  refine ⟨Csm + Cr + Cs + Ctail, by positivity, ?_⟩
  intro A hA hInv hHess hLin hLip hdStar z Z ε hε hεq hGuard Δkin T hShape hN G u selected J hGeo f kinetic kept
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let s j := infraredScale A.shell (j+1)
  let volume : ℝ := rgTorusVolume T
  let p := volume / Q
  let density := physicalT3NativeKineticDensity A z Z
  let q w k := lastModeCenteredMomentum (k - rgFourierProjection (A.shell.p w))
  let smooth j q := Complex.log (1 + z (j+1) * (nativeAdaptedInfraredCutoff A (j+1) q : ℂ))
  let residual j w := physicalT3NativeKineticResidual A (j+1) (z (j+1)) (Z j) w
  let gridMomentum := physicalT3NativeMomentum G A
  let F := ∑ j ∈ Finset.range J, ∑ i, smooth j (gridMomentum i)
  let R := ∑ j ∈ Finset.range J, ∑ i, residual j (G.grid i).1 (gridMomentum i)
  let S₀ := ∑ j ∈ Finset.range J, ∑ w : Fin 2, ∫ k : FourierTorus, smooth j (q w k)
  let R₀ := ∑ j ∈ Finset.range J, ∑ w : Fin 2, ∫ k : FourierTorus, residual j w (q w k)
  let deleted := physicalT3NativeSelectedKineticResidual G A z Z J selected
  have hGridSum (g : Fin 2 → (ℝ × ℝ) → ℂ) :
      (∑ i : Fin G.modes, g (G.grid i).1 (gridMomentum i)) =
        ∑ a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T),
          g a.1 (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
            (G.flavorTwist (physicalNativeShellChart A)) a) :=
    Equiv.sum_comp G.grid (fun a =>
      g a.1 (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist (physicalNativeShellChart A)) a))
  have hInv' : ‖A.A.symm.toContinuousLinearMap‖ ≤ I := by
    linarith [norm_nonneg A.A.symm.toContinuousLinearMap]
  have hF : ‖F - (p : ℂ) * S₀‖ ≤ Csm * ε := by
    have h := hSmooth A hA hInv' T hShape hN G.twist J hGeo.2.1 z ε hε
      (hεq.trans (by norm_num)) (fun j _ => (hGuard j).1)
    have hsum j := hGridSum (fun _ => smooth j)
    simp only [F, hsum]
    exact h
  have hR : ‖R - (p : ℂ) * R₀‖ ≤ Cr * ε := by
    have h := hResidual A hA hInv hHess hLin hLip hdStar T G.twist J z Z ε
      hShape hN hε hεq hGeo.2.1 (fun j _ => hGuard j)
    rw [show R = ∑ j ∈ Finset.range J, ∑ i : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T),
      residual j i.1 (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist (physicalNativeShellChart A)) i) from
      Finset.sum_congr rfl (fun j _ => hGridSum (residual j))]
    exact h
  have hDel : ‖deleted‖ ≤ Cs * ε := hSelected A hA hInv hHess hLin hLip hdStar G u selected J lo hi
    hGeo z Z ε hε hεq (fun j _ => ⟨(hGuard j).1, (hGuard j).2.1, (hGuard j).2.2.1,
      (hGuard j).2.2.2.1, (hGuard j).2.2.2.2.1, (hGuard j).2.2.2.2.2.2⟩)
  have hDt : Summable (fun j => ‖density j‖) ∧
      ‖∑' l, density (J+l)‖ ≤ Ct * ε * (s J)^2 := by
    obtain ⟨hSum, hAll⟩ := hTail A hA hInv hHess hLin hLip z Z ε hε hεq
      (fun j => ⟨(hGuard j).1, (hGuard j).2.1, (hGuard j).2.2.2.1,
        (hGuard j).2.2.2.2.1, (hGuard j).2.2.2.2.2.2⟩)
    exact ⟨hSum, hAll J⟩
  have hDensity : (∑ j ∈ Finset.range J, density j) = S₀ + R₀ := by
    dsimp only [S₀, R₀, density, physicalT3NativeKineticDensity]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hj := hGuard j
    have hs : 0 < s j := div_pos A.shell.dStar.property (by positivity)
    have hint := nativeKineticPieces_integrable A (j+1) (z (j+1)) (Z j) w
      (Cj * ‖z (j+1)‖ * ‖Z j‖⁻¹ * (I * s j)) (hj.1.trans hεq) (by
        intro x hx
        have hX : ‖x‖ ≤ I * s j := by
          by_contra! hb
          exact hx ((lastMode_adaptedCutoff_bounds (physicalNativeShellChart A) (j+1) x).2.2
            ((mul_le_mul_of_nonneg_right hInv hs.le).trans_lt hb))
        by_cases h₀ : x = 0
        · rw [h₀]
          simp only [physicalT3NativeKineticResidual, linearDispersion, map_zero, mul_zero,
            div_zero, add_zero, div_one, sub_self, norm_zero]
          positivity
        · exact (hJet A hA hHess hLin hLip (j+1) _ _ (hj.1.trans hεq) hj.2.1 hj.2.2.2.1 hj.2.2.2.2.1
            w x 0 h₀ (hX.trans_lt (hj.2.2.2.2.2.2 w)) hX).1.trans
              (mul_le_mul_of_nonneg_left hX (by positivity)))
    exact integral_add hint.1 hint.2
  have hp₀ : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hTnorm : 0 ≤ (T.scale : ℝ) := by positivity
  have hsJ : 0 ≤ s J := div_nonneg A.shell.dStar.property.le (by positivity)
  have hsJ' : (T.scale : ℝ) * s J ≤ hi := by
    apply le_trans _ hGeo.2.2.1
    apply mul_le_mul_of_nonneg_left _ hTnorm
    change infraredScale A.shell (J+1) ≤ infraredScale A.shell J
    rw [infraredScale_succ]
    linarith [show 0 ≤ infraredScale A.shell J from div_nonneg A.shell.dStar.property.le (by positivity)]
  have hVolume := rgTorusVolume_le_of_shape T H hH hShape
  have hTailBound : ‖(p : ℂ) * ∑' l, density (J+l)‖ ≤ Ctail * ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp₀]
    calc
      _ ≤ p * (Ct * ε * (s J)^2) := mul_le_mul_of_nonneg_left hDt.2 hp₀
      _ ≤ (H^2 / 2) * Q⁻¹ * (Ct * ε) * ((T.scale : ℝ) * s J)^2 := by
        have hp : p ≤ (H^2 / 2) * (T.scale : ℝ)^2 * Q⁻¹ := by
          unfold p volume
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hVolume (by positivity)
        calc
          _ ≤ ((H^2 / 2) * (T.scale : ℝ)^2 * Q⁻¹) * (Ct * ε * (s J)^2) :=
            mul_le_mul_of_nonneg_right hp (by positivity)
          _ = _ := by ring
      _ ≤ Ctail * ε := by
        have h := pow_le_pow_left₀ (mul_nonneg hTnorm hsJ) hsJ' 2
        dsimp only [Ctail]
        calc
          _ ≤ (H^2 / 2) * Q⁻¹ * (Ct * ε) * hi^2 := mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring
  have hSum := hDt.1.of_norm.sum_add_tsum_nat_add J
  have hTailEq : (p : ℂ) * (S₀ + R₀ + ∑' l, density (J+l)) =
      (rgTorusVolume T : ℂ) * Δkin := by
    rw [← hDensity, show (∑' l, density (J+l)) = ∑' l, density (l+J) by simp only [add_comm J], hSum]
    simp only [p, volume, Q, Δkin, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  have hFull : (∑ j ∈ Finset.range J, ∑ i, f j i) = F + R := by
    simp only [f, physicalT3NativeGridKineticLog, smooth, residual, gridMomentum, F, R, Finset.sum_add_distrib]
  have he : kinetic - (rgTorusVolume T : ℂ) * Δkin =
      ((F - (p : ℂ) * S₀) + (R - (p : ℂ) * R₀)) - deleted - (p : ℂ) * ∑' l, density (J+l) := by
    unfold kinetic
    rw [hFull, ← hTailEq]
    dsimp only [deleted]
    ring
  refine ⟨?_, physicalT3_nativeKineticDeletion_of_geometry hGeo z Z (fun j _ => ?_)⟩
  · rw [he]
    calc
      _ ≤ ‖(F - (p : ℂ) * S₀) + (R - (p : ℂ) * R₀) - deleted‖ +
          ‖(p : ℂ) * ∑' l, density (J+l)‖ := norm_sub_le _ _
      _ ≤ ((Csm * ε + Cr * ε) + Cs * ε) + Ctail * ε :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hF hR)) hDel))
          hTailBound
      _ = _ := by ring
  · exact norm_pos_iff.mp (by linarith [norm_one_add_ge (x := z (j+1)), (hGuard j).1])

/-- The exponential of the retained kinetic grid sum is the product of the
actual determinant quotients on the active unselected modes. The guard is
needed only on the active block. At cutoff zero the factor is one. -/
theorem physicalT3_nativeKineticProduct_of_regular
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (z Z : ℕ → ℂ) (J : ℕ)
    (selected : Fin 2 → Fin G.modes) (hz : ∀ j < J, ‖z (j+1)‖ ≤ 1/4) :
    let keep : Finset (Fin G.modes) := Finset.univ \ Finset.univ.image selected
    let q := physicalT3NativeMomentum G A
    let L i := linearDispersion A.shell (G.grid i).1 (q i)
    let R i := localDispersion A.shell (G.grid i).1 (q i) - L i
    let χ j i := nativeAdaptedInfraredCutoff A (j+1) (q i)
    (∀ j < J, ∀ i ∈ keep, χ j i ≠ 0 →
      L i ≠ 0 ∧ ‖R i / (Z j * L i)‖ ≤ 1/2) →
    let ratio j i := if χ j i = 0 then 1 else
      ((1 + z (j+1) * (χ j i : ℂ)) * L i + R i / Z j) / (L i + R i / Z j)
    Complex.exp (∑ j ∈ Finset.range J, ∑ i ∈ keep, physicalT3NativeGridKineticLog G A z Z j i) =
      ∏ j ∈ Finset.range J, ∏ i ∈ keep, ratio j i := by
  intro keep q L R χ hreg ratio
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun i hi => ?_
  let U := z (j+1) * (χ j i : ℂ)
  let r := R i / (Z j * L i)
  have hf : physicalT3NativeGridKineticLog G A z Z j i =
      Complex.log (1 + U / (1 + r)) := by
    change Complex.log (1 + U) + (Complex.log (1 + U / (1 + r)) - Complex.log (1 + U)) = _
    ring
  rw [hf]
  by_cases hcut : χ j i = 0
  · have hU : U = 0 := by simp [U, hcut]
    simp [ratio, hcut, hU]
  · obtain ⟨hL, hr⟩ := hreg j (Finset.mem_range.mp hj) i hi hcut
    have hc := lastMode_adaptedCutoff_bounds (physicalNativeShellChart A) (j+1) (q i)
    have hU : ‖U‖ ≤ 1/4 := by
      unfold U
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ χ j i from hc.1)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (show χ j i ≤ 1 from hc.2.1)).trans
        (hz j (Finset.mem_range.mp hj))
    have hden : (1/2 : ℝ) ≤ ‖1 + r‖ := by linarith [norm_one_add_ge (x := r)]
    have hdenPos := (by norm_num : (0 : ℝ) < 1/2).trans_le hden
    have hsmall : ‖U / (1 + r)‖ ≤ 1/2 := by
      rw [norm_div]
      exact (div_le_div₀ (show (0 : ℝ) ≤ 1/4 by norm_num) hU (by norm_num) hden).trans_eq (by norm_num)
    have hnonzero : 1 + U / (1 + r) ≠ 0 := norm_pos_iff.mp (by
      linarith [norm_one_add_ge (x := U / (1 + r))])
    have hR : R i / Z j = L i * r := by
      unfold r
      rw [div_mul_eq_div_div, mul_div_cancel₀ _ hL]
    rw [Complex.exp_log hnonzero]
    change _ = if χ j i = 0 then _ else ((1 + U) * L i + R i / Z j) / (L i + R i / Z j)
    rw [ite_eq_right hcut, hR, show L i + L i * r = L i * (1 + r) by ring]
    field_simp [hL, norm_pos_iff.mp hdenPos] <;> ring

end

end TiltedIsing.Impl.RG.Packet3
