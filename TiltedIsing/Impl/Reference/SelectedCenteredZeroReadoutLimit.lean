-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroPencilLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredConnectedLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroPencil
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import Mathlib.Tactic

/-! # The actual first centered outgoing readout -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centeredZeroChart_area_factor
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b) :
    let D := packet7C3SelectedChart P i
    (packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc = s.val/2 := by
  intro D
  let Q := packet7C3Parameters D
  have hD : D.shell.dStar.val = s.val / 2 :=
    congrArg (fun a => a.val / 2) (P.chart i.1 i.2).1
  unfold packet7InitialRadius
  rw [hD, ← packet7C3_discriminant_eq]
  change 2 * (s.val/2) / Q.sqrtDisc / 2 * Q.sqrtDisc = _
  field_simp [Q.sqrtDisc_pos.ne']

/-- The centered atom of `SelectedCenteredReadoutTarget` at shell zero
has a signed plane limit. Its first moment is bounded on the common
complex disc with the exact outgoing carry left as a factor
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedCenteredZeroReadout_limit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d A κ : ℝ, 0 < d ∧ 0 < A ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (g : ℂ),
      ‖g‖ < d → ∀ x : (ℝ × ℝ) × (ℝ × ℝ),
      let D := packet7C3SelectedChart P i
      let X L := nativeReceivingBilinear D g w L 0 (VectorMeasure.dirac x 1)
      let V L := X L - (nativeOutgoingProbe D g w L 0 (X L)) • nativeSourceUnit D g w L 0
      ∃ v : ℂ, Tendsto (fun L : ℝ => nativeOutgoingProbe D g w L 1
          (nativeInteractionInsertion D g L 0 (V L))) atTop (𝓝 v) ∧
        ‖v‖ₑ ≤ ENNReal.ofReal (A * ‖nativeCarry D 0 g‖ * ‖g‖ * (‖x.1‖ + ‖x.2‖)) *
          continuumSourceJetWeight κ 1 x := by
  classical
  obtain ⟨df,A,κf,hdf,hA,hκf,Hf⟩ := selectedCenteredZeroPencil_finite P
  obtain ⟨dl,κl,hdl,hκl,Hl⟩ := selectedCenteredZeroPencil_tendsto P
  obtain ⟨dz,Cz,hdz,hCz,Hz⟩ := selectedNativeUV_kinetic_le P
  let κ := max κf κl
  let A₀ := A*(s.val/2)
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity [s.property]
  refine ⟨min (min df dl) dz,A₀,κ,lt_min (lt_min hdf hdl) hdz,
    hA₀, hκf.trans_le (le_max_left _ _), ?_⟩
  intro i w g hg x D X V
  let t := packet7InitialRadius D/2
  simp only [lt_min_iff] at hg
  obtain ⟨⟨hgf,hgl⟩,hgz⟩ := hg
  have hdiv : nativeDivisor D g 0 ≠ 0 := (Hz i g hgz).2.2
  by_cases hx : x = 0
  · subst x
    refine ⟨0,tendsto_const_nhds.congr' ?_,by simp⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn
    rw [show nativeInteractionInsertion D g L 0 (V L) = 0 from
      nativeInteractionInsertion_centeredDiagonal_eq_zero D g w hL 0 hn hdiv 0, map_zero]
  let K := continuumSourceJetWeight κ 1 x
  let M := (‖x.1‖ + ‖x.2‖) * K.toReal
  let R := M⁻¹
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM : 0 < M := by
    refine mul_pos ?_ (ENNReal.toReal_pos ?_ hK)
    · apply lt_of_le_of_ne (by positivity)
      intro he
      exact hx (Prod.ext
        (norm_eq_zero.mp (by linarith [norm_nonneg x.1, norm_nonneg x.2]))
        (norm_eq_zero.mp (by linarith [norm_nonneg x.1, norm_nonneg x.2])))
    · exact (zero_lt_one.trans_le
        (one_le_continuumSourceJetWeight (hκf.le.trans (le_max_left _ _)) 1 x)).ne'
  have hR : 0 < R := inv_pos.mpr hM
  have hScale (k : ℝ) (hk : k ≤ κ) (τ : ℂ) (hτ : τ ∈ Metric.closedBall 0 R) :
      ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight k 1 x).toReal) ≤ 1 := by
    have hn : ‖τ‖ ≤ 1/M := by simpa only [Metric.mem_closedBall, dist_zero_right, one_div] using hτ
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (centeredScaleOneWeight_mono hk x)
      (by positivity)) (norm_nonneg _)).trans ((le_div_iff₀ hM).mp hn)
  let F (L : ℝ) := nativeCenteredOrdinaryReadout D g w L 0 x
  let Z (L : ℝ) (τ : ℂ) := F L τ - F L 0
  let B := A * ‖nativeCarry D 0 g‖ * (t*(packet7C3Parameters D).sqrtDisc) * ‖g‖
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hB : 0 ≤ B := by dsimp [B]; positivity [(packet7C3Parameters D).sqrtDisc_pos]
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ t*L := (tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1
  have hfinite : ∀ᶠ L : ℝ in atTop, ∀ τ ∈ Metric.closedBall 0 R,
      scalarPart (nativeCenteredOrdinaryWeight D g w L 0 x τ) ≠ 0 ∧
        ‖Z L τ‖ₑ ≤ ENNReal.ofReal B := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D, hSide] with L hL hn hSide
    exact fun τ hτ => Hf i g w hgf hL x τ hSide hn (hScale κf (le_max_left _ _) τ hτ)
  have hDiff : ∀ᶠ L in atTop, DiffContOnCl ℂ (Z L) (Metric.ball 0 R) := by
    filter_upwards [hfinite] with L hL
    have he := differentiableOn_nativeCenteredOrdinaryReadout_of_vacuum D g w L 0 x
      (fun τ hτ => (hL τ hτ).1)
    exact (he.diffContOnCl_ball (fun _ ht => ht)).sub diffContOnCl_const
  have hbound : ∀ᶠ L in atTop, ∀ τ ∈ Metric.sphere 0 R, ‖Z L τ‖ ≤ B := by
    filter_upwards [hfinite] with L hL τ hτ
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ofReal_norm]
    exact (hL τ (Metric.sphere_subset_closedBall hτ)).2
  obtain ⟨v₀,hv₀⟩ := Hl i g w hgl x 0 (by simp)
  have hLim (z : ℂ) (hz : z ∈ Metric.sphere 0 R) :
      ∃ v, Tendsto (fun L => Z L z) atTop (𝓝 v) := by
    obtain ⟨v,hv⟩ := Hl i g w hgl x z (hScale κl (le_max_right _ _) z (Metric.sphere_subset_closedBall hz))
    exact ⟨v-v₀,hv.sub hv₀⟩
  let f (z : ℂ) := if hz : z ∈ Metric.sphere 0 R then (hLim z hz).choose else 0
  have hf (z : ℂ) (hz : z ∈ Metric.sphere 0 R) :
      Tendsto (fun L => Z L z) atTop (𝓝 (f z)) := by
    simp only [f, dite_eq_left hz]
    exact (hLim z hz).choose_spec
  obtain ⟨v,hv,hNorm⟩ := tendsto_deriv_of_bounded_circle hR hDiff hbound hf
  have hactual : ∀ᶠ L : ℝ in atTop,
      deriv (Z L) 0 = nativeOutgoingProbe D g w L 1 (nativeInteractionInsertion D g L 0 (V L)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D, hfinite] with L hL hn h
    have hVac := (h 0 (Metric.mem_closedBall_self hR.le)).1
    rw [nativeCenteredOrdinaryWeight_zero] at hVac
    exact ((hasDerivAt_nativeCenteredOrdinaryReadout D g w hL 0 hn hdiv hVac x).sub_const _).deriv
  refine ⟨v,hv.congr' hactual,?_⟩
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hNorm).trans_eq ?_
  have hArea : t*(packet7C3Parameters D).sqrtDisc = s.val/2 := centeredZeroChart_area_factor P i
  have hB₀ : B = A₀ * ‖nativeCarry D 0 g‖ * ‖g‖ := by
    dsimp only [B,A₀]
    rw [hArea]
    ring
  rw [show B/R = (A₀ * ‖nativeCarry D 0 g‖ * ‖g‖ * (‖x.1‖+‖x.2‖))*K.toReal by
    dsimp only [R,M]
    rw [div_inv_eq_mul, hB₀]
    ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]

end TiltedIsing.Impl.Reference.Packet7R1
