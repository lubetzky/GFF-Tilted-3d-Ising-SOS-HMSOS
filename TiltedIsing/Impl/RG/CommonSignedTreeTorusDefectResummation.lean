-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusEndpointDefect
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import Mathlib.Tactic

/-! # Resumming the incoming winding contribution with the regular vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped BigOperators FirstSourceGaussianBanach Topology

/-- A convergent signed series of the actual shell logarithm gives
both its scalar and its normalized retained interaction. The scalar
is the exponential of the augmentation of the same connected sum. -/
theorem finiteOutput_eq_shellLogSeries_of_summable {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (P : ExteriorMap n n)
    (V : Algebra n) (hV : IsNilpotent V)
    (hL : Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient C P V r‖)) :
    let L := ∑' r, finiteVolumeBBFGridLogCoefficient C P V r
    let z := grassmannScalarPart n L
    let W := L - z • 1
    IsNilpotent W →
      finiteOutput C LinearMap.id P V = (W, Complex.exp z) := by
  intro L z W hW
  have hsum : L = z • 1 + W := by
    unfold W
    abel
  have h := finiteVolumeNormalizedPartitionStep_eq_exp_of_connectedSum C LinearMap.id P
    V 0 hV IsNilpotent.zero (Commute.zero_right V) W hW z
  simp only [add_zero] at h
  have hh := h hL hsum
  have hz : grassmannScalarPart n (finiteVolumeShellMoment C LinearMap.id P (IsNilpotent.exp V)) =
      Complex.exp z := by
    simpa only [IsNilpotent.exp_zero, mul_one] using hh.1
  have hn : (Complex.exp z)⁻¹ • finiteVolumeShellMoment C LinearMap.id P (IsNilpotent.exp V) =
      IsNilpotent.exp W := by
    simpa only [finiteVolumeNormalizedPartitionStep, IsNilpotent.exp_zero, mul_one, hz] using hh.2
  unfold finiteOutput
  dsimp only
  rw [hz, hn, finiteVolumeConnectedInteraction_nilpotentExp W hW]

/-- In the full-slope grid step at arbitrary depth, the entire connected
change induced by the incoming defect is the resummed first-endpoint series.
The vacuum and the retained defect use the scalar and positive-degree
parts of the same sum. Agreement with the physical reference successor
here is at shell zero. -/
theorem GridModes.advance_eq_endpointSeries_of_summable {n j : ℕ}
    (F : GridModes n) (D : KernelChart) (m : ℕ)
    (u : KernelState D j) (v : JetFlowLocalVector) (R : PosWord → Raw)
    (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource S) (δ : Algebra n) :
    letI _sites := F.sites
    let U := D.sourceInput u R l
    let C := finiteVolumeBBFGridCovariance F.period F.twist F.index (D.mult j u.1)
    let P := finiteVolumeActiveModeProjection (F.slow (j+1))
    let M := ExteriorAlgebra.map ((LinearMap.id : ExteriorMap n n).prod P)
    let E := externalCovarianceFunctional C
    let V := F.bulk j (D.input u.1 u.2) + F.sourceValue m j S A U
    let Δ := ExteriorAlgebra.map (diracScalarGeneratorMap
      ((1 + KernelChart.z u.1) ^ (-(1/2 : ℂ))) id id) δ
    let incoming (r : ℕ) := ((r.factorial : ℂ)⁻¹) • ∑ i : Fin r,
      firstSourceCumulantMultilinear E
        (fun k => if k < i then M V else if k = i then M Δ else M (V + Δ))
    let baseline := ∑' r, finiteVolumeBBFGridLogCoefficient C P V r
    let endpoint := ∑' r, incoming r
    let aug := grassmannScalarPart n
    let L := baseline + endpoint
    let z := aug L
    let W := L - z • 1
    let B := F.bulk (j+1) (D.step u.1 u.2) +
      F.sourceValue m (j+1) S A (orderedField (D.pair u.1) U)
    IsNilpotent (V + Δ) → IsNilpotent W →
    Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient C P V r‖) →
    Summable (fun r => ‖incoming r‖) →
      (F.advance D m u v R l A δ).2.1 =
        ((baseline - aug baseline • 1) - B) + (endpoint - aug endpoint • 1) ∧
      (F.advance D m u v R l A δ).2.2 = Complex.exp (aug baseline) * Complex.exp (aug endpoint) := by
  letI _sites := F.sites
  intro U C P M E V Δ incoming baseline endpoint aug L z W B hV hW hbulk hincoming
  let f r := finiteVolumeBBFGridLogCoefficient C P V r
  let g r := finiteVolumeBBFGridLogCoefficient C P (V + Δ) r
  have hterm (r : ℕ) : g r = f r + incoming r := by
    have h := shellLogCoefficient_add_sub_eq_firstEndpoint C P V Δ r
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hsum : Summable (fun r => ‖g r‖) := by
    apply (hbulk.add hincoming).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro r
    rw [hterm]
    exact norm_add_le _ _
  have hL : (∑' r, g r) = L :=
    (tsum_congr hterm).trans (hbulk.of_norm.tsum_add hincoming.of_norm)
  have h := finiteOutput_eq_shellLogSeries_of_summable C P (V + Δ) hV hsum
  change (IsNilpotent ((∑' r, g r) - grassmannScalarPart n (∑' r, g r) • 1)) → _ at h
  rw [hL] at h
  have he := h hW
  change ((finiteOutput C LinearMap.id P (V + Δ)).1 - B = _) ∧
    (finiteOutput C LinearMap.id P (V + Δ)).2 = _
  rw [he]
  have hz : grassmannScalarPart n L = aug baseline + aug endpoint := aug.map_add baseline endpoint
  constructor
  · dsimp only [Prod.fst, W]
    rw [hz, add_smul]
    change baseline + endpoint - _ - _ = _
    abel
  · dsimp only [Prod.snd]
    rw [hz, Complex.exp_add]

/-- A shell vacuum represented by an exponential germ has the ordered
Taylor coefficients of its connected scalar increment, including
coincident source labels. The logarithm is based at the actual vacuum
at zero source. -/
theorem sourceScalarTaylorReadout_eq_of_exponential_germ
    {S : Finset CoefficientRgEdge} (vacuum logVacuum : CoefficientRgFiniteSource S → ℂ)
    (h : vacuum =ᶠ[𝓝 0] fun X => Complex.exp (logVacuum X))
    (hc : ContinuousAt logVacuum 0) {m : ℕ} (word : Fin m → S) :
    coefficientRgSourceTaylorReadout (fun X => Complex.log (vacuum X / vacuum 0)) word =
      coefficientRgSourceTaylorReadout (fun X => logVacuum X - logVacuum 0) word := by
  obtain ⟨ε, hε, hεdist⟩ := Metric.continuousAt_iff.mp hc Real.pi Real.pi_pos
  have h0 := h.eq_of_nhds
  have hlog : (fun X => Complex.log (vacuum X / vacuum 0)) =ᶠ[𝓝 0]
      (fun X => logVacuum X - logVacuum 0) := by
    filter_upwards [h, Metric.ball_mem_nhds 0 hε] with X hX hball
    have hnorm : ‖logVacuum X - logVacuum 0‖ < Real.pi := by
      rw [← dist_eq_norm]
      exact hεdist hball
    have him := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hnorm)
    rw [hX, h0, ← Complex.exp_sub]
    exact Complex.log_exp him.1 him.2.le
  unfold coefficientRgSourceTaylorReadout
  rw [(hlog.iteratedFDeriv ℂ m).eq_of_nhds]

end TiltedIsing.Impl.RG.Packet3

