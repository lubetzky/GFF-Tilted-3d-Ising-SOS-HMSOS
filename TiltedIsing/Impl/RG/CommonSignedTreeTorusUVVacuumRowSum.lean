-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVScalarTaylor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusScalarTaylorMass
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! # Connected order and source allocations of the signed vacuum increment -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology NNReal

/-- The signed physical vacuum increment before lifting the common sites.
The connected order, original compatible history and changed entry are
all retained. -/
abbrev PhysicalVacuumRowIndex {T : RGTorusShape} (J : Finset (RGTorusEdgeOrbit T)) :=
  Σ k : ℕ, Σ i : PhysicalTorusOuterHistory J (k+1) 0, PhysicalVacuumCovarianceChange i

/-- One signed physical covariance-change row as a function of the
sources. The torus insertion and both covariances are the ones in the
unnormalized physical vacuum ratio. -/
@[expose] noncomputable def physicalTorusNativeVacuumRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge}
    (i : PhysicalVacuumRowIndex (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (X : CoefficientRgFiniteSource E) : ℂ :=
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out
  (((i.1+1).factorial : ℂ)⁻¹ * ∏ v, physicalTorusOuterAmplitude D β ξ hT cut G.twist
    (torusFirstStepProjectSources T E X) (i.2.1.1 v)) *
      physicalVacuumChangedContraction (C 1) (C 0) i.2.1 i.2.2

theorem physicalTorusNativeVacuumRow_analyticAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge}
    (i : PhysicalVacuumRowIndex (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (X : CoefficientRgFiniteSource E) :
    AnalyticAt ℂ (physicalTorusNativeVacuumRow D β ξ hT G S O cut r out i) X :=
  (analyticAt_const.fun_mul (Finset.univ.analyticAt_fun_prod
    (fun j _ => outerSourceAmplitude_analyticAt D β ξ hT cut G.twist E (i.2.1.1 j) X))).fun_mul
      analyticAt_const

/-- Extract any prescribed tuple of source directions from the actual
vacuum row. The factorial of its source order and that of its connected
order both remain. In particular two copies of the same source still
give two labels of an allocation. -/
theorem physicalTorusNativeVacuumRow_readout_eq_allocations
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge}
    (i : PhysicalVacuumRowIndex (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    {m : ℕ} (e : Fin m → E) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out
    let a v (X : CoefficientRgFiniteSource E) := physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E X) (i.2.1.1 v)
    let u (j : Fin m) : CoefficientRgFiniteSource E := Pi.single (e j) 1
    coefficientRgSourceTaylorReadout (physicalTorusNativeVacuumRow D β ξ hT G S O cut r out i) e =
      (m.factorial : ℂ)⁻¹ * ((i.1+1).factorial : ℂ)⁻¹ *
        physicalVacuumChangedContraction (C 1) (C 0) i.2.1 i.2.2 *
        ∑ owner : Fin m → Fin (i.1+1), ∏ j,
          sourceDirectionalDerivative (sourceAllocatedDirections owner u j) (a j) 0 := by
  intro C a u
  let f (X : CoefficientRgFiniteSource E) := ∏ j, a j X
  let c := ((i.1+1).factorial : ℂ)⁻¹ * physicalVacuumChangedContraction (C 1) (C 0) i.2.1 i.2.2
  have ha (j) : AnalyticAt ℂ (a j) 0 :=
    outerSourceAmplitude_analyticAt D β ξ hT cut G.twist E (i.2.1.1 j) 0
  have hf : AnalyticAt ℂ f 0 := Finset.univ.analyticAt_fun_prod (fun j _ => ha j)
  have hrow : physicalTorusNativeVacuumRow D β ξ hT G S O cut r out i = fun X => c • f X := by
    funext X
    unfold physicalTorusNativeVacuumRow
    dsimp only [C, a, c, f, smul_eq_mul]
    ring
  unfold coefficientRgSourceTaylorReadout
  rw [hrow, iteratedFDeriv_const_smul_apply' hf.contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  change (m.factorial : ℂ)⁻¹ * (c * iteratedFDeriv ℂ m (fun X => ∏ j, a j X) 0 u) = _
  rw [iteratedFDeriv_prod_eq_sourceAllocations a ha]
  simp only [c, mul_assoc]

private theorem repeatedReadout_finset_sum
    {I : Type*} {E : Finset CoefficientRgEdge} (e : E)
    (A : Finset I) (row : I → CoefficientRgFiniteSource E → ℂ)
    (h : ∀ i ∈ A, AnalyticAt ℂ (row i) 0) :
    coefficientRgSourceTaylorReadout (fun X => ∑ i ∈ A, row i X) (fun _ : Fin 2 => e) =
      ∑ i ∈ A, coefficientRgSourceTaylorReadout (row i) (fun _ : Fin 2 => e) := by
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (h i hi).contDiffAt)]
  simp only [sum_apply, Finset.mul_sum]

private theorem repeatedReadout_hasSum_of_orderSum
    {E : Finset CoefficientRgEdge} (e : E) {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (row : (Σ k, I k) → CoefficientRgFiniteSource E → ℂ)
    (order : ℕ → CoefficientRgFiniteSource E → ℂ) (total : CoefficientRgFiniteSource E → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (row i) 0)
    (hord : ∀ k X, order k X = ∑ i : I k, row ⟨k, i⟩ X)
    (hMass : Summable (fun i => ‖coefficientRgSourceTaylorReadout (row i) (fun _ : Fin 2 => e)‖))
    (hTotal : coefficientRgSourceTaylorReadout total (fun _ : Fin 2 => e) =
      ∑' k, coefficientRgSourceTaylorReadout (order k) (fun _ : Fin 2 => e)) :
    HasSum (fun i => coefficientRgSourceTaylorReadout (row i) (fun _ : Fin 2 => e))
      (coefficientRgSourceTaylorReadout total (fun _ : Fin 2 => e)) := by
  apply hMass.of_norm.hasSum_iff.mpr
  rw [hMass.of_norm.tsum_sigma, hTotal]
  apply tsum_congr
  intro k
  rw [tsum_fintype, funext (hord k)]
  exact (repeatedReadout_finset_sum e Finset.univ (fun i : I k => row ⟨k,i⟩)
    (fun i _ => ha ⟨k,i⟩)).symm

/-- Absolute joint circle control of the independently defined physical
rows lets the repeated derivative pass through their joint sum over
connected orders and original histories. The centred logarithm uses
the ratio of the actual two unnormalized vacua.
Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusNativeVacuum_repeated_hasSum_of_rowCircleMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge} (e : E)
    (hj : ∀ j i, physicalTorusUVJetFactor G S O j i ≠ 0)
    (fast : Fin 2 → ℝ × ℝ → ℂ)
    (hC : ∀ j, physicalTorusUVEffectiveSiteCovariance G S O cut r out j =
      torusFirstTreesMovingSiteCovariance T G.twist (fast j))
    {R : ℝ≥0} (hR : 0 < R) (B L : ℝ) :
    let u : CoefficientRgFiniteSource E := Pi.single e 1
    let c j k (X : CoefficientRgFiniteSource E) := physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X j k
    let row := physicalTorusNativeVacuumRow D β ξ hT G S O cut r out (E := E)
    (∀ t : ℂ, ‖t‖ ≤ (R : ℝ) → ∀ j,
      Summable (fun k => ‖c j k (t • u)‖) ∧ (∑' k, ‖c j k (t • u)‖) ≤ B) →
    (∀ t ∈ Metric.sphere (0 : ℂ) R,
      Summable (fun i => ‖row i (t • u)‖) ∧ (∑' i, ‖row i (t • u)‖) ≤ L) →
    let Z := physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r out E
    let a := grassmannScalarPart G.modes
    let ratio X := a (physicalTorusFirstShellMoment G (movingNativeChart O) v (Z X)) / a (Z X)
    let read f := coefficientRgSourceTaylorReadout f (fun _ : Fin 2 => e)
    Summable (fun i => ‖read (row i)‖) ∧
    (∑' i, ‖read (row i)‖) ≤ L / (R : ℝ)^2 ∧
    HasSum (fun i => read (row i)) (read (fun X => Complex.log (ratio X / ratio 0))) := by
  intro u c row hmass hrows Z a ratio read
  let f (i) (t : ℂ) := row i (t • u)
  have hA (i) (X : CoefficientRgFiniteSource E) : AnalyticAt ℂ (row i) X :=
    physicalTorusNativeVacuumRow_analyticAt D β ξ hT G S O cut r out i X
  have hDiff (i) : Differentiable ℂ (f i) := by
    intro t
    exact (hA i (t • u)).differentiableAt.comp t (differentiable_id.smul_const u t)
  have hTaylor := scalarTaylorMass_le_of_circleMass f hR hDiff L hrows 2
  have hNorm (i) : ‖cauchyPowerSeries (f i) 0 R 2‖ = ‖read (row i)‖ := by
    rw [norm_cauchyPowerSeries_eq_iteratedDeriv ((hDiff i).differentiableOn.hasFPowerSeriesOnBall hR),
      analyticIteratedDeriv_sourceLine (hA i 0)]
    simp only [read, u, coefficientRgSourceTaylorReadout, norm_mul, norm_inv, Complex.norm_natCast]
    rw [div_eq_inv_mul]
  simp only [hNorm] at hTaylor
  refine ⟨hTaylor.1, hTaylor.2, ?_⟩
  have hc := (physicalTorusNativeVacuum_repeated_eq_siteOrders_of_circleMass D β ξ hT G S O cut r out
    v e hj fast hC hR B hmass).2
  change read (fun X => Complex.log (ratio X / ratio 0)) =
    ∑' k, read (fun X => c 1 k X - c 0 k X) at hc
  have hSite : Summable (fun k => read (fun X => c 1 k X - c 0 k X)) :=
    (physicalTorusNativeVacuum_repeated_eq_siteOrders_of_circleMass D β ξ hT G S O cut r out
      v e hj fast hC hR B hmass).1.of_norm
  have hSiteTail : Summable (fun k => read (fun X => c 1 (k+1) X - c 0 (k+1) X)) :=
    hSite.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hSiteSplit : (∑' k, read (fun X => c 1 k X - c 0 k X)) =
      read (fun X => c 1 0 X - c 0 0 X) +
        ∑' k, read (fun X => c 1 (k+1) X - c 0 (k+1) X) :=
    tsum_eq_zero_add' hSiteTail
  have hz : ∀ X : CoefficientRgFiniteSource E, c 1 0 X - c 0 0 X = 0 := by
    intro X
    simp [c, physicalTorusUVSiteLogOrder, firstSourceOrdinaryLogCoefficient]
  have hReadZero : read 0 = 0 := by
    unfold read coefficientRgSourceTaylorReadout
    simp only [Pi.zero_def, iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0),
      ContinuousMultilinearMap.zero_apply, mul_zero]
  have hEq : read (fun X => Complex.log (ratio X / ratio 0)) =
        ∑' k, read (fun X => c 1 (k+1) X - c 0 (k+1) X) := by
    rw [hc, hSiteSplit, show (fun X => c 1 0 X - c 0 0 X) = 0 from funext hz, hReadZero, zero_add]
  exact repeatedReadout_hasSum_of_orderSum e row
    (fun k X => c 1 (k+1) X - c 0 (k+1) X) (fun X => Complex.log (ratio X / ratio 0))
    (fun i => hA i 0) (fun k X => by
      rw [Fintype.sum_sigma]
      exact physicalTorusNativeVacuumOrder_eq_covarianceChangeSum D β ξ hT G S O cut r out X k)
    hTaylor.1 hEq

/-- On the full finite source carrier, the normally summable physical
rows give the germ of the centred log vacuum ratio. The empty connected
order contributes zero. The choice of log branch follows from continuity
of the signed sum and its centring. -/
theorem physicalTorusNativeVacuum_germ_of_discMajorant
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge}
    (hj : ∀ j i, physicalTorusUVJetFactor G S O j i ≠ 0) {R : ℝ} (hR : 0 < R)
    (major : PhysicalVacuumRowIndex (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ)
    (hm : Summable major) :
    let c j k (X : CoefficientRgFiniteSource E) := physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X j k
    let row := physicalTorusNativeVacuumRow D β ξ hT G S O cut r out (E := E)
    (∀ X ∈ Metric.ball 0 R, ∀ j, Summable (fun k => ‖c j k X‖)) →
    (∀ X ∈ Metric.ball 0 R, ∀ i, ‖row i X‖ ≤ major i) →
    let Z := physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r out E
    let a := grassmannScalarPart G.modes
    let ratio X := a (physicalTorusFirstShellMoment G (movingNativeChart O) v (Z X)) / a (Z X)
    let L (X : CoefficientRgFiniteSource E) := ∑' i, row i X
    (fun X => Complex.log (ratio X / ratio 0)) =ᶠ[𝓝 0] fun X => L X - L 0 := by
  intro c row hS hM Z a ratio L
  let det (j : Fin 2) := ∏ i, physicalTorusUVJetFactor G S O j i
  let order (X : CoefficientRgFiniteSource E) (k : ℕ) := c 1 k X - c 0 k X
  have hdet (j : Fin 2) : det j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hj j i
  have hzero : (0 : CoefficientRgFiniteSource E) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hEq (X : CoefficientRgFiniteSource E) (hX : X ∈ Metric.ball 0 R) :
      L X = ∑' k, order X k := by
    have hAbs : Summable (fun i => ‖row i X‖) :=
      hm.of_nonneg_of_le (fun _ => norm_nonneg _) (hM X hX)
    have hs : Summable (order X) := (hS X hX 1).of_norm.sub (hS X hX 0).of_norm
    have h0 : order X 0 = 0 := by
      simp [order, c, physicalTorusUVSiteLogOrder, firstSourceOrdinaryLogCoefficient]
    have hTail : Summable (fun k => order X (k+1)) := hs.comp_injective
      (fun _ _ h => Nat.add_right_cancel h)
    have hSplit : (∑' k, order X k) = ∑' k, order X (k+1) := by
      rw [tsum_eq_zero_add' hTail, h0, zero_add]
    rw [hSplit]
    change (∑' i, row i X) = _
    rw [hAbs.of_norm.tsum_sigma]
    apply tsum_congr
    intro k
    rw [tsum_fintype, Fintype.sum_sigma]
    exact (physicalTorusNativeVacuumOrder_eq_covarianceChangeSum D β ξ hT G S O cut r out X k).symm
  have hRatio (X : CoefficientRgFiniteSource E) (hX : X ∈ Metric.ball 0 R) :
      ratio X = (det 1 / det 0) * Complex.exp (L X) := by
    rw [hEq X hX]
    exact (physicalTorusNativeVacuumRatio_eq_siteOrderDifference_of_summable D β ξ hT G S O cut r out
      v X hj (hS X hX)).2
  have hContOn : ContinuousOn L (Metric.ball 0 R) := continuousOn_tsum
    (fun i X _ => (physicalTorusNativeVacuumRow_analyticAt D β ξ hT G S O cut r out i X).continuousAt.continuousWithinAt)
    hm (fun i X hX => hM X hX i)
  have hCont : ContinuousAt L 0 := hContOn.continuousAt (Metric.ball_mem_nhds 0 hR)
  obtain ⟨ε,hε,hClose⟩ := Metric.continuousAt_iff.mp hCont Real.pi Real.pi_pos
  filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) hR,
    Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) hε] with X hX hNear
  have hi := (Complex.abs_im_le_norm (L X - L 0)).trans_lt (by
    rw [← dist_eq_norm]
    exact hClose hNear)
  rw [hRatio X hX, hRatio 0 hzero, mul_div_mul_left _ _ (div_ne_zero (hdet 1) (hdet 0)), ← Complex.exp_sub]
  exact Complex.log_exp (abs_lt.mp hi).1 (abs_lt.mp hi).2.le

end TiltedIsing.Impl.RG.Packet3

