-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
public import TiltedIsing.Impl.Reference.C3NativeRun
public import TiltedIsing.Impl.RG.RouteBProjectedUnitShellsOn
public import TiltedIsing.Impl.RG.RouteBCalibrationProjectedAdmission
import TiltedIsing.Impl.RG.DensityShortLagStoppedUnitAdmission
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InputReserveMonotonicity
import TiltedIsing.Impl.RG.StoppedRemergeScaleCap
import all TiltedIsing.Impl.RG.AtomicCovarianceOn
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

/-! # Projected physical admission on the canonical stopped selection -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Dimers Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1

/-- At the canonical preselection line and Gram prices, the projected
physical run fits any positive activity cap and any positive receiving
weights dominated by the retained spatial and degree reserves. The
source scale works for all depths. -/
theorem packet9RouteB_projectedPhysicalAdmissionOn_of_shortLag
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    let h := packet8_shortLagSelected_of_approvedInputs
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
    let P := h.choose
    ∃ C : JetFlowConstants,
      let sp := P.hRun.support
      let u := packet8RouteBEndpointRate sp
      let q : P188.Pos := ⟨C.κ, C.κ_pos⟩
      let i : P188.Pos := ⟨C.c₁, C.c₁_pos⟩
      let g : P188.Pos := ⟨C.cΓ, C.cΓ_pos⟩
      let p := packet8RouteBItem5PricesAt sp u q i g
      packet8ShortLagPreselectionUnitDegree sp u q i g ≤ C.ρ ∧
      ∀ {κ b δ : ℝ}, 0 ≤ κ → κ ≤ p.2.2.val → 0 < b → b ≤ C.ρ → 0 < δ →
      Packet8AtomicEventuallyOn P fun A J =>
        let T := A.trajectory
        let R := packet8_stoppedReference_of_packet5On P
        ∀ {C : ℝ} (_ : Packet8NativeSelectedDensityAt A.matched
            (packet7C3ReferenceDensityHistory T.native J.inverse _ R.radius_pos J.field_pos) C),
          ∃ scale : ℝ, 0 < scale ∧ scale ≤ 1 ∧ ∀ ell : ℝ, 0 < ell → ell ≤ scale →
            ∀ j, ((packet8NativeRunYPhysical T).withoutLocalMass.routeBAllOrderScale ell).Admissible
              κ b 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j := by
  intro h P
  let sp := P.hRun.support
  have hAt := h.choose_spec
  have hCap := hAt.2.2.1
  obtain ⟨C, _, hEnvelope, hCapsDisc, _, ⟨B, M, K, cPlanar, Cp, _, _, _, _, _, _, hFlow⟩,
    hUnitDegree, _⟩ := hAt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let p := packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp)
    ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩
  have hCurvature := hCap.trans
    (packet10StoppedP188RemergeScaleCap_le_routeBCurvatureCap sp hPrinted)
  have hCaps := hCapsDisc.toCausalFlowCaps
  have hShell := packet8RouteBProjected_unitShellsOn_of_curvatureCap P C hCaps hFlow hCurvature
  have hShell' : Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      T.IsMatched ∧ ∀ j,
        (physicalKernelChart (movingNativeChart T.outer) false).item5ShellControl
          j ((packet8NativeRunYPhysical T).oldPair j) p.2.2.val
            (2 * (p.1.val / 2)) (2 * (p.2.1.val / 2)) 1 ∧
        SourceRGShellBounds T.native j p.2.2.val (p.1.val / 2) (p.2.1.val / 2)
          (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hShell
  have hκ₀ : p.2.2.val ≤ C.κ / 96 := min_le_left _ _
  have hRate : 12 * p.2.2.val ≤ C.κ / 8 := by linarith only [hκ₀]
  obtain ⟨hDegreeAtScale, a, K₀, r, hr, ha, hGerm⟩ := hEnvelope
  obtain ⟨βg, hg⟩ := along_stopped P.hRun hGerm
  obtain ⟨βf, hf⟩ := along_stopped P.hRun hFlow
  have hGeometry : P188.Along P.hRun.selection (fun _ T =>
      infraredScale T.native.shell 0 = P.hRun.selection.s.val / 2) := by
    apply Eventually.of_forall
    intro β hβ ξ i sites
    exact (P188.run P.hRun.selection β hβ ξ i sites).nativeScale_zero_eq
  obtain ⟨βs, hs⟩ := along_stopped P.hRun hGeometry
  have hCoupling := routeBSelected_coupling_eventually_lt_of_quarticOn P
    hAt.2.2.2.2.1 (packet8_stoppedReference_of_packet5On P).radius_pos
  refine ⟨C, hUnitDegree, ?_⟩
  intro κ b δ hκ hκle hb hble hδ
  have hOrd := packet8_shortLagPhysicalAndLinearUnitAdmission_on_stoppedSelection
    P ⟨hDegreeAtScale, a, K₀, r, hr, ha, hGerm⟩ hCaps
    p.2.2.property.le hb.le hRate hble hδ hShell'
  filter_upwards [hOrd, hCoupling, eventually_ge_atTop βg, eventually_ge_atTop βf,
    eventually_ge_atTop βs]
    with β₀ hOrdAt hCouplingAt hβg hβf hβs
  intro hbase β hβ hbβ x y hx T R Cd S
  let X := packet8NativeRunYPhysical T
  have hOrdT : ∀ j, X.withoutSources.Admissible κ b 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j := by
    intro j
    have hJ := (hOrdAt hbase β hβ hbβ x y hx j).1
    simp only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hJ
    exact Item5PrescribedExpansion.admissible_of_le_weights hκ hκle hb.le le_rfl hJ
  obtain ⟨_, hFlowAt⟩ := hf β₀ hβf β hβ hbβ x y hx
  have hsEq := hs β₀ hβs β hβ hbβ x y hx
  have hSpatial : 12 * κ * Real.sqrt (infraredScale T.native.shell 0) ≤ a.val := by
    rw [hsEq]
    exact (mul_le_mul_of_nonneg_right
      (by linarith only [hκle, hRate] : 12 * κ ≤ C.κ / 8) (Real.sqrt_nonneg _)).trans ha
  have hDeg : b * Real.sqrt (infraredScale T.native.shell 0) ≤ 1 := by
    rw [hsEq]
    exact (mul_le_mul_of_nonneg_right hble (Real.sqrt_nonneg _)).trans hDegreeAtScale
  exact packet9RouteBProjected_admission_of_ordinaryAdmission R.radius_pos S
    (by simpa only [Real.norm_eq_abs] using hCouplingAt hbase β hβ hbβ x y hx)
    (hg β₀ hβg β hβ hbβ x y hx) hr hκ hb one_pos one_pos one_pos hOrdT
    (hFlowAt.2.1 0) hSpatial hDeg

end TiltedIsing.Impl.RG.Weak51
