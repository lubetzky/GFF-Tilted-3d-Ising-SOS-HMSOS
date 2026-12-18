-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
public import TiltedIsing.Impl.RG.RouteBCalibrationCanonicalReferenceAdmission
public import TiltedIsing.Impl.Reference.C3NativeRun
import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
import TiltedIsing.Impl.RG.StoppedRemergeScaleCap
import all TiltedIsing.Impl.RG.AtomicCovarianceOn

/-! # Reference admission on the canonical stopped trace -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Dimers Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed

/-- Choose the reference activity below the recurrence cutoff before taking
the cold event. The reference uses the compact chart of the stopped member
and the density coefficients at that member's inverse coupling. -/
theorem packet9RouteB_calibrationReferenceAdmissionOn_of_shortLag
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (C : JetFlowConstants) :
    let h := packet8_shortLagSelected_of_approvedInputs
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
    let P := h.choose
    let sp := P.hRun.support
    let p := packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp)
      ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩
    ∀ {κ b δRec : ℝ}, 0 < κ → κ ≤ p.2.2.val → 0 < b → 0 < δRec →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δRec ∧ Packet8AtomicEventuallyOn P (fun A J =>
        let T := A.trajectory
        let R := packet8_stoppedReference_of_packet5On P
        let g := J.inverse T.quarticLimit
        let AD := movingNativeChart T.outer
        ∃ i : P.weights.weights × DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b,
          AD = movingNativeChart (P.hRun.selection.P.O i.1 i.2) ∧
          ∀ {Cd : ℝ} (S : Packet8NativeSelectedDensityAt A.matched
            (packet7C3ReferenceDensityHistory T.native J.inverse _ R.radius_pos J.field_pos) Cd),
            ∃ V : RouteBReferenceOrders, V.PinnedViaUV T.native ∧ ∃ hfin,
              ∃ scale : ℝ, 0 < scale ∧ scale ≤ 1 ∧ ∀ ell : ℝ, 0 < ell → ell ≤ scale →
                ∀ j, ((packet9RouteBReferenceAllOrderRun AD 1 g S.c V hfin).routeBAllOrderScale
                  ell).Admissible κ b 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j) := by
  intro h P sp p κ b δRec hκ hRate hb hδRec
  let sel := P.hRun.selection
  have hAt := h.choose_spec
  have hCap := hAt.2.2.1
  have hQuartic := hAt.2.2.2.2.1
  obtain ⟨C₀, _, hEnvelope, _⟩ := hAt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : sel.s.val / 2 ≤ 1 := by
    have hRoot := (le_mul_of_one_le_left (Real.sqrt_nonneg (sel.s.val / 2))
      C₀.rho_ge_one).trans hEnvelope.1
    simpa only [one_pow] using (Real.sqrt_le_iff.mp hRoot).2
  have hCompact := hCap.trans (packet10StoppedP188RemergeScaleCap_le_routeBCompactCap sp hPrinted)
  have hCurv := hCap.trans (packet10StoppedP188RemergeScaleCap_le_routeBCurvatureCap sp hPrinted)
  obtain ⟨δ, r, hδ, hδle, hr, hRef⟩ :=
    packet9RouteBSelected_referenceAdmission_at_canonicalPrices
      sp ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩
      hPrinted sel.P hCompact hCurv hs hκ hRate hb hδRec
  refine ⟨δ, hδ, hδle, ?_⟩
  filter_upwards [routeBSelected_outer_mem_compact_on_stoppedTrace P,
    routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic hr,
    routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic
      (packet8_stoppedReference_of_packet5On P).radius_pos] with β₀ hChart hSmall hCoupling
  intro hbase β hβ hbβ x y hx T R g AD
  obtain ⟨i, hi⟩ := hChart hbase β hβ hbβ x y hx
  refine ⟨i, hi, ?_⟩
  intro Cd S
  have hDensity := routeBSelected_sourceDensityBound_of_referenceDensityAt R.radius_pos S
    (by simpa only [Real.norm_eq_abs] using hCoupling hbase β hβ hbβ x y hx)
  have hNative : T.native = packet7C3SelectedChart sel.P i := congrArg physicalNativeShellChart hi
  let densityBound (D : AdaptedInfraredCutoffData) : Prop :=
    ∃ M ≥ 0, ∀ j e v, ‖S.c e v * packet7C3Density D g j
      (packet7C3Chirality (referenceLatticeOrientedFlavor D v))‖ ≤ M
  have hDensity' : densityBound (packet7C3SelectedChart sel.P i) :=
    (congrArg densityBound hNative).mp hDensity
  obtain ⟨V, hPinned, hfin, hAdmission⟩ := hRef i g (hSmall hbase β hβ hbβ x y hx)
  let admitted (A₀ : AdaptedInfraredCutoffData) : Prop :=
    ∃ V : RouteBReferenceOrders, V.PinnedViaUV (physicalNativeShellChart A₀) ∧ ∃ hfin,
      ∃ scale : ℝ, 0 < scale ∧ scale ≤ 1 ∧ ∀ ell : ℝ, 0 < ell → ell ≤ scale →
        ∀ j, ((packet9RouteBReferenceAllOrderRun A₀ 1 g S.c V hfin).routeBAllOrderScale
          ell).Admissible κ b 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j
  exact (congrArg admitted hi).mpr ⟨V, hPinned, hfin, hAdmission S.c hDensity'⟩

end TiltedIsing.Impl.RG.Weak51
