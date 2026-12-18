-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBCalibrationCanonicalBoth
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceRouteBCalibrationCanonicalAnnularReference
public import TiltedIsing.Impl.V2.TraceRouteBCalibrationProjectedLatticeCanonical
public import TiltedIsing.Impl.V2.TraceRouteBCalibrationStoppedAdmissionAtPrices

public import TiltedIsing.Impl.RG.RouteBCalibrationAdmittedBoth

public import TiltedIsing.Impl.RG.RouteBCalibrationCanonicalAnnularReference

public import TiltedIsing.Impl.RG.RouteBCalibrationStoppedAdmissionAtPrices

public import TiltedIsing.Impl.RG.RouteBCalibrationProjectedLatticeCanonical

import all TiltedIsing.Impl.RG.AtomicCovarianceOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Packet3 FiniteWindow FiniteWindow.TwoRun FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Height

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Transfer

/-- Trace selection variant of the declaration at `RouteBCalibrationCanonicalBoth.lean`. -/
theorem packet9RouteB_periodAndRecurrence_of_shortLag_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData) (Cd : ℝ) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let P := (traceShortLagPickV2_1_of_approvedInputs hF hL
      honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall).choose
    ∀ (hIncomingOnBand : Packet9RouteBSelectedLocalizedIncoming P.hRun.support.val),
      ∃ d > (0 : ℝ), ∃ Z,
        ∃ hPhysical : RouteBPhysicalLogOrdersWithPredecessorsOn P.hRun.selection.P d Z,
        Packet8AtomicEventuallyOn P (fun A J =>
          let g := J.inverse A.trajectory.quarticLimit
          let R := packet7C3ReferenceDensityHistory A.trajectory.native J.inverse
            (packet8_stoppedReference_of_packet5On P).ρ
            (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
          ∀ hdens : Nonempty (Packet8NativeSelectedDensityAt A.matched R Cd),
          let c := (Classical.choice hdens).c
          ∃ i : P.weights.weights × DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b,
          movingNativeChart A.trajectory.outer = movingNativeChart (P.hRun.selection.P.O i.1 i.2) ∧
          ∃ hg : |g| < d,
          ∃ hRead : Packet9RouteBCalibrationAnnularReferenceAt P.hRun.selection.P hPhysical i g hg,
          ∃ V : RouteBReferenceOrders,
          ∃ hfinCompact : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
            (packet7C3Parameters (packet7C3SelectedChart P.hRun.selection.P i)).discriminant)^r •
            V f n hf χ α r).variation Set.univ) ≠ ⊤,
          ∃ hPinned : V.PinnedViaUV (packet7C3SelectedChart P.hRun.selection.P i),
            (hOrderComparison : ∀ (m : ℕ) (hm : 3 ≤ m + 1) (j : ℕ),
              ∀ (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
                RouteBCalibrationOrderComparisonAt (packet7C3SelectedChart P.hRun.selection.P i) g j
                  (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose
                  (hRead V hfinCompact c hPinned m hm).choose c a k 1) →
          ∀ (B₀ : HmsosCanonicalAnalyticBulkResponse)
            (hUV : ∀ E, (B₀.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
            (hShell : ∀ E j,
              (B₀.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j),
            let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
            let D := A.trajectory.native
            Packet9RouteBLowShellBound B D g (packet9ChiralityTransport D c) ∧
              Packet9RouteBUniformSubwordRecurrence B D g (packet9ChiralityTransport D c)) := by
  intro ε hε hsmall P hIncomingOnBand
  obtain ⟨d, hd, σ, hσ, Z, hPhysical, hCompactRead⟩ :=
    packet9RouteB_calibrationAnnularReference_of_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀
      hIncomingOnBand
  have hQuartic : Packet8AtomicQuarticOn P :=
    (traceShortLagPickV2_1_of_approvedInputs hF hL honeycombTorusParitySignInput_holds
      hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall).choose_spec.2.2.2.2.1
  have hCold := routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic (lt_min hd hσ)
  let r := min Real.pi (P.hRun.selection.s.val / P.hRun.support.val)
  have hr : 0 < r := lt_min Real.pi_pos (div_pos P.hRun.selection.s.property P.hRun.support.property)
  obtain ⟨kLattice, hLattice⟩ :=
    packet9RouteBProjectedLatticeScalar_hasSum_on_shortLagSelection_forTrace hBulk hL hksw hPrinted F hF
      hr (min_le_left ..) (min_le_right ..)
  obtain ⟨C, p, _, κ, rate, τ, b, δ₀, B₀cap, CU, _, _, hb, hB₀cap, hδ₀,
    hRate, hRateMax, hτ, hDegree, hAdmission⟩ :=
    packet9RouteB_calibrationStoppedAdmissionAtPrices_of_shortLag_forTrace F hF hL
      honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall P rfl
  obtain ⟨δRec, hδRec, _, hConsume⟩ :=
    packet9RouteB_periodAndRecurrence_of_successorCalibrationAtPrices
      p.1.property p.2.1.property hδ₀ hb hB₀cap hDegree
  obtain ⟨δ, hδ, hδle, hAdmission⟩ := hAdmission δRec hδRec Cd
  refine ⟨d, hd, Z, hPhysical, ?_⟩
  filter_upwards [hCold, hLattice, hAdmission] with β₀ hColdAt hLatticeAt hAdmissionAt
  intro hbase β hβ hbβ x y hx
  obtain ⟨i, hChart, hSpace, hGram, hUnit, hPred, hReference⟩ :=
    hAdmissionAt hbase β hβ hbβ x y hx
  intro g R hdens c
  obtain ⟨V, hPinned, hfin, yScale, pScale, hy, hp, hY, hP, hCompare⟩ :=
    hReference (Classical.choice hdens)
  have hgSmall : |g| < min d σ := by
    simpa only [Real.norm_eq_abs] using hColdAt hbase β hβ hbβ x y hx
  have hg : |g| < d := hgSmall.trans_le (min_le_left ..)
  have hRead := hCompactRead i g hg (hgSmall.trans_le (min_le_right ..))
  have hPinnedCompact : V.PinnedViaUV (packet7C3SelectedChart P.hRun.selection.P i) := by
    simpa only [Packet8NativeTrajectoryAt.native, packet7C3SelectedChart, hChart] using hPinned
  have hfinCompact : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (packet7C3SelectedChart P.hRun.selection.P i)).discriminant)^r •
      V f n hf χ α r).variation Set.univ) ≠ ⊤ := by
    simpa only [Packet8NativeTrajectoryAt.native, packet7C3SelectedChart, hChart] using hfin
  refine ⟨i, hChart, hg, hRead, V, hfinCompact, hPinnedCompact, ?_⟩
  intro hOrderComparison B₀ hUV hShell B D
  exact packet9RouteB_periodAndRecurrence_of_admittedAnnularReference
    _ B F β x y _ hbβ hx _ _ P.hRun.selection.P d Z hPhysical i g hg hRead hChart
    V c hPinnedCompact hfinCompact hfin kLattice κ (2 * b) δRec p.1.val p.2.1.val
    δ yScale pScale hy hp (by positivity) hδ.le (hδle.trans (min_le_right ..))
    p.1.property.le p.2.1.property.le hY hP hCompare
    (hLatticeAt hbase β hβ hbβ x y hx B₀ hUV hShell) hOrderComparison
    (hConsume _ hRate hRateMax hτ hSpace hGram hUnit hPred)

end TiltedIsing.Impl.RG.Weak51
