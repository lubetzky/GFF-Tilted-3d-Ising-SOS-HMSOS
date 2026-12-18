-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicCovarianceOnBandRestricted
import all TiltedIsing.Impl.RG.AtomicCovarianceOn
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.TracedMultipliers
import Mathlib.Tactic

/-! # Compact stopped covariance from the native bulk response -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

open Set

local instance : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The native analytic bulk response on the selected stopped law. -/
def Packet8AtomicBulkResponseOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  Packet8AtomicEventuallyOn P fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
    ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property))

/-- Assemble the eventual atomic inputs with native bulk response on their stopped law. -/
theorem packet8NativeInputsForP8On_of_atomicEventually_of_nativeBulk
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hCorrected : Packet8AtomicCorrectedOn P) (hQuartic : Packet8AtomicQuarticOn P)
    (hDensity : Packet8AtomicDensityOn P C) (hBulk : Packet8AtomicBulkResponseOn P)
    (hLattice : Packet8AtomicLatticeOn P) (hShell : Packet8AtomicShellOn P r)
    (hUVTerminal : Packet8AtomicUVRadiusOn P r) (hWard : Packet8AtomicWardOn P r)
    (hUV : Packet8AtomicUVOn P r) (hPlane : Packet8AtomicPlaneOn P r)
    (hRows : Packet8AtomicRowsOn P C r) :
    Packet8NativeInputsForP8On P := by
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let R := packet8_stoppedReference_of_packet5On P
  obtain ⟨m, hm, hWeight⟩ := coefficientRgCompactLiquidWeightSet_edgeWeight_lower Q.weights
  obtain ⟨a, c, K, s, hs, hCorr⟩ := hCorrected
  obtain ⟨δ, βdisc, hδ, hDisc⟩ := P.discriminant_floor
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  have hDecay : Tendsto (coefficientRgMovingScale B q) atTop (𝓝 0) :=
    firstBulkRate_tendsto_zero B q hq
  have hSmall : ∀ᶠ β : ℝ in atTop, C * coefficientRgMovingScale B q β < δ :=
    (tendsto_order.1 (by simpa using hDecay.const_mul C)).2 δ hδ
  obtain ⟨βcold, hCold⟩ := eventually_atTop.mp (hScale.and hSmall)
  have hTogether := (eventually_ge_atTop (max R.base (max βdisc βcold))).and
    (hDensity.and (hBulk.and (hLattice.and (hShell.and (hUVTerminal.and
      (hWard.and (hUV.and (hPlane.and hRows))))))))
  obtain ⟨β₀, hβ₀, hD, hB, hL, hS, hT, hW, hU, hP, hR⟩ := hTogether.exists
  have hbase : R.base ≤ β₀ := (le_max_left _ _).trans hβ₀
  refine ⟨m, C, r, hm, hC, hr, hr₁, a, c, K, s, hs, hCorr, hQuartic, β₀, hbase, ?_⟩
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let D := A.trajectory.native
  let g := J.inverse A.trajectory.quarticLimit
  let density := Classical.choice (hD hbase β hβ hb x y hx)
  let shell := hP hbase β hβ hb x y hx
  let μ := shell.choose
  let f := shell.choose_spec.choose
  obtain ⟨hσ, hf, hlimit⟩ := shell.choose_spec.choose_spec
  let : ∀ j a b, SigmaFinite (μ j a b) := hσ
  have hedge := hWeight _ ((Q.pressureChart β A.stopped hb x y hx).weights_mem
    A.point.val A.point.property)
  let bulk := Classical.choice (hB hbase β hβ hb x y hx)
  have hTerminal := packet8RemergeTerminal_of_shellRegularity_and_uvTerminal
    (hS hbase β hβ hb x y hx) (hT hbase β hβ hb x y hx)
  have hTail : Packet8ReferenceTerminalTailClause D g (packet8TestPairs r) := by
    intro J₁ J₂ htest
    obtain ⟨hShell₁, hUV₁, hLimitUV⟩ := hTerminal J₁ J₂ htest
    obtain ⟨ψ, hψ⟩ := htest
    refine ⟨⟨hShell₁, hUV₁⟩, fun a b => ⟨fun j => ?_, hLimitUV a b⟩⟩
    rw [packet9PlaneShell_eq_limUnder_fourSource]
    exact tendsto_nhds_limUnder ⟨_, hlimit j a b ψ J₁ J₂ hψ⟩
  have hβDisc : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q βdisc).threshold ≤ β :=
    (max_le_max le_rfl ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀))).trans hβ
  have hβCold : βcold ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hβ₀.trans ((le_max_right _ _).trans hβ)))
  obtain ⟨hScaleβ, hSmallβ⟩ := hCold β hβCold
  have hCouplingSmall : |g| < 4 * Real.pi * (packet7C3Parameters D).discriminant :=
    ((density.coupling_small.trans (mul_le_mul_of_nonneg_left
      (hScaleβ ⟨(x, y), hx⟩) hC.le)).trans_lt hSmallβ).trans_le (hDisc β hβDisc hb x y hx)
  have hBilinear := packet8PlaneRunBilinearFor_of_clause hTail
  have hWardField := packet8WardMultiplierInput_of_pairs_clause
    (abs_tau_lt_one _ hCouplingSmall) hBilinear (hW hbase β hβ hb x y hx)
  have hUVField (hGaussian : Packet8GaussianUVInputMeasured D) :=
    packet8UVMultiplierInput_of_pairs_clause hBilinear
      (hU hbase β hβ hb x y hx hGaussian
        (packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian D))
  have hSpatial j a b ψ J₁ J₂ ht := (hlimit j a b ψ J₁ J₂ ht).limUnder_eq
  have hDl := packet8PlaneShellMultiplierLabelled_of_anchored μ f hf
    (D := D) (g := g) (U := packet8NativeBall r) (fun j a b ψ J₁ J₂ ht => by
      rw [packet9PlaneShell_eq_limUnder_fourSource]
      exact hSpatial j a b ψ J₁ J₂ ht)
  let transport := packet9ChiralityTransport D density.c
  have hPlane := packet8PlaneShellMultiplier_of_labelledShellLimits
    (fun j J₁ J₂ ht => (hTerminal J₁ J₂ ht).1 j) transport hDl (by
      rintro j a b J₁ J₂ ⟨ψ, ht⟩
      rw [packet9PlaneShell_eq_limUnder_fourSource, hSpatial j a b ψ J₁ J₂ ht]
      exact hlimit j a b ψ J₁ J₂ ht)
  obtain ⟨a₀, B₀, b₀, L₀, ν, G, ha₀, hB₀, hb₀, hG, hWL, hWC, hMass, hRow⟩ :=
    hR hbase (hD hbase) (hP hbase) β hβ hb x y hx
  let plane := packet8AtomicPlaneRows D density.c μ f
  have hMarked := packet8TwoDensityShell_of_rowwiseConnectingMass A.trajectory r plane
    ha₀ hB₀ hb₀ L₀ ν G hG hWL hWC hMass hRow
  exact ⟨⟨density, hedge, bulk, fun _ => hL hbase β hβ hb x y hx,
    hWardField, hUVField, plane, hPlane, hMarked⟩⟩

/-- Assemble band-restricted covariance with the native bulk response and common UV disc. -/
theorem packet8NativeInputsForP8On_of_atomicP4_of_nativeBulk
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {C r γ δUV : ℝ} (hC : 0 < C) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hγ : 0 < γ) (hδUV : 0 < δUV)
    (hCorrected : Packet8AtomicCorrectedOn P) (hQuartic : Packet8AtomicQuarticOn P)
    (hDensity : Packet8AtomicDensityOn P C) (hBulk : Packet8AtomicBulkResponseOn P)
    (hLattice : Packet8AtomicLatticeOn P) (hShell : Packet8AtomicShellOn P r)
    (hUVTerminal : Packet8AtomicUVRadiusOn P r) (hWard : Packet8AtomicWardOn P r)
    (hUV : Packet8AtomicUVCommonDiscOn P r γ δUV) (hPlane : Packet8AtomicPlaneOn P r)
    (hP4 : Packet8AtomicP4On P C r) :
    Packet8NativeInputsForP8On P := by
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let R := packet8_stoppedReference_of_packet5On P
  obtain ⟨m, hm, hWeight⟩ := coefficientRgCompactLiquidWeightSet_edgeWeight_lower Q.weights
  obtain ⟨a, c, K, s, hs, hCorr⟩ := hCorrected
  obtain ⟨δ, βdisc, hδ, hDisc⟩ := P.discriminant_floor
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  obtain ⟨L, hQuarticRun⟩ := hQuartic
  obtain ⟨βquartic, hQuarticAt⟩ := along_stopped P.hRun hQuarticRun
  have hDecay : Tendsto (coefficientRgMovingScale B q) atTop (𝓝 0) :=
    firstBulkRate_tendsto_zero B q hq
  have hSmall (D ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ β : ℝ in atTop, D * coefficientRgMovingScale B q β < ε :=
    (tendsto_order.1 (by simpa using hDecay.const_mul D)).2 ε hε
  obtain ⟨βcold, hCold⟩ := eventually_atTop.mp
    (hScale.and ((hSmall C (min δ (min γ δUV)) (lt_min hδ (lt_min hγ hδUV))).and
      (hSmall L.val R.σ R.inverse_radius_pos)))
  let cutoff := max (max R.base βdisc) (max βcold βquartic)
  have hTogether := (eventually_ge_atTop cutoff).and
    (hDensity.and (hBulk.and (hLattice.and (hShell.and (hUVTerminal.and
      (hWard.and (hUV.and (hPlane.and hP4))))))))
  obtain ⟨β₀, hβ₀, hD, hB, hL, hS, hT, hW, hU, hP, hR⟩ := hTogether.exists
  have hbase : R.base ≤ β₀ := ((le_max_left ..).trans (le_max_left ..)).trans hβ₀
  refine ⟨m, C, r, hm, hC, hr, hr₁, a, c, K, s, hs, hCorr, ⟨L, hQuarticRun⟩, β₀, hbase, ?_⟩
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let D := A.trajectory.native
  let g := J.inverse A.trajectory.quarticLimit
  let density := Classical.choice (hD hbase β hβ hb x y hx)
  let shell := hP hbase β hβ hb x y hx
  let μ := shell.choose
  let f := shell.choose_spec.choose
  obtain ⟨hσ, hf, hlimit⟩ := shell.choose_spec.choose_spec
  let : ∀ j a b, SigmaFinite (μ j a b) := hσ
  have hedge := hWeight _ ((Q.pressureChart β A.stopped hb x y hx).weights_mem
    A.point.val A.point.property)
  let bulk := Classical.choice (hB hbase β hβ hb x y hx)
  have hTerminal := packet8RemergeTerminal_of_shellRegularity_and_uvTerminal
    (hS hbase β hβ hb x y hx) (hT hbase β hβ hb x y hx)
  have hTail : Packet8ReferenceTerminalTailClause D g (packet8TestPairs r) := by
    intro J₁ J₂ htest
    obtain ⟨hShell₁, hUV₁, hLimitUV⟩ := hTerminal J₁ J₂ htest
    obtain ⟨ψ, hψ⟩ := htest
    refine ⟨⟨hShell₁, hUV₁⟩, fun a b => ⟨fun j => ?_, hLimitUV a b⟩⟩
    rw [packet9PlaneShell_eq_limUnder_fourSource]
    exact tendsto_nhds_limUnder ⟨_, hlimit j a b ψ J₁ J₂ hψ⟩
  have hβDisc₀ : βdisc ≤ β₀ := ((le_max_right ..).trans (le_max_left ..)).trans hβ₀
  have hβDisc : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q βdisc).threshold ≤ β :=
    (max_le_max le_rfl hβDisc₀).trans hβ
  have hβCold₀ : βcold ≤ β₀ := ((le_max_left ..).trans (le_max_right ..)).trans hβ₀
  have hβQuartic₀ : βquartic ≤ β₀ := ((le_max_right ..).trans (le_max_right ..)).trans hβ₀
  obtain ⟨hScaleβ, hSmallβ, hQuarticSmallβ⟩ :=
    hCold β (hβCold₀.trans ((le_max_right ..).trans hβ))
  have hQuarticSmall : |A.trajectory.quarticLimit| < R.σ :=
    (hQuarticAt β₀ hβQuartic₀ β hβ hb x y hx).trans_lt
      ((mul_le_mul_of_nonneg_left (hScaleβ ⟨(x, y), hx⟩) L.property.le).trans_lt hQuarticSmallβ)
  have hColdCoupling : |g| < min δ (min γ δUV) :=
    (density.coupling_small.trans (mul_le_mul_of_nonneg_left (hScaleβ ⟨(x, y), hx⟩)
      hC.le)).trans_lt hSmallβ
  have hCouplingSmall : |g| < 4 * Real.pi * (packet7C3Parameters D).discriminant :=
    hColdCoupling.trans_le ((min_le_left _ _).trans (hDisc β hβDisc hb x y hx))
  have hBilinear := packet8PlaneRunBilinearFor_of_clause hTail
  have hWardField := packet8WardMultiplierInput_of_pairs_clause
    (abs_tau_lt_one _ hCouplingSmall) hBilinear (hW hbase β hβ hb x y hx)
  have hUVField (hGaussian : Packet8GaussianUVInputMeasured D) :=
    packet8UVMultiplierInput_of_pairs_clause hBilinear
      (hU hbase β hβ hb x y hx hQuarticSmall
        (hColdCoupling.trans_le (min_le_right _ _)) hGaussian
        (packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian D))
  have hSpatial j a b ψ J₁ J₂ ht := (hlimit j a b ψ J₁ J₂ ht).limUnder_eq
  have hDl := packet8PlaneShellMultiplierLabelled_of_anchored μ f hf
    (D := D) (g := g) (U := packet8NativeBall r) (fun j a b ψ J₁ J₂ ht => by
      rw [packet9PlaneShell_eq_limUnder_fourSource]
      exact hSpatial j a b ψ J₁ J₂ ht)
  let transport := packet9ChiralityTransport D density.c
  have hPlane := packet8PlaneShellMultiplier_of_labelledShellLimits
    (fun j J₁ J₂ ht => (hTerminal J₁ J₂ ht).1 j) transport hDl (by
      rintro j a b J₁ J₂ ⟨ψ, ht⟩
      rw [packet9PlaneShell_eq_limUnder_fourSource, hSpatial j a b ψ J₁ J₂ ht]
      exact hlimit j a b ψ J₁ J₂ ht)
  let plane := packet8AtomicPlaneRows D density.c μ f
  have hMarked := hR hbase (hD hbase) (hP hbase) β hβ hb x y hx
  exact ⟨⟨density, hedge, bulk, fun _ => hL hbase β hβ hb x y hx,
    hWardField, hUVField, plane, hPlane, hMarked⟩⟩

end TiltedIsing.Impl.RG.Weak51
