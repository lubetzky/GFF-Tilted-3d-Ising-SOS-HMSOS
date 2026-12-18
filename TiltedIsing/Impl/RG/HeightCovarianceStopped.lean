-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputs
import TiltedIsing.Impl.RG.BulkFirstStepRates

/-! # Covariance inputs remaining after the stopped estimates -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Set TiltedIsing.Impl.Reference
open scoped NNReal Topology

/-- Transport a estimate along the alignment, allowing the consumer to
raise the temperature cutoff. -/
private theorem along_stopped {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputs F} (G : Packet10StoppedP188Alignment hF P)
    {p : ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      {w : LiquidHoneycombWeights} (d : ℝ), Packet8NativeTrajectoryAt hb hx w d → Prop}
    (h : P188.Along G.selection p) :
    ∃ βmin : ℝ, ∀ β₀ : ℝ, βmin ≤ β₀ → ∀ (β : ℝ)
      (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF P β₀).threshold ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF P β₀ hβ hb hx
      p _ A.trajectory := by
  obtain ⟨b, hbound⟩ := eventually_atTop.mp h
  refine ⟨max G.cutoff b, ?_⟩
  intro β₀ h₀ β hβ hb x y hx
  have hcut : G.cutoff ≤ β₀ := (le_max_left ..).trans h₀
  have hbnd : b ≤ β := ((le_max_right ..).trans h₀).trans ((le_max_right ..).trans hβ)
  have hβG : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF P G.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hcut).trans hβ
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF P G.cutoff hβG hb hx
  let chart := P.pressureChart β A.stopped hb x y hx
  let i : P.weights.weights :=
    ⟨chart.data.weights A.point.val A.point.property, chart.weights_mem A.point.val A.point.property⟩
  change p _ A.trajectory
  obtain ⟨hS, sites, hd, hRun⟩ := G.run_eq β hβG hb x y hx
  have heq : A.trajectory = (hd ▸ P188.run G.selection β hS ⟨(x, y), hx⟩ i sites) :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eq F hF P G.cutoff hβG hb hx).trans hRun
  have hcast (d : ℝ) (hd' : coefficientRgMovingScale G.selection.B.val G.selection.q.val β = d) :
      p d (hd' ▸ P188.run G.selection β hS ⟨(x, y), hx⟩ i sites) := by
    cases hd'
    exact hbound β hbnd hS ⟨(x, y), hx⟩ i sites
  rw [heq]
  exact hcast _ hd

/-- The analytic reference on one stopped chart. -/
structure Packet8StoppedReferenceAt (D : AdaptedInfraredCutoffData) (ρ σ : ℝ) where
  forward : ℝ → ℝ
  inverse : ℝ → ℝ
  forward_analytic : AnalyticOnNhd ℝ forward (Ioo (-ρ) ρ)
  forward_injective : InjOn forward (Ioo (-ρ) ρ)
  inverse_analytic : AnalyticOnNhd ℝ inverse (Ioo (-σ) σ)
  quartic_forward : ∀ g, |g| < ρ → Tendsto (packet7C3Quartic D g) atTop (𝓝 (forward g : ℂ))
  inverse_spec : ∀ ell, |ell| < σ → |inverse ell| < ρ ∧ forward (inverse ell) = ell
  field_pos : ∀ g, |g| < ρ → ∀ j, 0 < (packet7C3Field D g j).re
  field_real : ∀ g, |g| < ρ → ∀ j, (packet7C3Field D g j).im = 0

/-- One pair of analytic radii for the traced family, available at all
cutoffs above the reference's base cutoff. -/
structure Packet8StoppedReferenceFamily {F : Family} (hF : Admissible F)
    (P : Packet10SectorLawStoppedProducerInputs F) where
  base : ℝ
  ρ : ℝ
  σ : ℝ
  radius_pos : 0 < ρ
  inverse_radius_pos : 0 < σ
  referenceAt : ∀ (β₀ : ℝ), base ≤ β₀ → ∀ (β : ℝ)
    (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF P β₀).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
    let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF P β₀ hβ hb hx
    Packet8StoppedReferenceAt A.trajectory.native ρ σ

/-- Choose the reference from the uniform estimates. -/
noncomputable def packet8_stoppedReference_of_packet5 {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) :
    Packet8StoppedReferenceFamily hF P.toPacket10SectorLawStoppedProducerInputs := Classical.choice <| by
  obtain ⟨base, hReference⟩ := P.reference_estimates
  obtain ⟨ρ, σ, hρ, hσ, hfields⟩ := packet8_traced_referenceFields_of_packet7
    F hF P.toPacket10SectorLawStoppedProducerInputs base hReference
  refine ⟨⟨base, ρ, σ, hρ, hσ, ?_⟩⟩
  intro β₀ hbase β hβ hb x y hx
  let h := hfields β₀ hbase β hβ hb x y hx
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1,
    h.choose_spec.choose_spec.2.2.2.1, h.choose_spec.choose_spec.2.2.2.2.1,
    h.choose_spec.choose_spec.2.2.2.2.2.1, h.choose_spec.choose_spec.2.2.2.2.2.2⟩

/-- Density and the remaining covariance estimates on the reference and
on the already selected stopped run. -/
structure Packet8TracedCovarianceResidual {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAt P hb hx) {ρ σ : ℝ}
    (J : Packet8StoppedReferenceAt A.trajectory.native ρ σ) (hρ : 0 < ρ)
    (m C r : ℝ) (a c K : P188.Pos) (s : ℝ≥0) where
  density : Packet8NativeSelectedDensityAt A.matched
    (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse ρ hρ J.field_pos) C
  edgeWeight_lower : ∀ i, m ≤ coefficientRgLiquidEdgeWeight
    ((P.pressureChart β A.stopped hb x y hx).data.weights A.point.val A.point.property) i
  bulk : CoefficientRgBulkSourceResponseData
    ((P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property)
  lattice : P188.Corrected A.trajectory a c K s →
    A.trajectory.ShellSeries ∧ A.trajectory.ShellPointwise ∧ A.trajectory.UVPointwise
  ward : Packet8WardMultiplierInput A.trajectory.native
    (J.inverse A.trajectory.quarticLimit) (packet8NativeBall r)
  uv_multiplier : Packet8GaussianUVInputMeasured A.trajectory.native →
    Packet8UVMultiplierInput A.trajectory.native
      (J.inverse A.trajectory.quarticLimit) (packet8NativeBall r)
  plane : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ
  plane_readout : Packet8PlaneShellMultiplier A.trajectory.native
    (J.inverse A.trajectory.quarticLimit) (packet8NativeBall r)
    (packet9ChiralityTransport A.trajectory.native density.c) plane
  marked_comparison : Packet8TwoDensityShell A.trajectory r plane

/-- The remaining producer on fixed reference coordinates.
The estimates are requested on their producer's original run. -/
def Packet8NativeInputsForP8 {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) : Prop :=
  let Q := P.toPacket10SectorLawStoppedProducerInputs
  let R := packet8_stoppedReference_of_packet5 P
  ∃ m C r : ℝ, 0 < m ∧ 0 < C ∧ 0 < r ∧ r ≤ 1 ∧
    ∃ (a c K : P188.Pos) (s : ℝ≥0), 0 < s ∧
    P188.Along P.hRun.selection (fun _ T => P188.Corrected T a c K s) ∧
    (∃ L : P188.Pos, P188.Along P.hRun.selection (fun d T => |T.quarticLimit| ≤ L.val * d)) ∧
    ∃ (β₀ : ℝ) (hbase : R.base ≤ β₀), ∀ (β : ℝ)
      (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF Q β₀).threshold ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF Q β₀ hβ hb hx
      Nonempty (Packet8TracedCovarianceResidual A
        (R.referenceAt β₀ hbase β hβ hb x y hx) R.radius_pos m C r a c K s)

/-- Supply the analytic, cold and corrected estimates for the old covariance
input on the same law and trajectory. -/
theorem packet8_traced_inputs_of_stoppedForP8 {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF)
    (hNative : Packet8NativeInputsForP8 P) :
    let Q := P.toPacket10SectorLawStoppedProducerInputs
    ∃ m C ρ σ r : ℝ, 0 < m ∧ 0 < C ∧ 0 < σ ∧ 0 < r ∧ r ≤ 1 ∧
      ∃ (a c K : P188.Pos) (s : ℝ≥0), 0 < s ∧ ∃ β₀ : ℝ,
      ∀ (β : ℝ) (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF Q β₀).threshold ≤ β)
        (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
        let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF Q β₀ hβ hb hx
        ∃ M : Packet8TracedCovarianceMember A m C ρ σ,
          Nonempty (Packet8TracedCovarianceInputs M r a c K s) := by
  let Q := P.toPacket10SectorLawStoppedProducerInputs
  let R := packet8_stoppedReference_of_packet5 P
  obtain ⟨m, C, r, hm, hC, hr, hr₁, a, c, K, s, hs, hCorrected, ⟨L, hQuartic⟩,
    βnative, hbase, hResidual⟩ := hNative
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  obtain ⟨δ, βdisc, hδ, hDisc⟩ := P.discriminant_floor
  obtain ⟨βcorr, hCorr⟩ := along_stopped P.hRun hCorrected
  obtain ⟨βquartic, hQuartic⟩ := along_stopped P.hRun hQuartic
  have hDecay : Tendsto (coefficientRgMovingScale B q) atTop (𝓝 0) :=
    firstBulkRate_tendsto_zero B q hq
  have hSmall (D ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ β in atTop, D * coefficientRgMovingScale B q β < ε :=
    (tendsto_order.1 (by simpa using hDecay.const_mul D)).2 ε hε
  obtain ⟨βcold, hCold⟩ := eventually_atTop.mp
    (hScale.and ((hSmall C (min m δ) (lt_min hm hδ)).and
      (hSmall L.val R.σ R.inverse_radius_pos)))
  let β₀ := max (max βnative βdisc) (max (max βcorr βquartic) βcold)
  refine ⟨m, C, R.ρ, R.σ, r, hm, hC, R.inverse_radius_pos, hr, hr₁, a, c, K, s, hs, β₀, ?_⟩
  intro β hβ hb x y hx
  have hnative : βnative ≤ β₀ := (le_max_left ..).trans (le_max_left ..)
  have hdisc : βdisc ≤ β₀ := (le_max_right ..).trans (le_max_left ..)
  have hcorr : βcorr ≤ β₀ := ((le_max_left ..).trans (le_max_left ..)).trans (le_max_right ..)
  have hquartic : βquartic ≤ β₀ := ((le_max_right ..).trans (le_max_left ..)).trans (le_max_right ..)
  have hcold : βcold ≤ β := (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)).trans hβ
  have hβnative : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF Q βnative).threshold ≤ β :=
    (max_le_max le_rfl hnative).trans hβ
  have hβdisc : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF Q βdisc).threshold ≤ β :=
    (max_le_max le_rfl hdisc).trans hβ
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF Q β₀ hβ hb hx
  obtain ⟨I⟩ := hResidual β hβnative hb x y hx
  obtain ⟨hScale, hCold, hQuarticSmall⟩ := hCold β hcold
  have hSmallQuartic : |A.trajectory.quarticLimit| < R.σ :=
    (hQuartic β₀ hquartic β hβ hb x y hx).trans_lt
      ((mul_le_mul_of_nonneg_left (hScale ⟨(x, y), hx⟩) L.property.le).trans_lt hQuarticSmall)
  have hSmallCold : C * Q.nativeScale β ⟨(x, y), hx⟩ <
      min m (4 * Real.pi * (packet7C3Parameters A.trajectory.native).discriminant) :=
    ((mul_le_mul_of_nonneg_left (hScale ⟨(x, y), hx⟩) hC.le).trans_lt hCold).trans_le
      (min_le_min le_rfl (hDisc β hβdisc hb x y hx))
  let J := R.referenceAt βnative hbase β hβnative hb x y hx
  let M : Packet8TracedCovarianceMember A m C R.ρ R.σ :=
    ⟨J.forward, J.inverse, R.radius_pos, J.forward_analytic, J.forward_injective,
      J.inverse_analytic, J.quartic_forward, J.inverse_spec, J.field_pos, J.field_real,
      hSmallQuartic, I.density, I.edgeWeight_lower, hSmallCold⟩
  exact ⟨M, ⟨⟨I.bulk, hCorr β₀ hcorr β hβ hb x y hx, I.lattice, I.ward, I.uv_multiplier,
    I.plane, I.plane_readout, I.marked_comparison⟩⟩⟩

end TiltedIsing.Impl.RG.Weak51
