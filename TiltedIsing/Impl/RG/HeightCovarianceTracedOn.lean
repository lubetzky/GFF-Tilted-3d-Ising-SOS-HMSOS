-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawTracedOn
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.RG.GaussianUVYNativeLimits

/-! # Covariance on the traced law -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Transfer
open scoped NNReal Topology

/-- Cold covariance estimates on the member already fixed by the trace. -/
structure Packet8TracedCovarianceMemberOn {F : Family} {P : Packet10SectorLawStoppedProducerInputsOn F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAtOn P hb hx) (m C ρ σ : ℝ) where
  forward : ℝ → ℝ
  inverse : ℝ → ℝ
  radius_pos : 0 < ρ
  forward_analytic : AnalyticOnNhd ℝ forward (Set.Ioo (-ρ) ρ)
  forward_injective : Set.InjOn forward (Set.Ioo (-ρ) ρ)
  inverse_analytic : AnalyticOnNhd ℝ inverse (Set.Ioo (-σ) σ)
  quartic_forward : ∀ g, |g| < ρ →
    Tendsto (packet7C3Quartic A.trajectory.native g) atTop (𝓝 (forward g : ℂ))
  inverse_spec : ∀ ell, |ell| < σ → |inverse ell| < ρ ∧ forward (inverse ell) = ell
  field_pos : ∀ g, |g| < ρ → ∀ j, 0 < (packet7C3Field A.trajectory.native g j).re
  field_real : ∀ g, |g| < ρ → ∀ j, (packet7C3Field A.trajectory.native g j).im = 0
  quartic_small : |A.trajectory.quarticLimit| < σ
  density : Packet8NativeSelectedDensityAt A.matched
    (packet7C3ReferenceDensityHistory A.trajectory.native inverse ρ radius_pos field_pos) C
  edgeWeight_lower : ∀ i, m ≤ coefficientRgLiquidEdgeWeight
    ((P.pressureChart β A.stopped hb x y hx).data.weights A.point.val A.point.property) i
  cold_small : C * P.nativeScale β ⟨(x, y), hx⟩ <
    min m (4 * Real.pi * (packet7C3Parameters A.trajectory.native).discriminant)

namespace Packet8TracedCovarianceMemberOn

variable {F : Family} {P : Packet10SectorLawStoppedProducerInputsOn F}
  {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {A : Packet10SectorLawTraceAtOn P hb hx} {m C ρ σ : ℝ}
  (M : Packet8TracedCovarianceMemberOn A m C ρ σ)

noncomputable abbrev reference : Packet8ReferenceDensityHistory A.trajectory.native :=
  packet7C3ReferenceDensityHistory A.trajectory.native M.inverse ρ M.radius_pos M.field_pos

noncomputable abbrev coupling : ℝ := M.reference.coupling A.trajectory.quarticLimit

private theorem readsNative :
    Packet9ReferenceRunReadsNative A.trajectory.native M.reference M.coupling := by
  have hg : |M.coupling| < ρ := (M.inverse_spec _ M.quartic_small).1
  have hfield (j : ℕ) : ((packet7C3Field A.trajectory.native M.coupling j).re : ℂ) =
      packet7C3Field A.trajectory.native M.coupling j :=
    Complex.ext (by simp) (by simp [M.field_real _ hg j])
  intro j f
  simp only [reference, packet7C3ReferenceDensityHistory, ite_eq_left hg, hfield, and_self]

end Packet8TracedCovarianceMemberOn

/-- Spectral, corrected lattice and plane inputs on the fixed traced law and trajectory. -/
structure Packet8TracedCovarianceInputsOn {F : Family} {P : Packet10SectorLawStoppedProducerInputsOn F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {A : Packet10SectorLawTraceAtOn P hb hx} {m C ρ σ : ℝ}
    (M : Packet8TracedCovarianceMemberOn A m C ρ σ) (r : ℝ)
    (a c K : P188.Pos) (s : ℝ≥0) where
  bulk : CoefficientRgBulkSourceResponseData
    ((P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property)
  corrected : P188.Corrected A.trajectory a c K s
  lattice : P188.Corrected A.trajectory a c K s →
    A.trajectory.ShellSeries ∧ A.trajectory.ShellPointwise ∧ A.trajectory.UVPointwise
  ward : Packet8WardMultiplierInput A.trajectory.native M.coupling (packet8NativeBall r)
  uv_multiplier : Packet8GaussianUVInputMeasured A.trajectory.native →
    Packet8UVMultiplierInput A.trajectory.native M.coupling (packet8NativeBall r)
  plane : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ
  plane_readout : Packet8PlaneShellMultiplier A.trajectory.native M.coupling (packet8NativeBall r)
    (packet9ChiralityTransport A.trajectory.native M.density.c) plane
  marked_comparison : Packet8TwoDensityShell A.trajectory r plane

end TiltedIsing.Impl.RG.Weak51
