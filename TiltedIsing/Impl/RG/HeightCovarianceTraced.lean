-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawTraced
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.RG.GaussianUVYNativeLimits

/-! # Covariance on the traced law -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Transfer
open scoped NNReal Topology

/-- Cold covariance estimates on the member already fixed by the trace. -/
structure Packet8TracedCovarianceMember {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAt P hb hx) (m C ρ σ : ℝ) where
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

namespace Packet8TracedCovarianceMember

variable {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
  {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {A : Packet10SectorLawTraceAt P hb hx} {m C ρ σ : ℝ}
  (M : Packet8TracedCovarianceMember A m C ρ σ)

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

end Packet8TracedCovarianceMember

/-- Spectral, corrected lattice and plane inputs on the fixed traced law and trajectory. -/
structure Packet8TracedCovarianceInputs {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {A : Packet10SectorLawTraceAt P hb hx} {m C ρ σ : ℝ}
    (M : Packet8TracedCovarianceMember A m C ρ σ) (r : ℝ)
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

/-- Uniform cold constants precede the cutoff for the covariance inputs. Above
the raised threshold the character and spectral reductions apply to the trace. -/
theorem packet8_heightCovarianceProducer_traced
    (hP5Inputs : ∀ (F : Family), Admissible F → Packet10SectorLawStoppedProducerInputs F)
    (hCharacter : ∀ D : AdaptedInfraredCutoffData, Packet8UVYNativeCharacterReadout D)
    (hNative : ∀ (F : Family) (hF : Admissible F),
      let P := hP5Inputs F hF
      ∃ m C ρ σ r : ℝ, 0 < m ∧ 0 < C ∧ 0 < σ ∧ 0 < r ∧ r ≤ 1 ∧
        ∃ (a c K : P188.Pos) (s : ℝ≥0), 0 < s ∧ ∃ β₀ : ℝ,
        ∀ (β : ℝ) (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
          (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
          let A := packet10_sectorLawSelection_traced_provenance F hF P β₀ hβ hb hx
          ∃ M : Packet8TracedCovarianceMember A m C ρ σ,
            Nonempty (Packet8TracedCovarianceInputs M r a c K s)) :
    ∀ (F : Family) (hF : Admissible F), ∃ β₀ : ℝ,
      Packet10HeightCovarianceProducer
        (packet10_sectorLawSelection_traced F hF (hP5Inputs F hF) β₀) := by
  intro F hF
  obtain ⟨m, C, ρ, σ, r, hm, _, _, hr, hr1, a, c, K, s, _, β₀, hmember⟩ := hNative F hF
  refine ⟨β₀, ?_⟩
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_provenance F hF (hP5Inputs F hF) β₀ hβ hb hx
  obtain ⟨M, ⟨I⟩⟩ := hmember β hβ hb x y hx
  obtain ⟨f, hf, _⟩ := exists_edgeSpectralDensity _ I.bulk
  have huv : Packet8GaussianUVInputMeasured A.trajectory.native :=
    ⟨packet8UVScalarJointAnalytic_finiteCutoff _,
      packet8UVYBoundAndLimits_of_nativeCharacterReadout _ (hCharacter _)⟩
  obtain ⟨hSeries, hShell, hUV⟩ := I.lattice I.corrected
  have hExpansion := packet8_edgeSpectralExpansion_of_inputs hf A.matched M.density
    M.readsNative hm M.edgeWeight_lower (M.cold_small.trans_le (min_le_left _ _))
    (M.density.coupling_small.trans_lt (M.cold_small.trans_le (min_le_right _ _)))
    hr hr1 I.ward (I.uv_multiplier huv) I.plane_readout I.marked_comparison hSeries hShell hUV
  exact ⟨_, packet10_heightCovarianceAt_of_edgeExpansion I.bulk hf _ hExpansion⟩

end TiltedIsing.Impl.RG.Weak51
