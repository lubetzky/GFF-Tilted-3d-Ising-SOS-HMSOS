-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TracedMultipliers
public import TiltedIsing.Impl.RG.GaussianUVInputRepair
public import TiltedIsing.Impl.RG.SectorLawTracedStoppedTrajectory
import Mathlib.Tactic

/-! # Stopped coupling radii -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter
open scoped Topology

open TiltedIsing.Impl.Reference

variable {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
  {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {A : Packet10SectorLawTraceAt P hb hx} {m C ρ σ : ℝ}

/-- If the cold scale bound fits the smaller of the coefficient-series and
zero-free radii, the stopped coupling lies in their common native disc. -/
theorem packet8_traced_coupling_in_commonUV_disc_of_coldRadius
    (M : Packet8TracedCovarianceMember A m C ρ σ)
    (c Cuv γseries γvac : ℝ)
    (hγseries : 0 < γseries) (hγvac : 0 < γvac)
    (hYBound : Packet8UVYBoundAt A.trajectory.native c γseries Cuv)
    (hVacuum : Packet8UVVacuumZeroFree A.trajectory.native γvac)
    (hColdRadius : C * P.nativeScale β ⟨(x, y), hx⟩ <
      packet8UVDiscriminant A.trajectory.native * min γseries γvac) :
    Packet8UVYBoundAt A.trajectory.native c γseries Cuv ∧
      Packet8UVVacuumZeroFree A.trajectory.native γvac ∧
      0 < min γseries γvac ∧
      ‖((M.coupling / packet8UVDiscriminant A.trajectory.native : ℝ) : ℂ)‖ <
        min γseries γvac := by
  have hΔ : 0 < packet8UVDiscriminant A.trajectory.native :=
    packet8UVDiscriminant_pos A.trajectory.native
  have hCoupling : |M.coupling| <
      packet8UVDiscriminant A.trajectory.native * min γseries γvac :=
    M.density.coupling_small.trans_lt hColdRadius
  have hQuotient : |M.coupling| / packet8UVDiscriminant A.trajectory.native <
      min γseries γvac := by
    apply (div_lt_iff₀ hΔ).2
    simpa [mul_comm] using hCoupling
  refine ⟨hYBound, hVacuum, lt_min hγseries hγvac, ?_⟩
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hΔ] using hQuotient

/-- Uniform cold decay and a uniform positive discriminant floor place every
traced stopped coupling in its common UV disc above one raised threshold. -/
theorem packet8_traced_coldRadius_eventually_of_uniformScale_and_discriminant
    (F : Family) (hF : Admissible F)
    (P : Packet10SectorLawStoppedProducerInputs F)
    (C B q δ γseries γvac : ℝ)
    (hC : 0 < C) (hq : 0 < q) (hδ : 0 < δ)
    (hγseries : 0 < γseries) (hγvac : 0 < γvac)
    (hscale : ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K,
      P.nativeScale β ξ ≤ coefficientRgMovingScale B q β)
    (hdisc : ∀ (β₀ β : ℝ)
      (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance
        F hF P β₀ hβ hb hx
      δ ≤ packet8UVDiscriminant A.trajectory.native) :
    ∃ β₀ : ℝ, ∀ (β : ℝ)
      (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance
        F hF P β₀ hβ hb hx
      C * P.nativeScale β ⟨(x, y), hx⟩ <
        packet8UVDiscriminant A.trajectory.native * min γseries γvac := by
  have hrate : Tendsto (fun β : ℝ => C * coefficientRgMovingScale B q β)
      atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_atTop hq)).const_mul
      (C * B)
    simpa [coefficientRgMovingScale, Function.comp_def, neg_mul, mul_assoc,
      mul_left_comm, mul_comm] using h
  have htarget : 0 < δ * min γseries γvac :=
    mul_pos hδ (lt_min hγseries hγvac)
  obtain ⟨βscale, hscale⟩ := eventually_atTop.mp hscale
  obtain ⟨βrate, hrate⟩ := eventually_atTop.mp (hrate.eventually_lt_const htarget)
  let β₀ := max βscale βrate
  refine ⟨β₀, ?_⟩
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance
    F hF P β₀ hβ hb hx
  have hβscale : βscale ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβrate : βrate ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  calc
    C * P.nativeScale β ⟨(x, y), hx⟩ ≤
        C * coefficientRgMovingScale B q β :=
      mul_le_mul_of_nonneg_left (hscale β hβscale ⟨(x, y), hx⟩) hC.le
    _ < δ * min γseries γvac := hrate β hβrate
    _ ≤ packet8UVDiscriminant A.trajectory.native * min γseries γvac :=
      mul_le_mul_of_nonneg_right (hdisc β₀ β hβ hb x y hx)
        (le_of_lt (lt_min hγseries hγvac))

/-- The cold-radius estimate upgrades the common-disc inclusion to an
eventual statement on the traced family, with the selected member at each
temperature. -/
theorem packet8_traced_coupling_in_commonUV_disc_eventually
    (F : Family) (hF : Admissible F)
    (P : Packet10SectorLawStoppedProducerInputs F)
    (m C ρ σ c Cuv B q δ γseries γvac : ℝ)
    (hC : 0 < C) (hq : 0 < q) (hδ : 0 < δ)
    (hγseries : 0 < γseries) (hγvac : 0 < γvac)
    (hscale : ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K,
      P.nativeScale β ξ ≤ coefficientRgMovingScale B q β)
    (hdisc : ∀ (β₀ β : ℝ)
      (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance
        F hF P β₀ hβ hb hx
      δ ≤ packet8UVDiscriminant A.trajectory.native)
    (hMember : ∀ (β₀ β : ℝ)
      (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance
        F hF P β₀ hβ hb hx
      Nonempty (Packet8TracedCovarianceMember A m C ρ σ))
    (hYBound : ∀ (β₀ β : ℝ)
      (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance
        F hF P β₀ hβ hb hx
      Packet8UVYBoundAt A.trajectory.native c γseries Cuv)
    (hVacuum : ∀ (β₀ β : ℝ)
      (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance
        F hF P β₀ hβ hb hx
      Packet8UVVacuumZeroFree A.trajectory.native γvac) :
    ∃ β₀ : ℝ, ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
        (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance
        F hF P β₀ hβ hb hx
      ∃ M : Packet8TracedCovarianceMember A m C ρ σ,
        Packet8UVYBoundAt A.trajectory.native c γseries Cuv ∧
        Packet8UVVacuumZeroFree A.trajectory.native γvac ∧
        0 < min γseries γvac ∧
        ‖((M.coupling / packet8UVDiscriminant A.trajectory.native : ℝ) : ℂ)‖ <
          min γseries γvac := by
  obtain ⟨β₀, hCold⟩ :=
    packet8_traced_coldRadius_eventually_of_uniformScale_and_discriminant
      F hF P C B q δ γseries γvac hC hq hδ hγseries hγvac hscale hdisc
  refine ⟨β₀, ?_⟩
  let βsel := (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold
  filter_upwards [eventually_ge_atTop (max βsel β₀)] with β _
  intro hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance
    F hF P β₀ hβ hb hx
  obtain ⟨M⟩ := hMember β₀ β hβ hb x y hx
  have hColdRadius := hCold β hβ hb x y hx
  exact ⟨M, packet8_traced_coupling_in_commonUV_disc_of_coldRadius M c Cuv
    γseries γvac hγseries hγvac (hYBound β₀ β hβ hb x y hx)
    (hVacuum β₀ β hβ hb x y hx) hColdRadius⟩

end TiltedIsing.Impl.RG.Weak51

end
