-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVMeasuredMass
public import TiltedIsing.Impl.RG.AtomicUVScalarPlaneOn
import all TiltedIsing.Impl.RG.AtomicUVScalarPlaneOn
import TiltedIsing.Impl.RG.SharpTwoEdgeWardReferenceBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Compact Fourier products and the unit-determinant ultraviolet chart -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

/-- Returning a pair of supported Fourier profiles to the adapted chart
preserves compact support and continuity of their complex product. -/
theorem packet8UV_chart_profileProduct_compact (D : AdaptedInfraredCutoffData)
    {J : Fin 2 → Bool → Profile} {r : ℝ} (hJ : Packet9FourierSupportedIn r J) (a b : Bool) :
    let P := packet7C3Parameters D
    let φ (p : Momentum) := packet8ProfileFourier (J 0 a) (-(P.chart p)) *
      packet8ProfileFourier (J 1 b) (P.chart p)
    Continuous φ ∧ HasCompactSupport φ := by
  intro P φ
  have hChart : Continuous P.chart := P.chartCLE.continuous
  refine ⟨((profileFourier_continuous _).comp (continuous_neg.comp hChart)).mul
    ((profileFourier_continuous _).comp hChart), ?_⟩
  have hi : Continuous P.chartInv := by unfold GMT20Parameters.chartInv; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact ((profileFourier_compact hJ 1 b).image hi)
  intro p hp
  refine ⟨P.chart p, subset_closure ?_, P.chartInv_chart p⟩
  exact fun hz => hp (by simp [φ, hz])

/-- The product of the two supported probes and the measured multiplier
is integrable in physical momentum. -/
theorem packet8UV_profileProduct_multiplier_integrable {D : AdaptedInfraredCutoffData} {g : ℝ}
    (d : Disc D g) {J : Fin 2 → Bool → Profile} {r : ℝ}
    (hJ : Packet9FourierSupportedIn r J) (a b : Bool) :
    Integrable fun k => packet8ProfileFourier (J 0 a) (-k) *
      packet8ProfileFourier (J 1 b) k * multiplier d a b k := by
  have hc := (multiplier_contDiff_of_moment d (packet8UVYMoment_of_measuredDisc d) a b).continuous
  have hF := ((profileFourier_continuous (J 0 a)).comp continuous_neg).mul
    (profileFourier_continuous (J 1 b))
  exact (hF.mul hc).integrable_of_hasCompactSupport ((profileFourier_compact hJ 1 b).mul_left.mul_right)

/-- The adapted momentum chart preserves Lebesgue integrals because its
determinant is one. -/
theorem packet8UV_chart_integral (D : AdaptedInfraredCutoffData) (f : Momentum → ℂ) :
    (∫ p, f ((packet7C3Parameters D).chart p)) = ∫ k, f k := by
  let P := packet7C3Parameters D
  let e := P.chartCLE
  have he : MeasurePreserving e volume volume := by
    refine ⟨e.continuous.measurable, ?_⟩
    have hd : LinearMap.det (e : Momentum →ₗ[ℝ] Momentum) = 1 := P.chartCLE_det
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Momentum)
      (show LinearMap.det (e : Momentum →ₗ[ℝ] Momentum) ≠ 0 by rw [hd]; norm_num)
    rw [hd, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  exact he.integral_comp e.toHomeomorph.measurableEmbedding f

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
