-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedActivity
import all TiltedIsing.Impl.RG.RouteBReferenceFirstPlaneSuccessor
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.C3WardUVKineticVolume

/-! # The separate pinned seed cap for the localized Route B induction -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The pinned ordinary seed has a linear coupling cap at any positive
field price, before the first Taylor trim. The spatial exponent can be
reduced to the exponent chosen for the successor bound. -/
theorem packet9RouteBReferencePreparedSeed_ordinary_le_on_selected
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ A : ℝ, 0 < A → ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ : ℝ),
        ‖g‖ < r → 0 ≤ κ → κ ≤ κ₀ →
        let D := packet7C3SelectedChart P i
        ∀ (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) (M : ℕ),
          V.PinnedViaUV D →
          (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
            boundedSourceInputActivity M κ A 1 0
              (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)) ⟨f,0,z⟩) ≤
            ENNReal.ofReal (C * ‖g‖) := by
  let K := Set.Icc (s.val / (4 * (1 + b * s.val))) (1/2)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Set.Ioi 0 := fun _ h =>
    (div_pos s.property (by positivity [P.hb.le, s.property])).trans_le h.1
  let d := s.val^2
  have hd : 0 < d := pow_pos s.property _
  obtain ⟨rZ,CZ,hrZ,hCZ,hKinetic⟩ :=
    packet7C3WardUVRestart_kinetic_tendsto_on_compact K hK hpos d hd
  obtain ⟨κ₀,hκ₀,hSeed⟩ := packet9RouteBReferencePreparedSeed_ordinary_le_of_pinnedUV K hK hpos
  refine ⟨κ₀,hκ₀,?_⟩
  intro A hA
  obtain ⟨γ,hγ,C,hC,hSeed⟩ := hSeed A hA
  refine ⟨min rZ (d*γ), C/d + 8*A^2*CZ, lt_min hrZ (mul_pos hd hγ), by positivity, ?_⟩
  intro i g κ hg _ hκ D c V hfin M hPin
  have hw : packet7InitialRadius D / 2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hdisc : d ≤ (packet7C3Parameters D).discriminant :=
    packet7W4_selectedChart_discriminant_ge P i
  have hu : ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ ‖g‖ / d := by
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg
      (packet7C3Parameters D).discriminant_pos'.le]
    exact div_le_div_of_nonneg_left (norm_nonneg g) hd hdisc
  have hγ' : ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ :=
    hu.trans (le_of_lt ((div_lt_iff₀ hd).2 ((hg.trans_le (min_le_right ..)).trans_eq (mul_comm _ _))))
  have hgZ : (g : ℂ) ∈ Metric.ball 0 rZ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]
    exact hg.trans_le (min_le_left ..)
  obtain ⟨J,_,_,hJ⟩ := hKinetic D hw hdisc
  have hz : ‖nativeStepRatio D g 0‖ ≤ CZ * ‖g‖ ∧ ‖nativeStepRatio D g 0‖ ≤ 1/2 := by
    rw [nativeStepRatio_zero_eq]
    simpa [packet7C3SelectedNativeRatios, gmt20NativePotential] using (hJ (g : ℂ) hgZ).2
  refine (ENNReal.tsum_le_tsum fun f =>
    packet9_seedSlice_mono_decay _ M f 0 A κ κ₀ hκ).trans ((hSeed D hw g c V hfin M hPin hγ' hz.2).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C * (‖g‖ / d) + 8*A^2*(CZ*‖g‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hu hC.le) (mul_le_mul_of_nonneg_left hz.1 (by positivity))
    _ = _ := by ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
