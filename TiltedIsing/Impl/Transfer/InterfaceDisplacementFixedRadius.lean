-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementTails

/-! # Passage to the limit at a fixed integer displacement radius

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. Convergence of every atom of the three heights at
the origin is sufficient. The three-height observation has a countable
carrier, so convergence on its atoms controls the whole tail event.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The three common-lift heights at the physical origin, ordered `S,H,φ`. -/
noncomputable def interfaceOriginHeights (h : InterfacePhysicalHistory) : ℤ × ℤ × ℤ :=
  (interfacePhysicalHistoryHeight 0 h 0, interfacePhysicalHistoryHeight 1 h 0,
    interfacePhysicalHistoryHeight 2 h 0)

theorem measurable_interfaceOriginHeights : Measurable interfaceOriginHeights := by
  have hf (j : Fin 3) : Measurable (fun h : InterfacePhysicalHistory =>
      interfacePhysicalHistoryHeight j h 0) :=
    (measurable_pi_apply 0).comp (measurable_interfacePhysicalHistoryHeight j)
  exact (hf 0).prodMk ((hf 1).prodMk (hf 2))

/-- The fixed-radius tail of the decoded physical history follows from
convergence of the integer height atoms and the finite-volume bound. -/
theorem interfacePhysicalDisplacementTail_limit_of_heightAtoms
    (Q : ℕ+ → ProbabilityMeasure InterfacePhysicalHistory)
    (μ : ProbabilityMeasure InterfacePhysicalHistory)
    (hloc : ∀ t : ℤ × ℤ × ℤ,
      Tendsto (fun n => (Q n : Measure InterfacePhysicalHistory)
        (interfaceOriginHeights ⁻¹' {t})) atTop
        (𝓝 ((μ : Measure InterfacePhysicalHistory) (interfaceOriginHeights ⁻¹' {t}))))
    (β C c η : ℝ) (hη : 0 < η)
    (hfinite : ∀ᶠ n : ℕ+ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ η * (n : ℕ) →
      (Q n : Measure InterfacePhysicalHistory) (interfacePhysicalDisplacementEvent r) ≤
        ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r))
    (r : ℕ) (hr : 1 ≤ r) :
    (μ : Measure InterfacePhysicalHistory) (interfacePhysicalDisplacementEvent r) ≤
      ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r) := by
  let H := interfaceOriginHeights
  let ν (n : ℕ+) : Measure (ℤ × ℤ × ℤ) := (Q n : Measure InterfacePhysicalHistory).map H
  let ν₀ : Measure (ℤ × ℤ × ℤ) := (μ : Measure InterfacePhysicalHistory).map H
  have hν (n : ℕ+) : IsProbabilityMeasure (ν n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_interfaceOriginHeights.aemeasurable).2
      inferInstance
  letI : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff measurable_interfaceOriginHeights.aemeasurable).2
      inferInstance
  have hatom : ∀ t : ℤ × ℤ × ℤ,
      Tendsto (fun k : ℕ => ν k.succPNat {t}) atTop (𝓝 (ν₀ {t})) := by
    intro t
    simpa only [ν, ν₀, H, Function.comp_def,
      Measure.map_apply measurable_interfaceOriginHeights (measurableSet_singleton t)]
      using (hloc t).comp interfaceTendsto_succPNat
  have hTV := jointLimitTV_tendsto_of_atoms (fun k : ℕ => ν k.succPNat) ν₀ hatom
  let E : Set (ℤ × ℤ × ℤ) := {t | r ≤ (t.2.1 - t.2.2).natAbs + (t.1 - t.2.1).natAbs}
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have hreal : Tendsto (fun n : ℕ+ => (ν n).real E) atTop (𝓝 (ν₀.real E)) := by
    apply tendsto_pnat_of_succPNat
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hTV
    rw [Real.dist_eq]
    exact abs_measureReal_sub_le_jointLimitTV _ _ E hE
  have hconv : Tendsto (fun n : ℕ+ => ν n E) atTop (𝓝 (ν₀ E)) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa only [Function.comp_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ht
  have hmap (ρ : Measure InterfacePhysicalHistory) :
      (ρ.map H) E = ρ (interfacePhysicalDisplacementEvent r) := by
    rw [Measure.map_apply measurable_interfaceOriginHeights hE]
    rfl
  rw [show (μ : Measure InterfacePhysicalHistory) (interfacePhysicalDisplacementEvent r) = ν₀ E
    from (hmap μ).symm]
  apply le_of_tendsto hconv
  filter_upwards [hfinite, eventually_ge_atTop (Nat.succPNat ⌈(r : ℝ) / η⌉₊)] with n hn hN
  have hn' : ⌈(r : ℝ) / η⌉₊ ≤ (n : ℕ) := by
    change (Nat.succPNat ⌈(r : ℝ) / η⌉₊ : ℕ) ≤ (n : ℕ) at hN
    rw [Nat.succPNat_coe] at hN
    omega
  have hscale : (r : ℝ) ≤ η * (n : ℕ) := by
    have hcast : (⌈(r : ℝ) / η⌉₊ : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hn'
    have h := (Nat.le_ceil ((r : ℝ) / η)).trans hcast
    simpa only [mul_comm] using (div_le_iff₀ hη).mp h
  change ((Q n : Measure InterfacePhysicalHistory).map H) E ≤ _
  rw [hmap]
  exact hn r hr hscale

/-! ## Statement

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The conditional helper
`interfacePhysicalDisplacementTail_limit_of_heightAtoms` takes local
convergence of the three integer height observations and the
finite-volume displacement inequality for positive integer radii up
to `η n`. For every fixed positive integer radius, it gives the same
inequality for the limiting physical law. Its proof uses the actual
height and displacement observations on the history carrier.
-/

end TiltedIsing.Impl.Transfer
end
