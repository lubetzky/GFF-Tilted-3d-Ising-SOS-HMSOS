-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRemainder
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Rows

/-! # Uniform short-chart errors on bounded-shape tori

The period bound of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] survives the reflection used by
the torus first-step mode basis. The resulting comparison is uniform in
the twist and on every fixed bounded set of lattice displacements.
-/

public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge

/-- Passing to the actual mode lattice preserves the Euclidean systole. -/
theorem torusFirstStep_modeSystole_momentumNorm {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
    (T.scale : ℝ) / (6 * F.shapeConstant) ≤ momentumNorm (γ.val.1, γ.val.2) := by
  let R := torusFirstStepModeCoordinates
  have hm : γ.val ∈ (rgPeriodLattice T.basis).map R.toAddMonoidHom := γ.property
  obtain ⟨p, hp, he⟩ := AddSubgroup.mem_map.mp hm
  have hp0 : p ≠ 0 := by
    intro h
    apply hγ
    apply Subtype.ext
    simpa [h] using he.symm
  have hl := torusFirstStep_systole_momentumNorm F hT p hp hp0
  rw [← he]
  simpa [R, torusFirstStepModeCoordinates, momentumNorm] using hl

/-- The moving row comparison on bounded charts is uniform in orientation
twists along any cofinal sequence of admissible tori. -/
theorem torusFirstStep_movingGrid_uniformOnBall_of_latticeFourier
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {ι : Type*} {l : Filter ι} (T : ι → RGTorusShape) (hT : ∀ i, T i ∈ F.tori)
    (hscale : Tendsto (fun i => ((T i).scale : ℝ)) l atTop)
    (f : HexCoord → ℂ) (m : ℝ × ℝ → ℂ)
    (hfourier : ∀ p : ℝ × ℝ, |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi →
      (∑' z : HexCoord, f z *
        Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = m p)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hf : Summable (fun z => firstIntegrationSpatialWeight a z * ‖f z‖))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ (y : Fin 3 → ℂ) (x : HexCoord), momentumNorm (x.1, x.2) ≤ B →
      let Γ := torusFirstStepModePeriodLattice (T i)
      let N := Fintype.card (HexCoord ⧸ rgPeriodLattice (T i).basis)
      let τ := torusFirstStepOrientationCharacter y
      ‖τ x * ((N : ℂ)⁻¹ * ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
        m (torusFirstStepActualModeMomentum y η) * η (-(x : HexCoord ⧸ Γ))) - f x‖ < ε := by
  have hdecay : Tendsto (fun L : ℝ =>
      Real.exp (-a * Real.sqrt L) * firstStepPlanarWeightedNorm a f) atTop (𝓝 0) := by
    have harg : Tendsto (fun L : ℝ => -a * Real.sqrt L) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Real.tendsto_sqrt_atTop
    simpa using (Real.tendsto_exp_atBot.comp harg).mul_const (firstStepPlanarWeightedNorm a f)
  obtain ⟨L, hL, heps⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hdecay.eventually_lt_const hε)).exists
  have hs := tendsto_atTop.mp hscale ((B + L) * (6 * F.shapeConstant))
  filter_upwards [hs] with i hi y x hx
  have hperiod (γ : torusFirstStepModePeriodLattice (T i)) (hγ : γ ≠ 0) :
      B + L ≤ momentumNorm (γ.val.1, γ.val.2) :=
    ((le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 6) F.shapeConstant_pos)).2 hi).trans
      (torusFirstStep_modeSystole_momentumNorm F (hT i) γ hγ)
  exact (torusFirstStep_movingGrid_sub_planar_le_of_latticeFourier f m hfourier
    ha hB hL hf hperiod y x hx).trans_lt heps

end TiltedIsing.Impl.RG
