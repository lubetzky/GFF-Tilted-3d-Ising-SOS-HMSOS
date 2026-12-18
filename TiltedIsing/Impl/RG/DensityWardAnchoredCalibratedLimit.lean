-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredSampledLimit
public import TiltedIsing.Impl.RG.DensityWardSingleMarkExpansion
import TiltedIsing.Impl.RG.DensityWardSelectedAnchoredShellLimit

/-! # Calibrated pointwise limit of the selected anchored Ward shell -/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The signed transfer expansion gives the two calibration factors
at the opposite singleton transfers used by the moving columns. -/
theorem wardCalibratedSingletonShell_eq_scaled_of_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) (d₀ : ℝ) (hd₀ : 0 < d₀) :
    ∃ δ > (0 : ℝ), ∀ D : AdaptedInfraredCutoffData,
      packet7InitialRadius D / 2 ∈ K → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ Metric.ball (0 : ℂ) δ,
        ∀ (w : ℤˣ) (j : ℕ) (n : ℤ × ℤ),
          let a (m k : ℤ × ℤ) := if k = m then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
          packet7C3WardTestedShellScalar D g L w w (a (-n)) (a n) j =
            (((packet7C3Parameters D).Z : ℂ)⁻¹)^2 *
              packet7C3WardTestedShellScalar D g L w w (Pi.single (-n) 1) (Pi.single n 1) j := by
  classical
  obtain ⟨δ, hδ, hExpansion⟩ := wardTestedShellScalar_eq_sum_singleTransfers_on_compact K hK hpos d₀ hd₀
  refine ⟨δ, hδ, fun D hWidth hDisc => ?_⟩
  filter_upwards [hExpansion D hWidth hDisc] with L hExpand
  intro g hg w j n a
  let S : Finset (ℤ × ℤ) := {-n,n}
  have hSupport {m : ℤ × ℤ} (hm : m ∈ S) (p : ℤ × ℤ) (hp : p ∉ S) : a m p = 0 := by
    have hpm : p ≠ m := fun h => hp (h.symm ▸ hm)
    exact ite_eq_right hpm
  have hLeft : -n ∈ S := Finset.mem_insert_self ..
  have hRight : n ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self n)
  rw [hExpand g hg w w (a (-n)) (a n) S (hSupport hLeft) (hSupport hRight) j,
    Finset.sum_eq_single (-n), Finset.sum_eq_single n]
  · simp only [a, ite_true, pow_two]
  · intro q _ hq
    simp [a, hq]
  · exact fun h => (h hRight).elim
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro q _
    simp [a, hp]
  · exact fun h => (h hLeft).elim

/-- The finite scalar used in the moving-column identity has the
anchored tested profile as its pointwise limit, with the conversion
factors for two calibrated slots and Lebesgue Fourier measure. -/
theorem selectedWardAnchoredShell_calibratedSampledLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ i,
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D / 2
      let a (m k : ℤ × ℤ) := if k = m then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
      ∀ g ∈ ball (0 : ℂ) d, ∀ (w : ℤˣ) (j : ℕ)
        (U : ℝ → VectorMeasure (Pos 0 2) ℂ) (V : VectorMeasure (Pos 0 2) ℂ)
        [∀ L, IsFiniteMeasure (U L).variation] [IsFiniteMeasure V.variation],
        Tendsto (fun L => (U L).etvDist V) atTop (𝓝 0) →
        (∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
          let q := packet7C3WardPeriodicMode (t * L) n
          ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar D g L w w (Pi.single (-n) 1) (Pi.single n 1) j =
            p8IndexedFourierChildReadout (U L) (Sum.elim Fin.elim0 fun l => if l = 0 then -q else q)) →
        ∀ p : ℝ × ℝ,
          Tendsto (fun L : ℝ =>
            let n := packet8RoundedTransfer L p
            ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar D g L w w (a (-n)) (a n) j) atTop
            (𝓝 ((((packet7C3Parameters D).Z : ℂ)⁻¹)^2 *
              (((4 * Real.pi^2 : ℝ) : ℂ) * packet8AnchoredWardShellProfile t V p))) := by
  let lo := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := by unfold lo; positivity [s.property, P.hb]
  obtain ⟨d, hd, hScale⟩ := wardCalibratedSingletonShell_eq_scaled_of_compact
    (Icc lo (1/2)) isCompact_Icc (fun _ h => hlo.trans_le h.1) (s.val^2) (sq_pos_of_pos s.property)
  refine ⟨d, hd, ?_⟩
  intro i D t a g hg w j U V hU hV hVolume hRead p
  have hDisc : s.val^2 ≤ (packet7C3Parameters D).discriminant := by
    rw [← (packet7C3Parameters D).sqrtDisc_sq]
    exact pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) _
  have hLimit := wardAnchoredShell_sampledVolumeLimit D g w j p U V hVolume hRead
  refine (hLimit.const_mul ((((packet7C3Parameters D).Z : ℂ)⁻¹)^2)).congr' ?_
  filter_upwards [hScale D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 hDisc] with L hL
  dsimp only
  rw [hL g hg w j (packet8RoundedTransfer L p)]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
