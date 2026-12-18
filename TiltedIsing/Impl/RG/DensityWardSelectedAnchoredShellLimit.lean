-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredShellRead
public import TiltedIsing.Impl.RG.DensityWardSingleMarkExpansion
import TiltedIsing.Impl.Reference.C3WardCompactProfiles
import TiltedIsing.Impl.RG.DensityWardSingletonVolumeTranslation

public section

open Filter Finset MeasureTheory Metric Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Finite-period transfer conservation and the signed singleton read
supply the shell volume limit used in both tested Ward clauses. The row
on the plane is the same row as in the anchored Fourier profile. -/
theorem packet8_shortLagShellLimit_of_singletonRead
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (d₀ : ℝ) (hd₀ : 0 < d₀) :
    ∃ δ > (0 : ℝ), ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ K → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (g : ℂ), g ∈ ball 0 δ → ∀ (w : ℤˣ) (j : ℕ)
        (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
      ∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), HasCompactSupport J₁ → HasCompactSupport J₂ →
        (∀ p, J₁ (-p) * J₂ p = (φ p : ℂ)) →
      ∀ (μ : ℝ → VectorMeasure (Pos 0 2) ℂ) (ν : VectorMeasure (Pos 0 2) ℂ)
        [∀ L, IsFiniteMeasure (μ L).variation] [IsFiniteMeasure ν.variation],
        Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0) →
      let P := packet7C3Parameters D
      let c := packet7InitialRadius D
      let s := c / 2
      let a₁ L := packet7C3WardPeriodizedFourier D L (J₁ ∘ P.chartInv)
      let a₂ L := packet7C3WardPeriodizedFourier D L (J₂ ∘ P.chartInv)
      let Z L (p q : ℤ × ℤ) :=
        (packet7C3WardAbsorbedWeight D g L j
          (packet7C3WardAbsorbedMarks D g L w w (Pi.single p 1) (Pi.single q 1) j)).mixedLog
      (∀ᶠ L : ℝ in atTop, ∀ p q (x : ℝ × ℝ),
        nativeOrdinaryTranslate c L (s*L) x (Z L p q) =
          (finiteWindowTransferCharacter (s*L) x p *
            finiteWindowTransferCharacter (s*L) x q) • Z L p q) →
      (∀ᶠ L : ℝ in atTop, ∀ q, φ (packet7C3WardPeriodicMode L q) ≠ 0 →
        ((L : ℂ)^2)⁻¹ * scalarPart (Z L (-q) q) =
          p8IndexedFourierChildReadout (μ L) (Sum.elim Fin.elim0 fun l =>
            let p := packet7C3WardPeriodicMode (s*L) q
            if l = 0 then -p else p)) →
      Integrable (fun p => φ p • packet8AnchoredWardShellProfile s ν p) ∧
      Tendsto (fun L => packet7C3WardTestedShellScalar D g L w w (a₁ L) (a₂ L) j)
        atTop (𝓝 (∫ p, φ p • packet8AnchoredWardShellProfile s ν p)) := by
  obtain ⟨δ, hδ, hExpand⟩ :=
    wardTestedShellScalar_eq_sum_singleTransfers_on_compact K hK hpos d₀ hd₀
  refine ⟨δ, hδ, ?_⟩
  intro D hWidth hDisc g hg w j φ hCont hCompact J₁ J₂ hJ₁ hJ₂ hφ μ ν hμ hν hVariation
    P c s a₁ a₂ Z hChar hRead
  have hInv : P.chartCLE.symm = P.chartInv := by
    funext p
    apply P.chartCLE.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, chartCLE_apply, chart_chartInv]
  have hProfile (J : (ℝ × ℝ) → ℂ) (hJ : HasCompactSupport J) :
      HasCompactSupport (J ∘ P.chartInv) := by
    rw [← hInv]
    exact hJ.comp_homeomorph P.chartCLE.symm.toHomeomorph
  apply packet8_shortLagShellLimit_of_anchoredScalar D g w j φ hCont hCompact
    (J₁ ∘ P.chartInv) (J₂ ∘ P.chartInv) μ ν hVariation
  filter_upwards [hExpand D hWidth hDisc, hChar, hRead, eventually_gt_atTop (0 : ℝ)]
    with L hExpandL hCharL hReadL hL
  obtain ⟨S₁, hS₁⟩ := packet7C3WardPeriodizedFourier_finite_of_hasCompactSupport
    D L hL (J₁ ∘ P.chartInv) (hProfile J₁ hJ₁)
  obtain ⟨S₂, hS₂⟩ := packet7C3WardPeriodizedFourier_finite_of_hasCompactSupport
    D L hL (J₂ ∘ P.chartInv) (hProfile J₂ hJ₂)
  let S := S₁ ∪ S₂
  have h₁ p (hp : p ∉ S) : a₁ L p = 0 := hS₁ p fun h => hp (mem_union_left _ h)
  have h₂ p (hp : p ∉ S) : a₂ L p = 0 := hS₂ p fun h => hp (mem_union_right _ h)
  have hSum := wardTestedShellScalar_eq_oppositeTransferSum_of_character_read
    D g hL w w j (a₁ L) (a₂ L) S h₂ (fun p _ q _ => hCharL p q)
    (hExpandL g hg w w (a₁ L) (a₂ L) S h₁ h₂ j)
  apply wardTestedShellScalar_eq_anchoredPeriodicPair_of_singletonRead
    D g hL w j J₁ J₂ φ hCompact hφ (μ L) S h₁ hSum
  intro q hq
  simpa only [neg_neg, packet7C3WardTestedShellScalar, Z] using hReadL q hq

/-- On the selected chart the cutoff-limit Ward marks already have the
translation characters needed for the anchored shell comparison. The
remaining read is the signed singleton scalar of the same finite row. -/
theorem packet8_selectedShortLagShellLimit_of_singletonRead
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let a := c / 2
      ∀ g ∈ ball (0 : ℂ) δ, ∀ (w : ℤˣ) (j : ℕ)
        (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
      ∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), HasCompactSupport J₁ → HasCompactSupport J₂ →
        (∀ p, J₁ (-p) * J₂ p = (φ p : ℂ)) →
      ∀ (μ : ℝ → VectorMeasure (Pos 0 2) ℂ) (ν : VectorMeasure (Pos 0 2) ℂ)
        [∀ L, IsFiniteMeasure (μ L).variation] [IsFiniteMeasure ν.variation],
        Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0) →
      (∀ᶠ L : ℝ in atTop, ∀ q, φ (packet7C3WardPeriodicMode L q) ≠ 0 →
        ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar D g L w w
          (Pi.single (-q) 1) (Pi.single q 1) j =
          p8IndexedFourierChildReadout (μ L) (Sum.elim Fin.elim0 fun l =>
            let p := packet7C3WardPeriodicMode (a*L) q
            if l = 0 then -p else p)) →
      Integrable (fun p => φ p • packet8AnchoredWardShellProfile a ν p) ∧
      Tendsto (fun L => packet7C3WardTestedShellScalar D g L w w
        (packet7C3WardPeriodizedFourier D L (J₁ ∘ (packet7C3Parameters D).chartInv))
        (packet7C3WardPeriodizedFourier D L (J₂ ∘ (packet7C3Parameters D).chartInv)) j)
        atTop (𝓝 (∫ p, φ p • packet8AnchoredWardShellProfile a ν p)) := by
  let lo := s.val / (4 * (1 + b * s.val))
  let K := Icc lo (1/2)
  have hlo : 0 < lo := by
    unfold lo
    positivity [s.property, P.hb]
  have hK : K ⊆ Ioi 0 := fun _ hz => hlo.trans_le hz.1
  obtain ⟨d, hd, hShell⟩ := packet8_shortLagShellLimit_of_singletonRead K isCompact_Icc hK
    (s.val^2) (sq_pos_of_pos s.property)
  obtain ⟨e, he, hChar⟩ := selectedWardAbsorbedSingleton_translate P
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro i D c a g hg w j φ hφ hCompact J₁ J₂ hJ₁ hJ₂ hPair μ ν hμ hν hVariation hRead
  have hDisc : s.val^2 ≤ (packet7C3Parameters D).discriminant := by
    rw [← (packet7C3Parameters D).sqrtDisc_sq]
    exact pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) _
  have hChar' := (hChar i).mono fun L hL p q x =>
    hL g (ball_subset_ball (min_le_right ..) hg) w w p q j x
  exact hShell D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 hDisc
    g (ball_subset_ball (min_le_left ..) hg) w j φ hφ hCompact J₁ J₂ hJ₁ hJ₂ hPair μ ν
    hVariation hChar' hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
