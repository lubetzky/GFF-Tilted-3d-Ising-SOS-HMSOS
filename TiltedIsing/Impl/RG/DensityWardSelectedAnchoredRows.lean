-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSelectedAnchoredOrderLimit
public import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
import TiltedIsing.Impl.RG.DensityWardSelectedAnchoredJoinedOrders
import TiltedIsing.Impl.RG.DensityWardAnchoredSeparateSelected
import TiltedIsing.Impl.RG.DensityWardSampledSingletonMass
import TiltedIsing.Impl.RG.ReferencePlanarEndpointSupport
import TiltedIsing.Impl.Reference.C3NativeRun

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The separate and joined graph tables give finite signed anchor measures
on one selected coupling disc, with the unit singleton read at every transfer. -/
theorem selectedWardAnchoredRows_of_retainedCaps
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hR0 : s.val ≤
      (packet7C3SelectedR0WithIncrementRate_of_proposition10 support hsupport hPrinted).choose_spec.2.choose)
    (hVac : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P)) :
    let I := W.weights × DressedSourceParameter s.val b
    let D := packet7C3SelectedChart P
    ∃ d > 0,
      ∃ (μ : I → ℤˣ → ℂ → ℕ → ℝ → VectorMeasure (Pos 0 2) ℂ)
        (ν : I → ℤˣ → ℂ → ℕ → VectorMeasure (Pos 0 2) ℂ),
      (∀ i w g j L, IsFiniteMeasure (μ i w g j L).variation) ∧
      (∀ i w g j, IsFiniteMeasure (ν i w g j).variation) ∧
      ∀ i w g, g ∈ ball (0 : ℂ) d → ∀ j,
        Tendsto (fun L => (μ i w g j L).etvDist (ν i w g j)) atTop (𝓝 0) ∧
        ∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
          let p := packet7C3WardPeriodicMode (packet7InitialRadius (D i) / 2 * L) n
          ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar (D i) g L w w
            (Pi.single (-n) 1) (Pi.single n 1) j =
            p8IndexedFourierChildReadout (μ i w g j L)
              (Sum.elim Fin.elim0 fun l => if l = 0 then -p else p) := by
  classical
  intro I D
  obtain ⟨dRatio, hdRatio, hRatio⟩ :=
    (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose_spec.2 P hVac
  obtain ⟨dS, hdS, hS⟩ := selectedWardSeparateAnchoredOrders_of_centered_and_sampledSeeds
    P hsupport hPrinted hVac hRate dRatio hdRatio
    (fun i g hg => (hRatio i).1 g (mem_ball_zero_iff.mpr hg))
  obtain ⟨dJ, hdJ, hJ⟩ := selectedWardAnchoredJoinedOrders_of_retainedCaps
    P hsupport hPrinted hR0 hVac hRate
  obtain ⟨dA, hdA, hA⟩ := selectedWardAnchoredRows_of_separateAndJoinedOrders
    support hsupport hPrinted P hs
  obtain ⟨dM, hdM, hM⟩ := selectedWardSampledSingletons_even_and_translate P
  let d := min dS (min dJ (min dA dM))
  have hSub (e : ℝ) (he : d ≤ e) : ball (0 : ℂ) d ⊆ ball 0 e := ball_subset_ball he
  have rows (i : I) (w : ℤˣ) (g : ℂ) (j : ℕ) :
      ∃ (μ : ℝ → VectorMeasure (Pos 0 2) ℂ) (ν : VectorMeasure (Pos 0 2) ℂ),
        (∀ L, IsFiniteMeasure (μ L).variation) ∧ IsFiniteMeasure ν.variation ∧
        (g ∈ ball (0 : ℂ) d →
          Tendsto (fun L => (μ L).etvDist ν) atTop (𝓝 0) ∧
          ∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
            let p := packet7C3WardPeriodicMode (packet7InitialRadius (D i) / 2 * L) n
            ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar (D i) g L w w
              (Pi.single (-n) 1) (Pi.single n 1) j =
              p8IndexedFourierChildReadout (μ L)
                (Sum.elim Fin.elim0 fun l => if l = 0 then -p else p)) := by
    by_cases hg : g ∈ ball (0 : ℂ) d
    · obtain ⟨U, u, A, hTotA, hBoundsU, hLimU, hReadU⟩ :=
        hS i g (hSub dS (by dsimp [d]; simp) hg) w j
      obtain ⟨J, v, B, hTotB, hBoundsJ, hLimJ, hReadJ⟩ :=
        hJ i g (hSub dJ (by dsimp [d]; simp) hg) w j
      have hBounds : ∀ᶠ L : ℝ in atTop, ∀ r, (U L r).variation univ ≤ A r ∧
          (J L r).variation univ ≤ B r :=
        hBoundsJ.mono fun L hL r => ⟨hBoundsU L r, hL r⟩
      have hMark := hM i g (hSub dM (by dsimp [d]; simp) hg) w
      have ha (n : ℤ × ℤ) :
          (fun k => if k = n then ((packet7C3Parameters (packet7C3SelectedChart P i)).Z : ℂ)⁻¹ else 0) =
            Pi.single n (1 : ℂ) := by
        funext k
        simp [Pi.single_apply, packet7C3_bareField_eq_one]
      obtain ⟨hν, μ, hμ, hLim, hRead⟩ :=
        hA i g (hSub dA (by dsimp [d]; simp) hg) w j U J u v A B
          hTotA hTotB hBounds hLimU hLimJ (by
            filter_upwards [hReadU, hReadJ, hMark] with L hU hJ hM n
            have hLeft := (hM j (-n)).2.1
            have hRight := (hM j n).2.1
            have hSwap := (hM j n).1
            simp only [neg_neg, ha] at hLeft hRight hSwap hU
            rw [hSwap] at hRight
            exact ⟨hLeft, hRight, (hJ n).1, fun r => ⟨hU n r, (hJ n).2 r⟩⟩)
      exact ⟨μ, _, hμ, referencePlanar_endpointSeries_finite _ hν, fun _ => ⟨hLim, hRead⟩⟩
    · have hZero : IsFiniteMeasure (0 : VectorMeasure (Pos 0 2) ℂ).variation := ⟨by simp⟩
      exact ⟨0, 0, fun _ => hZero, hZero, fun h => (hg h).elim⟩
  choose μ ν hμ hν hRows using rows
  exact ⟨d, lt_min hdS (lt_min hdJ (lt_min hdA hdM)), μ, ν, hμ, hν,
    fun i w g hg j => hRows i w g j hg⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
