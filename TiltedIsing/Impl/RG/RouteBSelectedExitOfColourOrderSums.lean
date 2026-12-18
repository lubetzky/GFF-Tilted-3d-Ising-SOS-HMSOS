-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedExitFromMarkedWindows
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsOccurrences
import TiltedIsing.Impl.RG.RouteBSelectedPhysicalLogOrderLimits
import TiltedIsing.Impl.RG.RouteBReferenceUVFirstDefectIdentification
import TiltedIsing.Impl.RG.RouteBSelectedColourOrderIdentification
import TiltedIsing.Impl.RG.RouteBSelectedNativeRatioDefect
import TiltedIsing.Impl.RG.RouteBReferenceLocalizedReadout
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The restored two-mark scalar exit from the UV-first logarithmic orders -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The physical logarithmic orders and their UV-first native-ratio defect
give the two-mark scalar exit on the restored receiver under the ordered
colour comparison on that same state. -/
theorem routeB_receiverScalarExit_of_markedWindows_and_colourOrderSums
    (D : AdaptedInfraredCutoffData) (g ρ κ : ℝ) (c : Fin 3 → Bool → ℂ)
    (Y : ℕ → SelectedPlaneWords) (V : State)
    (Z : ℕ → ℝ → ℂ) (U : ℕ → Window → SelectedPlaneWords)
    (A : ℕ → ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (m : ℕ → SelectedP180ScalarOccurrence → ℝ≥0∞) (hκ : 0 ≤ κ) :
    let R j := receiverWords D g c j (V j)
    let row (W : SelectedPlaneWords) j col o := selectedP180PlaneOccurrenceTerm D g j W col (.inr 1) o
    let B j (o : SelectedP180ScalarOccurrence) := row (Y j) j o.1 o.2
    (∀ j, (∑' o, m j o) ≠ ⊤) → (∀ j o, (B j o).variation univ ≤ m j o) →
    (∀ j o, Tendsto (fun L => VectorMeasure.etvDist (A j L o) (B j o)) atTop (𝓝 0)) →
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j col, IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation ∧
      ∀ E, MeasurableSet E → HasSum (fun o : SelectedP180ShapeHistory => row (R j) j col o E)
        (V j 0 2 Fin.elim0 col E)) →
    (∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) → ∀ j (col : Colour),
      let G (x : Pos 0 2) := ∫ z : Plane, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
      let read W (o : SelectedP180ShapeHistory) :=
        ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; row W j col o]
      ∀ n, (∑' o : {o // o.1.r + 1 = n}, read (Y j) o.val) =
        ∑' o : {o // o.1.r + 1 = n}, read (R j) o.val) →
    (∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) →
    (∀ j, RouteBColourWindowCutoff D g j c (U j) (A j) (m j)) →
    (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j) →
    (∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) → ∀ j,
      let J := coupled c a
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
          (𝓝 (gmt20MixedDerivative (gmt20SignedShellScalar (packet7C3Parameters D)
            packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian (g : ℂ)
            (fun k => Z k L) F j L)))) ∧
      ∃ δ C, Packet9SignedShellUniformRatioBall D g J j δ C) →
    ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
      let J := coupled c a
      Packet9PlaneShellLimits D g J ∧
      ∀ j, let μ := V j 0 2 Fin.elim0
        (∀ col, IsFiniteMeasure (μ col).variation) ∧
        packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
          ∑ col : Colour, ∫ᵛ x,
            (∫ z : Plane, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z)
              ∂[ContinuousLinearMap.mul ℝ ℂ; μ col] := by
  intro R row B hMass hB hVar hRows hScalar hOrder hZ hCut hGuard hPrefix
  have hPhysical (j : ℕ) (col : Colour) :
      (∑' o : SelectedP180ShapeHistory, (row (Y j) j col o).variation univ) ≠ ⊤ :=
    ne_top_of_le_ne_top (hMass j) (le_trans (ENNReal.tsum_le_tsum (fun o => hB j ⟨col,o⟩))
      (ENNReal.tsum_comp_le_tsum_of_injective
        (@sigma_mk_injective Colour (fun _ => SelectedP180ShapeHistory) col) (m j)))
  have hTest := routeB_testedRowIdentification_of_colourOrderSums D g ρ c Y V hPhysical
    (routeB_localizedScalarVariation_of_absoluteRows D g κ R hκ hRows)
    (fun j col => (hScalar j col).2) hOrder
  intro a ha J
  let scale : ℂ := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
  let G (col : Colour) (x : Pos 0 2) :=
    ∫ z : Plane, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
  let value (j : ℕ) := scale * ∑ col, ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col]
  have hLimit (j : ℕ) : Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (value j)) := by
    obtain ⟨bound, hBound, hFixed, hPeriodBound, hPeriod⟩ :=
      routeB_physicalLogOrderLimits_of_markedWindows D g j c
        (U j) (A j) (Y j) (m j) (hMass j) (hCut j) (hGuard j) a ha (hB j) (hVar j)
    obtain ⟨hShell, δ, C, hBall⟩ := hPrefix a ha j
    have hDefect := routeB_physicalShell_nativeRatioDefect_viaUVEventually_of_signedPrefix
      D g j J Z (fun l _ => hZ l) hBall hShell
    let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
    have hSum := selectedP180OccurrenceColourReadoutSum
      (fun o col (_ : Plane) => ∫ᵛ x, G col x ∂[Bmul; B j ⟨col,o⟩])
      (fun col _ => ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col])
      (0 : Plane) (hTest a ha j)
    let order (o : SelectedP180ScalarOccurrence) := o.2.1.r + 1
    let planeOrder (n : ℕ) := scale * ∑' o : {o // order o = n},
      ∫ᵛ x, G o.val.1 x ∂[Bmul; B j o.val]
    let read (o : SelectedP180ScalarOccurrence) := ∫ᵛ x, G o.1 x ∂[Bmul; B j o]
    have hGroup : (∑' n, planeOrder n) = value j := by
      calc
        (∑' n, planeOrder n) =
            ∑' n : ℕ, ∑' o : ↥(order ⁻¹' {n}), scale * read o.val := by
          refine tsum_congr fun n => ?_
          let e : ↥(order ⁻¹' {n}) ≃ {o // order o = n} :=
            Equiv.subtypeEquivRight fun o => Set.mem_preimage.trans Set.mem_singleton_iff
          dsimp only [planeOrder]
          rw [← tsum_mul_left, ← e.tsum_eq]
          rfl
        _ = value j := by
          simpa only [read, value, Sigma.eta] using
            ((hSum.mul_left scale).tsum_fiberwise order).tsum_eq
    have hPlane := tendsto_tsum_of_dominated_convergence hBound
      (show ∀ n, Tendsto _ atTop (𝓝 (planeOrder n)) from hPeriod) hPeriodBound
    rw [hGroup] at hPlane
    exact packet9RouteB_nativeScalar_tendsto_of_logOrderLimits_and_uvFirstDefect
      D g j J _ bound hBound (value j) hFixed hDefect hPlane
  have hEq (j : ℕ) : packet9PlaneShell D g J j = value j :=
    (packet9PlaneShell_eq_limUnder D g J j).trans (hLimit j).limUnder_eq
  refine ⟨fun j => ?_, fun j => ⟨fun col => (hScalar j col).1, hEq j⟩⟩
  rw [hEq j]
  exact hLimit j

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
