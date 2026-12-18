-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFullReadout
public import TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Route B scalar readout on the Taylor-localized receiver -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The absolute rows of the supplied Taylor-localized receiving words
bound the variation of the two-source scalar occurrences at each colour. -/
theorem routeB_localizedScalarVariation_of_absoluteRows
    (D : AdaptedInfraredCutoffData) (g κ : ℝ) (receiving : ℕ → SelectedPlaneWords)
    (hκ : 0 ≤ κ) (hRows : absoluteRowsTaylorLocalized D g κ receiving)
    (j : ℕ) (col : Colour) :
    (∑' o : SelectedP180ShapeHistory,
      (selectedP180PlaneOccurrenceTerm D g j (receiving j) col (.inr 1) o).variation univ) ≠ ⊤ := by
  classical
  let h : sector 0 2 := ⟨by simp, le_rfl, Or.inr rfl⟩
  have hAnchor : anchor h = (Sum.inr (1 : Fin 2)) := by simp [anchor]
  have hWeighted := hRows j 0 2 h Fin.elim0 col
  rw [hAnchor] at hWeighted
  rw [ENNReal.tsum_sigma' (fun o : SelectedP180ShapeHistory =>
    (selectedP180PlaneOccurrenceTerm D g j (receiving j) col (.inr 1) o).variation univ)]
  apply ne_top_of_le_ne_top hWeighted.ne
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun H _ => ?_
  let μ := selectedP180PlaneOccurrenceTerm D g j (receiving j) col (.inr 1) ⟨d, H⟩
  change μ.variation univ ≤
    ∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂μ.variation
  calc
    _ = ∫⁻ y, (1 : ℝ≥0∞) ∂μ.variation := by simp
    _ ≤ _ := lintegral_mono fun y =>
      referencePlanar_steinerWeight_one_le κ hκ (((2 : ℝ)^j)⁻¹ • y)

/-- On the supplied localized receiver, its absolute rows and signed
setwise scalar clause give the same-state band readout once the scalar
occurrences are identified with the sampled Item 5 output. -/
theorem routeBFullReadout_of_localizedReceiver_and_occurrenceFourier
    (D : AdaptedInfraredCutoffData) (g κ r : ℝ) (c : Fin 3 → Bool → ℂ) (V : State)
    {K : Packet3.KernelChart} (v : ℂ) (X : Packet3.Item5PrescribedExpansion K)
    (hκ : 0 ≤ κ) (hFinite : ∀ j col, IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation) :
    let R j := receiverWords D g c j (V j)
    let row (j : ℕ) (o : SelectedP180ShapeHistory) (col : Colour) :=
      selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o => row j o col E) (V j 0 2 Fin.elim0 col E)) →
    (∀ j i t (p : Pl), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : Pl := WithLp.toLp 2 ![k.1,k.2]
      HasSum (fun o : SelectedP180ShapeHistory => ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, packet8ForwardPhase q (displacement D x)
          ∂[Bmul; row j o ![i,t]]) (p180Item5Plane v X j i t k)) →
    P180FullReadout D V r (p180Item5Plane v X) := by
  intro R row hRows hStep hFourier
  exact routeBFullReadout_of_setwiseStep_and_occurrenceFourier D g r V R
    (p180Item5Plane v X) hFinite hStep
    (routeB_localizedScalarVariation_of_absoluteRows D g κ R hκ hRows) hFourier

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
