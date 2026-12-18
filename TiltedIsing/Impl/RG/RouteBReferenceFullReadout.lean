-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceiverScalar
import all TiltedIsing.Impl.RG.RouteBReferencePlaneExit

/-! # The same-state Fourier readout of the plane occurrence sum -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The ordered two-source Fourier readout of the pushed measure, expressed
on the same compact-width positions as the scalar occurrences. -/
theorem routeB_pairPush_read_eq_displacement (D : AdaptedInfraredCutoffData)
    (μ : VM 0 2) [IsFiniteMeasure μ.variation] (q : Pl) :
    p180Read id (p180PairPush D μ) q =
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, packet8ForwardPhase q (displacement D x) ∂[Bmul; μ] := by
  let f := packet8ForwardPhase q
  have hf : Measurable f := (continuous_forwardPhase q).measurable
  have := isFiniteMeasure_map_displacement_variation D μ
  have hPull : μ.Integrable (f ∘ displacement D) :=
    Integrable.of_bound (C := 1) (hf.comp (measurable_displacement D)).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_forwardPhase q (displacement D x)).le)
  have hPush : (μ.map (displacement D)).Integrable f :=
    Integrable.of_bound (C := 1) hf.aestronglyMeasurable
      (ae_of_all _ fun y => (norm_forwardPhase q y).le)
  change 2 * (∫ᵛ y, f y ∂[Bmul; p180PairPush D μ]) = _
  rw [p180PairPush, vectorIntegral_smul_complexMeasure _ _ _ hf hPush,
    VectorMeasure.integral_map (B := Bmul) (measurable_displacement D)
      hf.aestronglyMeasurable hPull]
  ring

/-- The signed scalar occurrence Fourier sum yields the full band readout
on the same receiver state, provided the occurrence Fourier values have
been identified with the target multiplier. -/
theorem routeBFullReadout_of_setwiseStep_and_occurrenceFourier
    (D : AdaptedInfraredCutoffData) (g r : ℝ) (V : State)
    (receiving : ℕ → SelectedPlaneWords)
    (U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (hFinite : ∀ j col, IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation) :
    let row (j : ℕ) (o : SelectedP180ShapeHistory) (col : Colour) :=
      selectedP180PlaneOccurrenceTerm D g j (receiving j) col (.inr 1) o
    (∀ j E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o => row j o col E) (V j 0 2 Fin.elim0 col E)) →
    (∀ j col, (∑' o, (row j o col).variation univ) ≠ ⊤) →
    (∀ j i t (p : Pl), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : Pl := WithLp.toLp 2 ![k.1,k.2]
      HasSum (fun o : SelectedP180ShapeHistory => ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, packet8ForwardPhase q (displacement D x)
          ∂[Bmul; row j o ![i,t]]) (U j i t k)) →
    P180FullReadout D V r U := by
  intro row hStep hMass hFourier j i t p hp
  let k := packet8Refl p
  let q : Pl := WithLp.toLp 2 ![k.1,k.2]
  letI : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  letI := hFinite j ![i,t]
  let F (x : Pos 0 2) := packet8ForwardPhase q (displacement D x)
  have hF : Measurable F := (continuous_forwardPhase q).measurable.comp (measurable_displacement D)
  have hs := routeB_hasSum_integral_of_setwise
    (fun o => row j o ![i,t]) (V j 0 2 Fin.elim0 ![i,t])
    (hMass j ![i,t]) (fun E hE => hStep j E hE ![i,t]) F hF
    (fun x => (norm_forwardPhase q (displacement D x)).le)
  have hScaled := hs.mul_left (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2)
  change p180Read id (p180PairPush D (V j 0 2 Fin.elim0 ![i,t])) q = U j i t k
  rw [routeB_pairPush_read_eq_displacement]
  exact hScaled.unique (hFourier j i t p hp)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
