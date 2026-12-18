-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedTestedPairing
public import TiltedIsing.Impl.RG.RouteBReferenceLocalizedReadout
import TiltedIsing.Impl.RG.MarkedBudgetFullReadout

/-! # The scalar occurrence comparison needed for the selected tested pairing -/

public section

open MeasureTheory
open scoped SchwartzMap
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- A full readout on the ordered pair measure gives the Ward-tested
identity at the same radius. -/
theorem routeB_selectedTestedPairing_of_fullReadout
    {D : AdaptedInfraredCutoffData} {r : ℝ} {v : ℂ} {K : KernelChart}
    {Q : Item5PrescribedExpansion K} {U : State}
    (hFinite : ∀ j col, IsFiniteMeasure (U j 0 2 Fin.elim0 col).variation)
    (hRead : P180FullReadout D U r (p180Item5Plane v Q)) :
    RouteBSelectedTestedPairing D r v Q U := by
  intro j i t ψ J₁ J₂ hTest
  let μ := U j 0 2 Fin.elim0 ![i,t]
  letI : IsFiniteMeasure μ.variation := hFinite j ![i,t]
  letI := isFiniteMeasure_pairPush_variation D μ
  change 2 * (∫ᵛ y, (∫ z, J₁ (z + y) * J₂ z) ∂[Bmul; p180PairPush D μ]) = _
  rw [vectorPair_test (p180PairPush D μ) hTest]
  unfold packet8PlanePairing
  rw [← mul_assoc, mul_comm (2 : ℂ), mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  by_cases hk : ψ k = 0
  · simp [hk]
  · have hkt : k ∈ packet8NativeBall r :=
      (hTest.2.2.1 (subset_tsupport ψ (Function.mem_support.mpr hk))).1
    have h := hRead j i t (packet8ReflInv k) hkt
    rw [packet8Refl_packet8ReflInv] at h
    change p180Read id (p180PairPush D μ) (WithLp.toLp 2 ![k.1,k.2]) = _ at h
    dsimp only
    rw [← h, p180Read]
    simp only [id_eq]
    ring

/-- Signed scalar occurrence Fourier sums on the selected receiver provide
the tested pairing. The missing input is the final signed sum,
at multiplier one for the leaf. -/
theorem routeB_selectedTestedPairing_of_occurrenceFourier
    (D : AdaptedInfraredCutoffData) (g κ r : ℝ) (c : Fin 3 → Bool → ℂ) (U : State)
    {K : KernelChart} (v : ℂ) (Q : Item5PrescribedExpansion K) (hκ : 0 ≤ κ) :
    let R j := receiverWords D g c j (U j)
    let row (j : ℕ) (col : Colour) (o : SelectedP180ShapeHistory) :=
      selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j col, IsFiniteMeasure (U j 0 2 Fin.elim0 col).variation ∧
      ∀ E, MeasurableSet E → HasSum (fun o => row j col o E) (U j 0 2 Fin.elim0 col E)) →
    (∀ j i t (p : Pl), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : Pl := WithLp.toLp 2 ![k.1,k.2]
      HasSum (fun o : SelectedP180ShapeHistory => ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, packet8ForwardPhase q (displacement D x) ∂[Bmul; row j ![i,t] o])
        (p180Item5Plane v Q j i t k)) →
    RouteBSelectedTestedPairing D r v Q U := by
  intro R row hRows hScalar hFourier
  have hFinite (j : ℕ) (col : Colour) := (hScalar j col).1
  exact routeB_selectedTestedPairing_of_fullReadout hFinite
    (routeBFullReadout_of_localizedReceiver_and_occurrenceFourier D g κ r c U v Q hκ
      hFinite hRows (fun j E hE col => (hScalar j col).2 E hE) hFourier)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
