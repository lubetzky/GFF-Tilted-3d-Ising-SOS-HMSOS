-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedRun

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarRawAlternation
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceAlternation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory

/-! # Exterior symmetry of the interacting singleton prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun
open scoped BigOperators

private theorem alternatingBilinear_lift_comp (e : CoefficientRgEdge)
    (B : SourceBilinearKernel) (a : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (π : Equiv.Perm (Fin 2)) :
    liftBilinear e (sourceBilinearAlternating B) 2 (a ∘ π) (x ∘ π) =
      (π.sign : ℂ) * liftBilinear e (sourceBilinearAlternating B) 2 a x := by
  exact sourceBilinearAlternating_comp B (Prod.fst ∘ a) (Prod.snd ∘ a)
    (fun k => x k - anchor e) π

/-- For the actual oriented singleton the carry is alternating at every
depth. The retained contractions preserve this property through the trim
and the signed local injection. -/
theorem routeBOrientedTaylorRun_singleton_orderedField_comp
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (e : CoefficientRgEdge) :
    let X := (routeBOrientedTaylorRun A b g c V hfin).toPrimitive
    ∀ j n (a : Fin n → JetLeg) (x : Fin n → Pt) (π : Equiv.Perm (Fin n)),
      orderedField (X.paired j) (X.sourcePrepared j) [e] n (a ∘ π) (x ∘ π) =
        (π.sign : ℂ) * orderedField (X.paired j) (X.sourcePrepared j) [e] n a x := by
  intro X
  let D := physicalKernelChart A false
  have hRead (j n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (π : Equiv.Perm (Fin n))
      (h : X.sourcePrepared j [e] n (a ∘ π) (x ∘ π) =
        (π.sign : ℂ) * X.sourcePrepared j [e] n a x) :
      orderedField (X.paired j) (X.sourcePrepared j) [e] n (a ∘ π) (x ∘ π) =
        (π.sign : ℂ) * orderedField (X.paired j) (X.sourcePrepared j) [e] n a x := by
    simp only [orderedField, allocate, h, sourceRGRawColorContraction_comp,
      mul_left_comm (_ : ℂ) (π.sign : ℂ), ← Finset.mul_sum, tsum_mul_left, mul_add]
  have hPrepared (j n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
      (π : Equiv.Perm (Fin n)) :
      X.sourcePrepared j [e] n (a ∘ π) (x ∘ π) =
        (π.sign : ℂ) * X.sourcePrepared j [e] n a x := by
    induction j with
    | zero =>
      rw [Item5PrimitivePrefix.sourcePrepared_zero_eq_endpoint X rfl]
      exact ((packet8RouteBReferencePhaseZeroTaylorRun_initial_law A b g (-c) V hfin)
        (e, []) n a x).1 π
    | succ j ih =>
      let K := orderedField (X.paired j) (X.sourcePrepared j) [e]
      have hK : K n (a ∘ π) (x ∘ π) = (π.sign : ℂ) * K n a x := hRead j n a x π ih
      let ζ := 1 + (X.history (j+1)).2
      let S := X.source (j+1) e
      change ζ⁻¹ ^ (n / 2) * D.sourceR (j+1) e K n (a ∘ π) (x ∘ π) +
          sourceLocal e S n (a ∘ π) (x ∘ π) =
        (π.sign : ℂ) * (ζ⁻¹ ^ (n / 2) * D.sourceR (j+1) e K n a x +
          sourceLocal e S n a x)
      by_cases hn : n = 2
      · subst n
        have hR (α : Fin 2 → JetLeg) (y : Fin 2 → Pt) :
            D.sourceR (j+1) e K 2 α y =
              liftBilinear e (sourceBilinearAlternating (fun β =>
                @sourceBilinearSpatialRemainder D.sampler D.shell (j+1) (bilinear e K β)))
                  2 α y := by
          simp [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub,
            liftBilinear, sourceRGRawSector, bilinear]
        rw [hR, hR, alternatingBilinear_lift_comp]
        unfold sourceLocal
        rw [alternatingBilinear_lift_comp]
        ring
      · simp only [KernelChart.sourceR, sourceLocal, liftBilinear, sourceRGRawSector, hn,
          dite_false, sourceRGRawAdd, sourceRGRawSub, sub_self, add_zero, hK]
        ring
  exact fun j n a x π => hRead j n a x π (hPrepared j n a x π)

end TiltedIsing.Impl.RG.Packet3
