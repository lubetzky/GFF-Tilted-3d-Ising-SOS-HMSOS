-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNextShellMass
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedActivity

/-! # Prepared degree sums at the receiving plane scale -/

public section

open MeasureTheory
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The receiving divisor is paid by doubling the outgoing field
price. The only additional cost is the running kinetic subtraction
in the ordinary sector. -/
theorem packet9RouteBReference_nextShellPreparedDegreeSum_le
    (D : AdaptedInfraredCutoffData) (g : ℝ)
    (M m j : ℕ) (B κ A δ t a : ℝ) (U V : SelectedPlaneWords)
    (hm : m ≤ M) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hA : 0 < A) (hδ : 0 < δ)
    (ht : 1 ≤ t) (ha : 0 ≤ a) (hReserve : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (hPrice : 4 * (Fintype.card SelectedPlaneLeg : ℝ) * a ≤ t)
    (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/2)
    (hMass : ∀ f (out : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3),
      (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x)
        ∂(V f m out col).variation) ≤
        ∑' d : SelectedPlaneShape (m := m) out, shapeMajorant B κ j U col d) :
    let E := ∑' p, boundedSourceInputActivity M κ (t*A) δ j U p
    (∑' f : ℕ, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
      boundedSourceInputActivity M κ a 1 (j+1) (prepared D g (j+1) V) ⟨f,m,z⟩) ≤
      ENNReal.ofReal (8 * (3 : ℝ)^m * m.factorial / δ^m) *
        E * (∑' r : ℕ, (ENNReal.ofReal B * E)^r) +
        if m = 0 then ENNReal.ofReal (8 * a^2 * ‖nativeStepRatio D g (j+1)‖) else 0 := by
  intro E
  have hRaw := packet9RouteBReference_nextShellDegreeSum_le M m j B κ A δ t (2*a)
    U V hm hB hκ hA hδ ht (by positivity) hReserve (by linarith only [hPrice]) hMass
  by_cases h : m = 0
  · subst m
    simp only [ite_true]
    exact (packet9RouteBReferencePrepared_ordinaryDegreeSum_le_of_ratio D g V M (j+1)
      κ a ha hz).trans (add_le_add hRaw le_rfl)
  · rw [ite_eq_right h, add_zero]
    refine (ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun z => ?_).trans hRaw
    exact packet9RouteBReferencePrepared_activity_le_of_ratio D g V M (j+1) κ a 1
      ha zero_le_one hz (Or.inr h) z

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
