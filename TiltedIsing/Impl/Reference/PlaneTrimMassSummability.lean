-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelSum
import Mathlib.Tactic

/-! # Summability of trimmed plane label terms from mass -/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

/-- The plane label size data gives absolute summability of the signed permutation readouts at
every momentum tuple in its prescribed ball. -/
theorem planeLabelTerm_summable_of_sizeData
    (D : AdaptedInfraredCutoffData) {I : Type*} [Countable I]
    (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
    (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
    (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (R : ℝ) (hR : 0 ≤ R)
    (hsize : PlaneLabelSizeData D deg dirs U R)
    (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (D.A (p i)) ≤ R) :
    Summable (fun ℓ => planeLabelTerm D deg col dirs U N ℓ β p) := by
  have hbound : Summable (fun ℓ : I =>
      (N.factorial : ℝ) *
        (if deg ℓ = N then
          (planeSlotConst D * R) ^ (∑ x, (dirs ℓ x).length) *
            (U ℓ).variation.real Set.univ
        else 0)) :=
    (hsize.2 N).mul_left (N.factorial : ℝ)
  refine Summable.of_norm_bounded hbound fun ℓ => ?_
  letI : IsFiniteMeasure (U ℓ).variation := hsize.1 ℓ
  exact norm_planeLabelTerm_le D deg col dirs U N ℓ β p hR hp

end TiltedIsing.Impl.Reference.Packet7R1

