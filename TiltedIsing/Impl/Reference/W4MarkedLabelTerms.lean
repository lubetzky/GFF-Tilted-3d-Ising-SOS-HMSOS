-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedReadSymbol
public import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
import Mathlib.Tactic

/-! # The plane label term of a marked UV label

For a label `ℓ` whose degree is the number of slots read, with no derivative labels, the plane
label term (`planeLabelTerm`) of the fermion restriction of a finite marked measure is the signed
permutation sum of the canonical plane Fourier tests of the marked measure on the permutations
whose plane colours match the colours of the label.  This is the plane side of the marked label
sum; the kernel side is `markedUVRead_symbol_eq_planeFourier`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The plane label term of a label read at its own degree, without derivative labels: the signed
permutation sum of the canonical Fourier tests, on the permutations whose plane colours are the
colours of the label. -/
theorem planeLabelTerm_self {I : Type*} (D : AdaptedInfraredCutoffData) (deg : I → ℕ)
    (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
    (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ) (ℓ : I)
    (β : Fin (deg ℓ) → Fin 4) (p : Fin (deg ℓ) → ℝ × ℝ) :
    planeLabelTerm D deg col (fun _ _ => []) U (deg ℓ) ℓ β p =
      ∑ π : Equiv.Perm (Fin (deg ℓ)), (π.sign : ℂ) *
        (if (fun x => planeColourOfLabel D (β (π x))) = col ℓ then
          ∫ᵛ y, planeOrdinaryPhase D (β ∘ π) (p ∘ π) y
            ∂[ContinuousLinearMap.mul ℝ ℂ; U ℓ] else 0) := by
  classical
  rw [planeLabelTerm_eq_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold planePermLeaf planeColourLeaf
  rw [dite_eq_left rfl]
  change (Equiv.Perm.sign π : ℂ) * (if (∀ x : Fin (deg ℓ), planeColourOfLabel D (β (π x)) = col ℓ x)
    then planeLatticeLeaf (r := 0) (f := fun _ => deg ℓ) (v := 0) D (U ℓ) (fun _ => [])
      (β ∘ π) (p ∘ π) else 0) = _
  by_cases hcol : (fun x => planeColourOfLabel D (β (π x))) = col ℓ
  · have hcol' : ∀ x : Fin (deg ℓ), planeColourOfLabel D (β (π x)) = col ℓ x :=
      fun x => congrFun hcol x
    rw [ite_eq_left hcol', ite_eq_left hcol]
    congr 1
    exact planeLatticeLeaf_nil_eq D (U ℓ) (β ∘ π) (p ∘ π)
  · have hcol' : ¬ ∀ x : Fin (deg ℓ), planeColourOfLabel D (β (π x)) = col ℓ x :=
      fun h => hcol (funext h)
    rw [ite_eq_right hcol', ite_eq_right hcol]

/-- The plane label term of the fermion restriction of a finite marked measure. -/
theorem planeLabelTerm_restrict_self {I : Type*} (D : AdaptedInfraredCutoffData) (deg : I → ℕ)
    (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
    (M : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ) ℂ) (ℓ : I)
    [IsFiniteMeasure (M ℓ).variation]
    (β : Fin (deg ℓ) → Fin 4) (p : Fin (deg ℓ) → ℝ × ℝ) :
    planeLabelTerm D deg col (fun _ _ => [])
        (fun ℓ => (M ℓ).map (fermionRestrict (deg ℓ) 1)) (deg ℓ) ℓ β p =
      ∑ π : Equiv.Perm (Fin (deg ℓ)), (π.sign : ℂ) *
        (if (fun x => planeColourOfLabel D (β (π x))) = col ℓ then
          ∫ᵛ x, planeOrdinaryPhase D (β ∘ π) (p ∘ π) (fermionRestrict (deg ℓ) 1 x)
            ∂[ContinuousLinearMap.mul ℝ ℂ; M ℓ] else 0) := by
  classical
  rw [planeLabelTerm_self]
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  by_cases hcol : (fun x => planeColourOfLabel D (β (π x))) = col ℓ
  · rw [ite_eq_left hcol, ite_eq_left hcol]
    have hF := measurable_planeOrdinaryPhase D (β ∘ π) (p ∘ π)
    have hR := measurable_fermionRestrict (deg ℓ) 1
    have hInt : (M ℓ).Integrable
        (fun x => planeOrdinaryPhase D (β ∘ π) (p ∘ π) (fermionRestrict (deg ℓ) 1 x)) :=
      Integrable.of_bound (hF.comp hR).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => norm_planeOrdinaryPhase_le D _ _ _)
    exact VectorMeasure.integral_map hR hF.aestronglyMeasurable hInt
  · rw [ite_eq_right hcol, ite_eq_right hcol]

end TiltedIsing.Impl.Reference.Packet7R1
