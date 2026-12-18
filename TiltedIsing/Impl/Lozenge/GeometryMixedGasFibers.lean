-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedGasBijection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite summand fibers of the mixed coefficient

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]; Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]: each pattern has only finitely many
candidate decompositions, so independent sums inside components multiply.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual restricted summand fiber over P (eq. (3.9) [`eq:mixed-coefficient`]). -/
abbrev MixedSummandFiber (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset Square))
    (P : Finset (HexVertex × HexVertex)) :=
  {F : Finset (Finset Square) // IsPlanarMixedSummand φ β hR P F ∧ ∀ D ∈ F, D ∈ A}

instance mixedSummandFiber_finite (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset Square))
    (P : Finset (HexVertex × HexVertex)) : Finite (MixedSummandFiber φ β hR A P) := by
  change {F : Finset (Finset Square) | IsPlanarMixedSummand φ β hR P F ∧
    ∀ D ∈ F, D ∈ A}.Finite
  apply (mixedCandidateSupports φ β hR P).powerset.finite_toSet.subset
  intro F hF
  exact Finset.mem_powerset.mpr hF.1.subset_candidates

noncomputable instance mixedSummandFiber_fintype (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset Square))
    (P : Finset (HexVertex × HexVertex)) : Fintype (MixedSummandFiber φ β hR A P) :=
  Fintype.ofFinite _

/-- The coefficient is the finite sum of the source's actual weights,
even when the global set of available supports is infinite. -/
theorem restrictedMixedCoefficient_eq_sum_fiber (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset Square))
    (P : Finset (HexVertex × HexVertex)) :
    restrictedMixedCoefficient φ β hR A P =
      ∑ F : MixedSummandFiber φ β hR A P, ∏ D ∈ F.val, hmsosDefectActivity φ β D := by
  let S : Set (Finset (Finset Square)) :=
    {F | IsPlanarMixedSummand φ β hR P F ∧ ∀ D ∈ F, D ∈ A}
  let e : MixedSummandFiber φ β hR A P ≃ S :=
    { toFun := fun F => ⟨F.val,F.property⟩
      invFun := fun F => ⟨F.val,F.property⟩
      left_inv := by intro F; rfl
      right_inv := by intro F; rfl }
  calc
    _ = ∑' F : S, ∏ D ∈ F.val, hmsosDefectActivity φ β D := by
      have ht : (∑' F : S, ∏ D ∈ F.val, hmsosDefectActivity φ β D) =
          ∑' F, S.indicator (fun F => ∏ D ∈ F, hmsosDefectActivity φ β D) F :=
        tsum_subtype S (fun F => ∏ D ∈ F, hmsosDefectActivity φ β D)
      rw [ht]
      unfold restrictedMixedCoefficient
      apply tsum_congr
      intro F
      simp only [S, Set.indicator, Set.mem_setOf_eq]
    _ = ∑' F : MixedSummandFiber φ β hR A P,
        ∏ D ∈ F.val, hmsosDefectActivity φ β D :=
      (e.tsum_eq (fun F : S => ∏ D ∈ F.val, hmsosDefectActivity φ β D)).symm
    _ = _ := tsum_fintype _

/-- Independent sums inside components give the product of the mixed
coefficients, exactly the final regrouping in Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
theorem mixedCoefficient_product_fibers (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset Square))
    (G : Finset (Finset (HexVertex × HexVertex))) :
    (∏ P ∈ G, restrictedMixedCoefficient φ β hR A P) =
      ∑ f : (∀ P : ↥G, MixedSummandFiber φ β hR A P.val),
        ∏ P : ↥G, ∏ D ∈ (f P).val, hmsosDefectActivity φ β D := by
  rw [← Finset.prod_attach]
  simp only [restrictedMixedCoefficient_eq_sum_fiber]
  exact Fintype.prod_sum _

end
end TiltedIsing.Impl.Lozenge
