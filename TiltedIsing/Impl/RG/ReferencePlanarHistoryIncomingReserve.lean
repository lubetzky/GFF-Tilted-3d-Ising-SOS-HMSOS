-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSteinerDiameterReserve
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestWeight

/-! # Paying each history block's winding reserve once -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Moving a block rigidly does not change the diameter of its word.
The entire incoming tuple pays the reserve for that word. -/
theorem referencePlanar_historyWordWeight_absorb
    {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (f g : Fin (b+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (owner_place : ∀ k, a.owner k = (pick k).1)
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (hf : ∀ i, 0 < f i + g i) (z : Fin (b+1) → ℝ × ℝ)
    (κ c : ℝ) (hc : 0 ≤ c) (i : Fin (b+1)) :
    let p (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2) + z (a.owner k)
    let X := Finset.univ.image (v i)
    referenceUV_steinerWeight κ X *
      Real.exp (c * √(Metric.diam (Set.range (fun j => p ((a.words i).get j))))) ≤
        referenceUV_steinerWeight (κ+c/2) X := by
  classical
  intro p X
  letI : Nonempty (Fin (f i) ⊕ Fin (g i)) := ⟨finSumFinEquiv.symm ⟨0, hf i⟩⟩
  have hx : X.Nonempty := Finset.univ_nonempty.image _
  let C := Set.range (fun j => p ((a.words i).get j))
  have hsub : C ⊆ (fun t : ℝ × ℝ => t + z i) '' (X : Set (ℝ × ℝ)) := by
    rintro _ ⟨k, rfl⟩
    let l := (a.words i).get k
    have ho : a.owner l = i := a.support i l (List.get_mem _ _)
    have hi : (pick l).1 = i := (owner_place l).symm.trans ho
    let j : Fin (f i) ⊕ Fin (g i) := .inl (hi ▸ (pick l).2)
    have hv : v (pick l).1 (.inl (pick l).2) = v i j := by
      have he : (⟨i, hi ▸ (pick l).2⟩ : Σ i, Fin (f i)) = pick l :=
        Sigma.ext hi.symm (eqRec_heq (φ := fun i => Fin (f i)) hi (pick l).2)
      exact congrArg (fun p : Σ i, Fin (f i) => v p.1 (.inl p.2)) he.symm
    exact ⟨v i j, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
      change v i j + z i = v (pick l).1 (.inl (pick l).2) + z (a.owner l)
      rw [hv, ho]⟩
  have hd : Metric.diam C ≤ Metric.diam (X : Set (ℝ × ℝ)) := by
    have hiso : Isometry (fun t : ℝ × ℝ => t + z i) :=
      Isometry.of_dist_eq (fun x y => dist_add_right x y (z i))
    refine (Metric.diam_mono hsub ?_).trans_eq (hiso.diam_image _)
    exact (X.finite_toSet.image _).isBounded
  calc
    _ ≤ referenceUV_steinerWeight κ X * Real.exp (c * √(Metric.diam (X : Set (ℝ × ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) hc))
        (by unfold referenceUV_steinerWeight; positivity)
    _ ≤ _ := referenceUV_steinerWeight_mul_diameterReserve_le X hx κ c hc

end TiltedIsing.Impl.RG
