-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaCube
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Null boundaries of forest ordering sectors

The nested Taylor domains use weak parameter inequalities. Coordinate ties are
Lebesgue-null, so these domains give the same integrals as the exactly disjoint
sectors, with ties broken by edge labels, from `ForestFormulaCube`.
-/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {E : Type*} [Fintype E] [LinearOrder E]

/-- Equality of two distinct real cube coordinates is a null hyperplane. -/
theorem volume_forest_coordinate_tie (e f : E) (hef : e ≠ f) :
    volume {h : E → ℝ | h e = h f} = 0 := by
  let L : (E → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) e -
      LinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) f
  have hker : {h : E → ℝ | h e = h f} = (LinearMap.ker L : Set (E → ℝ)) := by
    ext h
    simp [L, sub_eq_zero]
  rw [hker]
  apply Measure.addHaar_submodule
  rw [Ne, LinearMap.ker_eq_top]
  intro hL
  have heval := LinearMap.congr_fun hL (Pi.single e (1 : ℝ))
  simp [L, hef.symm] at heval

/-- Almost every real parameter tuple has pairwise distinct coordinates. -/
theorem ae_forest_parameters_injective : ∀ᵐ h : E → ℝ, Function.Injective h := by
  have hp (e f : E) : ∀ᵐ h : E → ℝ, h e = h f → e = f := by
    by_cases hef : e = f
    · exact Filter.Eventually.of_forall fun _ _ => hef
    · have hz := volume_forest_coordinate_tie e f hef
      have hn : ∀ᵐ h : E → ℝ, ¬ h e = h f := by
        rw [ae_iff]
        simpa only [not_not] using hz
      filter_upwards [hn] with h hh heq
      exact False.elim (hh heq)
  filter_upwards [ae_all_iff.mpr fun e => ae_all_iff.mpr fun f => hp e f] with h hh
  exact hh

/-- The usual closed ordered sector, before parameter ties are assigned to one
particular edge ordering. -/
@[expose] def forestWeakCubeSector (t : ℝ) (es : List E) : Set (E → ℝ) :=
  Set.Icc (fun _ => 0) (fun _ => t) ∩ {h | es.Pairwise (fun e f => h f ≤ h e)}

/-- For a list without repeated edges, tie breaking changes only a null set. -/
theorem forestWeakCubeSector_ae_eq (t : ℝ) (es : List E) (hes : es.Nodup) :
    forestWeakCubeSector t es =ᵐ[volume] forestCubeSector t es := by
  filter_upwards [ae_forest_parameters_injective (E := E)] with h hh
  apply propext
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro _
  constructor
  · intro hp
    exact (hes.and hp).imp fun {e f} ⟨hne, hle⟩ =>
      Or.inl (lt_of_le_of_ne hle (fun heq => hne (hh heq).symm))
  · intro hp
    exact hp.imp (fun {e f} he => he.elim le_of_lt (fun he => le_of_eq he.1))

/-- Cube integrals decompose into the usual closed ordering simplices. Their
overlaps are null by the preceding hyperplane calculation. -/
theorem integral_cube_eq_sum_weakForestSectors {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (t : ℝ) (f : (E → ℝ) → B)
    (hf : IntegrableOn f (Set.Icc (fun _ => 0) (fun _ => t))) :
    (∫ h in Set.Icc (fun _ => (0 : ℝ)) (fun _ => t), f h) =
      ∑ es ∈ (forestCubeOrders : Finset (List E)),
        ∫ h in forestWeakCubeSector t es, f h := by
  rw [integral_cube_eq_sum_forestSectors t f hf]
  apply Finset.sum_congr rfl
  intro es hes
  apply setIntegral_congr_set
  exact (forestWeakCubeSector_ae_eq t es
    (((mem_forestCubeOrders_iff es).mp hes).nodup_iff.mpr (Finset.nodup_toList _))).symm

end TiltedIsing.Impl.RG
