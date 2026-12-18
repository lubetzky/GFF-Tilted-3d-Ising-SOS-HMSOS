-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourProbe
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopExternalColors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopExternalColors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSigns
import Mathlib.Tactic

/-! # External colors of the canonical top-shell terms

The kinetic probe keeps two color-zero fields. The quartic probe
keeps each Majorana color once and sums their signed assignments,
giving the integer determinant of the Fermi signs.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The unique kinetic color assignment leaves the directed root displacement. -/
theorem planeTopOrderedKineticWeight_sum_colors (x : Fin 2 → Position) (hx : x 0 = 0) :
    (∑ c : Fin 2 → Fin 4, planeTopOrderedKineticWeight (fun i => (x i, c i)) *
      ∏ i, constantSiteVector (x i) (c i)) = (((-(x 1)).1 : ℤ) : ℂ) := by
  classical
  rw [Finset.sum_eq_single_of_mem (fun _ => (0 : Fin 4)) (Finset.mem_univ _)]
  · have h (y : Position) : constantSiteVector y 0 = 1 := by
      simp [constantSiteVector, fermiPrefactor, top_fermiPhase_zero]
    simp [planeTopOrderedKineticWeight, hx, h]
  · intro c _ hc
    have h : ¬ ∀ j, c j = 0 := fun he => hc (funext he)
    simp [planeTopOrderedKineticWeight, hx, h]

/-- On a rooted quartic output the restored external color factor is the
integer enumeration appearing in the sextic and paired tables. -/
theorem planeTopOrderedQuarticWeight_sum_colors (x : Fin 4 → Position) (hx : x 0 = 0) :
    (∑ c : Fin 4 → Fin 4, planeTopOrderedQuarticWeight (fun i => (x i, c i)) *
      ∏ i, constantSiteVector (x i) (c i)) = (planeTopQuarticColorEnumeration x : ℂ) := by
  classical
  let E : {c : Fin 4 → Fin 4 // Function.Injective c} ≃ Equiv.Perm (Fin 4) :=
    { toFun := fun c => Equiv.ofBijective c.val c.property.bijective_of_finite
      invFun := fun σ => ⟨σ, σ.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Equiv.ext fun _ => rfl }
  let F (c : Fin 4 → Fin 4) :=
    planeTopOrderedQuarticWeight (fun i => (x i, c i)) * ∏ i, constantSiteVector (x i) (c i)
  have hzero (c : Fin 4 → Fin 4) (h : ¬ Function.Injective c) : F c = 0 := by
    simp [F, planeTopOrderedQuarticWeight, hx, h]
  calc
    _ = ∑ c ∈ Finset.univ.filter Function.Injective, F c := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      split_ifs with h
      · rfl
      · exact hzero c h
    _ = ∑ c : {c : Fin 4 → Fin 4 // Function.Injective c}, F c.val :=
      Finset.sum_subtype _ (by simp) F
    _ = ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i, constantSiteVector (x i) (σ i) := by
      apply Fintype.sum_equiv E
      intro c
      have hc : x 0 = 0 ∧ Function.Injective c.val := ⟨hx, c.property⟩
      exact congrArg (fun z => z * ∏ i, constantSiteVector (x i) (c.val i)) (dite_eq_left hc)
    _ = _ := planeTopQuarticExternalColors_eq_enumeration x

private theorem planeTopQuarticColorEnumeration_det (x : Fin 4 → Position) :
    planeTopQuarticColorEnumeration x =
      (Matrix.of fun (γ i : Fin 4) => planeTopCornerSign (x i) γ).det := by
  exact_mod_cast (planeTopQuarticExternalColors_eq_enumeration x).symm.trans
    (planeTopQuarticExternalColors_eq_det x)

/-- Shifting the common origin of the ordered retained sites preserves
their quartic color sum. -/
theorem planeTopQuarticColorEnumeration_translate (x : Fin 4 → Position) (t : Position) :
    planeTopQuarticColorEnumeration (fun i => x i + t) = planeTopQuarticColorEnumeration x := by
  have h := planeTopQuarticExternalColors_translate x t
  rw [planeTopQuarticExternalColors_eq_enumeration, planeTopQuarticExternalColors_eq_enumeration] at h
  exact_mod_cast h

/-- Exchanging the two coordinates swaps the two single-coordinate
Fermi characters and multiplies the quartic color sum by minus one. -/
theorem planeTopQuarticColorEnumeration_swap (x : Fin 4 → Position) :
    planeTopQuarticColorEnumeration (fun i => (x i).swap) = -planeTopQuarticColorEnumeration x := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun γ i => planeTopCornerSign (x i) γ
  have hσ : Equiv.Perm.sign σ = -1 :=
    Equiv.Perm.sign_swap (show (1 : Fin 4) ≠ 3 by decide)
  have hM : (Matrix.of fun (γ i : Fin 4) => planeTopCornerSign (x i).swap γ) = M.submatrix σ id := by
    ext γ i
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, M]
    fin_cases γ <;>
      simp [planeTopCornerSign, cornerSign, σ, Equiv.swap_apply_def, add_comm]
  rw [planeTopQuarticColorEnumeration_det, planeTopQuarticColorEnumeration_det,
    hM, Matrix.det_permute, hσ]
  norm_num [M]

end TiltedIsing.Impl.Reference.GMT17Native
