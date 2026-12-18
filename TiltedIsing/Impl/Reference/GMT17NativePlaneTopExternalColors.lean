-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareReadout
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSigns
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
import Mathlib.Tactic

/-! # The exposed color sum in the top-shell quartic

The four restored complex prefactors disappear as a product over
Majorana colors. The surviving determinant is the integer determinant
of the four Fermi-character columns used in the displacement tables.
A common shift of the retained sites makes no change to this
determinant.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The integer Fermi sign of one site and Majorana color. -/
def planeTopCornerSign (x : Position) (γ : Fin 4) : ℤ := cornerSign x γ.val

private theorem topCornerPhase_eq (x : Position) (γ : Fin 4) :
    fermiPhase γ x = (planeTopCornerSign x γ : ℂ) := by
  unfold planeTopCornerSign
  fin_cases γ
  · change fermiPhase 0 x = (cornerSign x 0 : ℂ)
    rw [top_fermiPhase_zero]
    norm_num [cornerSign, signBit]
  · change fermiPhase 1 x = (cornerSign x 1 : ℂ)
    rw [top_fermiPhase_one]
    simp only [cornerSign, signBit]
    split_ifs <;> norm_num
  · change fermiPhase 2 x = (cornerSign x 2 : ℂ)
    rw [top_fermiPhase_two]
    simp only [cornerSign, signBit]
    split_ifs <;> norm_num
  · change fermiPhase 3 x = (cornerSign x 3 : ℂ)
    rw [top_fermiPhase_three]
    simp only [cornerSign, signBit]
    split_ifs <;> norm_num

private theorem topFermiPrefactor_product : ∏ i : Fin 4, fermiPrefactor i = 1 := by
  rw [Fin.prod_univ_four]
  change 1 * (-Complex.I) * Complex.I * 1 = 1
  rw [one_mul, mul_one, neg_mul, Complex.I_mul_I, neg_neg]

/-- The external signed color sum is the cast of the integer
Fermi-character determinant, with the exact phases and prefactors. -/
theorem planeTopQuarticExternalColors_eq_det (x : Fin 4 → Position) :
    (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, constantSiteVector (x i) (σ i)) =
      ((Matrix.of (fun (γ i : Fin 4) => planeTopCornerSign (x i) γ)).det : ℂ) := by
  rw [Matrix.det_apply']
  push_cast
  apply Finset.sum_congr rfl
  intro σ _
  simp only [constantSiteVector, Finset.prod_mul_distrib, Matrix.of_apply, topCornerPhase_eq]
  rw [Fintype.prod_equiv σ _ fermiPrefactor (fun _ => rfl), topFermiPrefactor_product, one_mul]

/-- The ordered external color extraction is independent of the
common anchor of the four retained positions. -/
theorem planeTopQuarticExternalColors_translate (x : Fin 4 → Position) (t : Position) :
    (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, constantSiteVector (x i + t) (σ i)) =
    ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, constantSiteVector (x i) (σ i) := by
  apply Finset.sum_congr rfl
  intro σ _
  simp only [constantSiteVector, fermiPhase_add, ← mul_assoc, Finset.prod_mul_distrib]
  rw [Fintype.prod_equiv σ _ (fun γ => fermiPhase γ t) (fun _ => rfl),
    fermiPhase_product, mul_one]

private theorem topFourColorSignEnumeration :
    (↑(((List.range 4).permutations').map (fun l => (l, orderSign l))) :
      Multiset (List ℕ × ℤ)) =
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).val.map
      (fun σ => (List.ofFn fun i => (σ i).val, (Equiv.Perm.sign σ : ℤ))) := by
  decide

/-- The integer enumeration of the signed, restored external colors
used in the top-shell displacement tables. -/
def planeTopQuarticColorEnumeration (x : Fin 4 → Position) : ℤ :=
  exteriorSignSum (List.ofFn x)

/-- The signed color readout of a retained quartic word is exactly the
finite integer enumeration in the top-shell displacement tables. -/
theorem planeTopQuarticExternalColors_eq_enumeration (x : Fin 4 → Position) :
    (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, constantSiteVector (x i) (σ i)) =
      (planeTopQuarticColorEnumeration x : ℂ) := by
  rw [planeTopQuarticExternalColors_eq_det]
  apply congrArg (fun z : ℤ => (z : ℂ))
  rw [Matrix.det_apply']
  let μ (l : List ℕ × ℤ) := l.2 * (List.zipWith cornerSign (List.ofFn x) l.1).prod
  let key (σ : Equiv.Perm (Fin 4)) := (List.ofFn fun i => (σ i).val, (Equiv.Perm.sign σ : ℤ))
  have hp (σ : Equiv.Perm (Fin 4)) :
      List.zipWith cornerSign (List.ofFn x) (List.ofFn fun i => (σ i).val) =
        List.ofFn (fun i => cornerSign (x i) (σ i).val) := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.zipWith]
  calc
    _ = ∑ σ : Equiv.Perm (Fin 4), μ (key σ) := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [μ, key, Matrix.of_apply, planeTopCornerSign, hp, List.prod_ofFn, Int.cast_id]
    _ = _ := by
      change ((Finset.univ : Finset (Equiv.Perm (Fin 4))).val.map (μ ∘ key)).sum = _
      rw [← Multiset.map_map, ← topFourColorSignEnumeration]
      simp only [Multiset.map_coe, Multiset.sum_coe, List.map_map]
      rfl

end TiltedIsing.Impl.Reference.GMT17Native
