-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartCell
import TiltedIsing.Impl.Reference.GMT17NativeHorizontalBare
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Balanced plaquettes and proper contours in the checkerboard cell

The signed sum over admissible starts in (2.44) and (2.52) can be rooted
at any one of the assigned fields. The charge balance is geometric:
each occurrence of a bond visits one site of each checkerboard parity.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- The translated site determinant rooted at slot `r`. -/
noncomputable def chartRootedGeometry {n : ℕ}
    (p x : Fin n → Position) (r : Fin n) : ℂ :=
  ∑ i, chartWordGeometry (fun j => (x r - p i) + p j) x

private theorem chartRootedGeometry_root {n : ℕ} (p x : Fin n → Position)
    (hp : Function.Injective p) (r s : Fin n) :
    chartRootedGeometry p x r = chartRootedGeometry p x s := by
  classical
  let starts (i : Fin n) (j : Fin n) := x i - p j
  let S (i : Fin n) := Finset.univ.image (starts i)
  let F (t : Position) := chartWordGeometry (fun j => t + p j) x
  have hsum (i : Fin n) : chartRootedGeometry p x i = ∑ t ∈ S i, F t := by
    unfold chartRootedGeometry
    exact (Finset.sum_image (f := F)
      (fun j _ k _ h => hp (sub_right_injective h))).symm
  have hz (i : Fin n) (t : Position) (ht : t ∉ S i) : F t = 0 := by
    by_contra h
    obtain ⟨σ, hσ⟩ := chartWordGeometry_match h
    apply ht
    exact Finset.mem_image.mpr ⟨σ i, Finset.mem_univ _, by
      have he := hσ i
      change t + p (σ i) = x i at he
      dsimp only [starts]
      rw [← he, add_sub_cancel_right]⟩
  rw [hsum r, hsum s]
  calc
    _ = ∑ t ∈ S r ∪ S s, F t :=
      Finset.sum_subset Finset.subset_union_left (fun t _ ht => hz r t ht)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun t _ ht => hz s t ht)).symm

private theorem chartRootedGeometry_translate {n : ℕ} (p x : Fin n → Position)
    (r : Fin n) (t : Position) :
    chartRootedGeometry p (fun i => x i + t) r = chartRootedGeometry p x r := by
  unfold chartRootedGeometry
  apply Finset.sum_congr rfl
  intro i _
  have h : (fun j => x r + t - p i + p j) = fun j => x r - p i + p j + t := by
    funext j
    abel
  rw [h, chartWordGeometry_translate]

private theorem chartRootedGeometry_perm {n : ℕ} (p x : Fin n → Position)
    (hp : Function.Injective p) (r : Fin n) (σ : Equiv.Perm (Fin n)) :
    chartRootedGeometry p (x ∘ σ) r =
      (Equiv.Perm.sign σ : ℂ) * chartRootedGeometry p x r := by
  rw [← chartRootedGeometry_root p x hp (σ r) r]
  unfold chartRootedGeometry
  simp only [Function.comp_apply, chartWordGeometry_perm, Finset.mul_sum]

/-- The scalar position factor common to all Majorana color assignments
at a prescribed word of physical sites, with the incoming factorial. -/
noncomputable def chartBareGeometry (a : ℝ) :
    (m : ℕ) → (Fin (2 * (m + 1)) → Position) → ℂ
  | 0, _ => 0
  | 1, x => (2 * plaquetteActivity (bareCoordinate a)) *
      chartRootedGeometry plaquetteOffset x 0
  | m + 2, x => ∑ b : Bool,
      ((-1 : ℂ) ^ (m + 3) * plaquetteActivity (bareCoordinate a) ^ (m + 2) *
        bondPrefactor b ^ (m + 3)) * chartRootedGeometry (contourOffset b (m + 3)) x 0

theorem chartBareGeometry_translate (a : ℝ) (m : ℕ)
    (x : Fin (2 * (m + 1)) → Position) (t : Position) :
    chartBareGeometry a m (fun i => x i + t) = chartBareGeometry a m x := by
  rcases m with _ | _ | m <;> simp only [chartBareGeometry, chartRootedGeometry_translate]

theorem chartBareGeometry_perm (a : ℝ) (m : ℕ)
    (x : Fin (2 * (m + 1)) → Position) (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    chartBareGeometry a m (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * chartBareGeometry a m x := by
  rcases m with _ | _ | m
  · simp [chartBareGeometry]
  · rw [chartBareGeometry, chartBareGeometry,
      chartRootedGeometry_perm _ _ (show Function.Injective plaquetteOffset by decide)]
    ring
  · simp only [chartBareGeometry, chartRootedGeometry_perm _ _ (contourOffset_injective _ _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

/-- The whole plane bare kernel separates into its geometry and the
native prefactors. Multiplying back the Fermi characters restores the
signed (2.22) coefficients exactly in every positive even degree. -/
theorem planeBare_eq_chartBareGeometry (a : ℝ) (m : ℕ)
    (w : Fin (2 * (m + 1)) → Leg) :
    planeBare a m w = chartBareGeometry a m (fun i => (w i).1) *
      ∏ i, fermiPrefactor (w i).2 := by
  rcases m with _ | _ | m
  · simp [planeBare, chartBareGeometry]
  · simp only [planeBare, planeBareQuarticKernel, chartBareGeometry, chartRootedGeometry,
      planeBareWordKernel_eq_chartWordGeometry, Finset.sum_mul, mul_assoc]
  · simp only [planeBare, planeBareHigherKernel, chartBareGeometry, chartRootedGeometry,
      planeBareWordKernel_eq_chartWordGeometry, Finset.sum_mul, mul_assoc,
      show m + 3 - 1 = m + 2 by omega]

/-- The black minus white charge of a physical site. -/
def chartSiteCharge (x : Position) : ℤ := if chartSiteParity x = 0 then 1 else -1

private theorem chartSiteCharge_add_bond (b : Bool) (x : Position) :
    chartSiteCharge (x + bondDirection b) = -chartSiteCharge x := by
  rcases x with ⟨x₁, x₂⟩
  cases b <;> simp only [chartSiteCharge, chartSiteParity, bondDirection, Bool.false_eq_true,
    ite_false, ite_true, e₁, e₂, Prod.mk_add_mk] <;> split_ifs <;> omega

private theorem chartPlaquette_charge (t : Position) :
    ∑ i : Fin 4, chartSiteCharge (t + plaquetteOffset i) = 0 := by
  have h₁ := chartSiteCharge_add_bond true t
  have h₂ := chartSiteCharge_add_bond true (t + e₂)
  simp only [bondDirection, ite_true] at h₁ h₂
  have ht : t + (e₁ + e₂) = (t + e₂) + e₁ := by abel
  rw [Fin.sum_univ_four]
  change chartSiteCharge (t + 0) + chartSiteCharge (t + e₁) +
    chartSiteCharge (t + e₂) + chartSiteCharge (t + (e₁ + e₂)) = 0
  rw [add_zero, ht, h₁, h₂]
  ring

private theorem chartContour_charge (b : Bool) (t : Position) (m : ℕ) :
    ∑ i : Fin (2 * m), chartSiteCharge (t + contourOffset b m i) = 0 := by
  rw [← Equiv.sum_comp (bondSlots m) (fun i => chartSiteCharge (t + contourOffset b m i)),
    Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  simp only [Fin.sum_univ_two, contourOffset_bondSlots, Fin.val_zero, Nat.cast_zero, zero_smul,
    add_zero, Fin.val_one, Nat.cast_one, one_smul, ← add_assoc, chartSiteCharge_add_bond]
  exact add_neg_cancel _

private theorem chartRootedGeometry_charge {n : ℕ} {p x : Fin n → Position}
    {r : Fin n} (hp : ∀ t, ∑ i, chartSiteCharge (t + p i) = 0)
    (h : chartRootedGeometry p x r ≠ 0) : ∑ i, chartSiteCharge (x i) = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨σ, hσ⟩ := chartWordGeometry_match hi
  have he (j : Fin n) : x j = (x r - p i) + p (σ j) := (hσ j).symm
  calc
    (∑ j, chartSiteCharge (x j)) = ∑ j, chartSiteCharge ((x r - p i) + p (σ j)) :=
      Finset.sum_congr rfl (fun j _ => congrArg chartSiteCharge (he j))
    _ = 0 := (Equiv.sum_comp σ (fun j => chartSiteCharge ((x r - p i) + p j))).trans (hp _)

/-- Every nonzero bare coefficient visits equally many black and white
checkerboard sites, at every incoming degree. -/
theorem chartBareGeometry_charge {a : ℝ} {m : ℕ} {x : Fin (2 * (m + 1)) → Position}
    (h : chartBareGeometry a m x ≠ 0) : ∑ i, chartSiteCharge (x i) = 0 := by
  rcases m with _ | _ | m
  · exact (h rfl).elim
  · exact chartRootedGeometry_charge chartPlaquette_charge (right_ne_zero_of_mul h)
  · obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact chartRootedGeometry_charge (fun t => chartContour_charge b t (m + 3))
      (right_ne_zero_of_mul hb)

end TiltedIsing.Impl.Reference.GMT17Native
