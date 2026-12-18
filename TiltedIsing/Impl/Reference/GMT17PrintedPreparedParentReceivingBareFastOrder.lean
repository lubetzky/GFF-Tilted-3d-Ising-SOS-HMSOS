-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePhysicalDet
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDeterminant
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopKineticPermutation
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic

/-! # Signed fast orders of a physical bare contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem orderedFastPerm_sign_det (m : ℕ) (F : Fin m → Fin m → ℂ)
    (a b : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign (Equiv.sumCongr a b) : ℤ) : ℂ) *
      (Matrix.of fun i j => F (a i) (b j)).det = (Matrix.of F).det := by
  let M := Matrix.of F
  have hM : (Matrix.of fun i j => F (a i) (b j)) =
      (M.submatrix a id).submatrix id b := rfl
  rw [hM, Matrix.det_permute', Matrix.det_permute, Equiv.Perm.sign_sumCongr,
    Units.val_mul, Int.cast_mul]
  have hs (σ : Equiv.Perm (Fin m)) : ((Equiv.Perm.sign σ : ℤ) : ℂ)^2 = 1 := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]
  change ((Equiv.Perm.sign a : ℤ) : ℂ) * ((Equiv.Perm.sign b : ℤ) : ℂ) *
    (((Equiv.Perm.sign b : ℤ) : ℂ) * (((Equiv.Perm.sign a : ℤ) : ℂ) * M.det)) = M.det
  calc
    _ = (((Equiv.Perm.sign a : ℤ) : ℂ)^2 *
        ((Equiv.Perm.sign b : ℤ) : ℂ)^2) * M.det := by ring
    _ = _ := by rw [hs a, hs b, one_mul, one_mul]

/-- At a placement with the fast slots already split by physical parity,
each parity-preserving permutation has the same signed determinant.
Their multiplicity is exactly the product of the two fast factorials. -/
theorem printedPreparedBare_orderedFastPermutations_sum {m : ℕ}
    (b w : Fin m → Position) (hb : ∀ i, chartSiteParity (b i) = 0)
    (hw : ∀ i, chartSiteParity (w i) = 1) :
    let y : Fin m ⊕ Fin m → Position := Sum.elim b w
    (∑ σ : Equiv.Perm (Fin m ⊕ Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (Matrix.of fun i j => if chartSiteParity (y (σ (.inl i))) = 0 ∧
        chartSiteParity (y (σ (.inr j))) = 1
        then planeTopPhysicalLine (y (σ (.inl i)) - y (σ (.inr j))) else 0).det) =
      ((m.factorial : ℂ)^2) * (Matrix.of fun i j => planeTopPhysicalLine (b i - w j)).det := by
  classical
  intro y
  let A := Equiv.Perm.sumCongrHom (Fin m) (Fin m)
  let M (σ : Equiv.Perm (Fin m ⊕ Fin m)) : Matrix (Fin m) (Fin m) ℂ :=
    .of fun i j => if chartSiteParity (y (σ (.inl i))) = 0 ∧
      chartSiteParity (y (σ (.inr j))) = 1
      then planeTopPhysicalLine (y (σ (.inl i)) - y (σ (.inr j))) else 0
  let f (σ : Equiv.Perm (Fin m ⊕ Fin m)) := ((Equiv.Perm.sign σ : ℤ) : ℂ) * (M σ).det
  have hz (σ : Equiv.Perm (Fin m ⊕ Fin m)) (hσ : σ ∉ Set.range A) : f σ = 0 := by
    have hn : ¬ Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
      intro hh
      apply hσ
      exact Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hh
    change ¬ ∀ v : Fin m ⊕ Fin m, v ∈ Set.range Sum.inl → σ v ∈ Set.range Sum.inl at hn
    push Not at hn
    obtain ⟨v, ⟨i, rfl⟩, hi⟩ := hn
    have hpar : chartSiteParity (y (σ (.inl i))) = 1 := by
      cases he : σ (.inl i) with
      | inl j => exact (hi ⟨j, he.symm⟩).elim
      | inr j => exact hw j
    have hM := Matrix.det_eq_zero_of_row_eq_zero (A := M σ) i fun j => by
      simp only [M, Matrix.of_apply, hpar, one_ne_zero, false_and, ite_false]
    simp only [f, hM, mul_zero]
  have hA (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :
      f (A p) = (Matrix.of fun i j => planeTopPhysicalLine (b i - w j)).det := by
    have hM : M (A p) = Matrix.of fun i j => planeTopPhysicalLine (b (p.1 i) - w (p.2 j)) := by
      ext i j
      simp only [M, A, Equiv.Perm.sumCongrHom_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        y, Sum.elim_inl, Sum.elim_inr, hb, hw, true_and, ite_true]
    dsimp only [f]
    rw [hM]
    exact orderedFastPerm_sign_det m (fun i j => planeTopPhysicalLine (b i - w j)) p.1 p.2
  change (∑ σ, f σ) = _
  calc
    _ = ∑ σ ∈ Finset.univ.image A, f σ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro σ _ hs
      exact hz σ (by simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using hs)
    _ = ∑ p, f (A p) :=
      Finset.sum_image (fun _ _ _ _ he => Equiv.Perm.sumCongrHom_injective he)
    _ = _ := by
      simp only [hA, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, pow_two]

/-- On an ordered bare contour the sum over fast permutations, after
dividing by the two fast factorials, is the original signed Pfaffian.
The sign of the actual reordering remains with the full contour. -/
theorem printedPreparedBare_orderedFastPermutations_eq_pfaffian {ι : Type*} [Fintype ι]
    {m : ℕ} (x : ι → Position) (fast : List ι) (b w : Fin m → ι)
    (τ : Equiv.Perm (Fin fast.length))
    (hτ : List.ofFn (fast.get ∘ τ) = List.ofFn b ++ List.ofFn w)
    (hb : ∀ i, chartSiteParity (x (b i)) = 0) (hw : ∀ i, chartSiteParity (x (w i)) = 1) :
    let y : Fin m ⊕ Fin m → Position := Sum.elim (x ∘ b) (x ∘ w)
    let f (σ : Equiv.Perm (Fin m ⊕ Fin m)) :=
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (Matrix.of fun i j => if chartSiteParity (y (σ (.inl i))) = 0 ∧
          chartSiteParity (y (σ (.inr j))) = 1
          then planeTopPhysicalLine (y (σ (.inl i)) - y (σ (.inr j))) else 0).det
    (pairNormalization m / (m.factorial : ℂ)^2) * ∑ σ, f σ =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        planePfaffian (fun i j => planeTopPhysicalLine (x i - x j)) fast.length fast := by
  intro y f
  let C (i j : ι) := planeTopPhysicalLine (x i - x j)
  have hC (i j : ι) : C i j = -C j i := by
    unfold C
    rw [← neg_sub, planeTopPhysicalLine_neg]
  have hsame (i j : Fin m) : C (b i) (b j) = 0 := by
    unfold C
    apply topPhysicalLine_zero_of_same_parity
    have h₀ := hb i
    have h₁ := hb j
    unfold chartSiteParity at h₀ h₁
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega
  have hPf := preparedParent_pfaffian_eq_colourDet_of_reorder C hC fast b w τ hτ hsame
  have hsum := printedPreparedBare_orderedFastPermutations_sum (x ∘ b) (x ∘ w) hb hw
  change (∑ σ, f σ) = (m.factorial : ℂ)^2 * (Matrix.of fun i j => C (b i) (w j)).det at hsum
  rw [hsum, hPf]
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hsign : ((Equiv.Perm.sign τ : ℤ) : ℂ)^2 = 1 := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign τ).isUnit with h | h <;> simp [h]
  calc
    _ = pairNormalization m * (Matrix.of fun i j => C (b i) (w j)).det := by
      field_simp
    _ = _ := by
      calc
        _ = ((Equiv.Perm.sign τ : ℤ) : ℂ)^2 *
            (pairNormalization m * (Matrix.of fun i j => C (b i) (w j)).det) := by
          rw [hsign, one_mul]
        _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT17Printed
