-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrderedQuarterTurn
public import TiltedIsing.Impl.Reference.PositionShellContacts
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLiftSymmetry
import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLowOrders
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # The bare diagonal quadratic vanishes in the finite-window UV lift -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference.Packet7R1

private theorem map_quarterTurn_twice {f q : ℕ} (μ : VM f q) :
    let R : Pos f q → Pos f q := fun x i => (-(x i).2,(x i).1)
    (μ.map R).map R = μ.map Neg.neg := by
  intro R
  have hR : Measurable R := by fun_prop
  rw [vmap_map _ hR hR]
  congr 1

private theorem ordered_quadratic_map_neg (w : Window) (hL : 1 ≤ w.L) (r : ℕ)
    [Nonempty (Fin (r+0))] (χ : Bool) (p : Equiv.Perm (Fin 2)) (j : Slots 2 0) :
    (ordered w r Fin.elim0 (nativePositionLocalPairColors χ ∘ p) j).map Neg.neg =
      -ordered w r Fin.elim0 (nativePositionLocalPairColors χ ∘ p) j := by
  let c : Bool → ℂ := fun ω => if ω then -Complex.I else Complex.I
  let β := nativePositionLocalPairColors χ
  let a := (c χ)⁻¹
  let μ := ordered w r Fin.elim0 (β ∘ p) j
  let R : Pos 2 0 → Pos 2 0 := fun x i => (-(x i).2,(x i).1)
  have hProd : (∏ i, if (β (p i)).2 then c (β (p i)).1 else 1) = c χ := by
    rw [Equiv.prod_comp p (fun i => if (β i).2 then c (β i).1 else 1),
      Fin.prod_univ_two]
    simp [β, nativePositionLocalPairColors]
  have h : a • μ.map R = μ := by
    have hQ := finiteWindow_ordered_quarterTurn w hL Fin.elim0 (β ∘ p) j (r := r)
    change ((∏ i : Fin 0, c (Fin.elim0 i)) /
      (∏ i, if (β (p i)).2 then c (β (p i)).1 else 1)) • μ.map R = μ at hQ
    simpa only [Fintype.prod_empty, hProd, one_div] using hQ
  have hSquare : a * a = -1 := by
    have hc : c χ * c χ = -1 := by
      cases χ <;> simp [c, Complex.I_mul_I]
    rw [show a * a = (c χ * c χ)⁻¹ from (mul_inv_rev _ _).symm, hc, inv_neg, inv_one]
  have hMap := congrArg (fun ν : VM 2 0 => ν.map R) h
  rw [VectorMeasure.map_smul, map_quarterTurn_twice] at hMap
  have hNeg : -μ.map Neg.neg = μ := by
    calc
      -μ.map Neg.neg = (a*a) • μ.map Neg.neg := by rw [hSquare, neg_one_smul]
      _ = μ := by rw [mul_smul, hMap, h]
  simpa only [neg_neg] using congrArg Neg.neg hNeg

private theorem treeLift_map_neg {f q : ℕ} (L : ℝ) (o : Slots f q)
    (μ : VM f q) [IsFiniteMeasure μ.variation] :
    (treeLift L o μ).map Neg.neg = treeLift L o (μ.map Neg.neg) := by
  let R : Pos f q → Pos f q := fun x i => (-(x i).2,(x i).1)
  have h₁ : (treeLift L o μ).map R = treeLift L o (μ.map R) :=
    finiteWindowTreeLift_map_quarterTurn L o μ
  have : IsFiniteMeasure (μ.map R).variation := inferInstance
  have h₂ : (treeLift L o (μ.map R)).map R = treeLift L o ((μ.map R).map R) :=
    finiteWindowTreeLift_map_quarterTurn L o (μ.map R)
  rw [← map_quarterTurn_twice (treeLift L o μ), h₁, h₂, map_quarterTurn_twice]

private theorem quadratic_plane_univ_zero_of_pos (w : Window) (hL : 1 ≤ w.L)
    (r : ℕ) (hr : 0 < r) (χ : Bool) (j : Slots 2 0) :
    (lift w r Fin.elim0 (nativePositionLocalPairColors χ) j).plane Set.univ = 0 := by
  let : Nonempty (Fin (r+0)) := ⟨⟨0, hr⟩⟩
  let β := nativePositionLocalPairColors χ
  let A : (ℝ × ℝ) →+ (ℝ × ℝ) :=
    { toFun := Neg.neg, map_zero' := neg_zero, map_add' := neg_add }
  have hOrd (p : Equiv.Perm (Fin 2)) (t : Equiv.Perm (Fin 0)) (o : Slots 2 0) :
      (ordered w r (Fin.elim0 ∘ t) (β ∘ p) o).map (fun x => A ∘ x) =
        (-1 : ℝ) • ordered w r (Fin.elim0 ∘ t) (β ∘ p) o := by
    have hE : Fin.elim0 ∘ t = (Fin.elim0 : Fin 0 → Bool) := Subsingleton.elim _ _
    rw [hE, neg_one_smul]
    exact ordered_quadratic_map_neg w hL r χ p o
  have hTorus := finiteWindowLift_torus_map_of_ordered w r hL Fin.elim0 Fin.elim0 β β
    A measurable_neg (-1) hOrd
  have hMap := planeLift_map_of_torus_map w r hL Fin.elim0 Fin.elim0 β β A measurable_neg (-1)
    (fun o μ h => @treeLift_map_neg 2 0 w.L o μ h) hTorus j
  let μ := (lift w r Fin.elim0 β j).plane
  have hMass := congrArg (fun ν : VM 2 0 => ν Set.univ) hMap
  change (μ.map Neg.neg) Set.univ = ((-1 : ℝ) • μ) Set.univ at hMass
  rw [VectorMeasure.map_apply _ measurable_neg MeasurableSet.univ, Set.preimage_univ,
    neg_one_smul, neg_apply] at hMass
  exact CharZero.eq_neg_self_iff.mp hMass

/-- The signed mass of the diagonal quadratic UV plane lift vanishes at
every coupling order. This is the bare, zero-derivative contact before
the kinetic field division. -/
theorem finiteWindowLift_quadratic_plane_univ_zero (w : Window) (hL : 1 ≤ w.L)
    (r : ℕ) (χ : Bool) (j : Slots 2 0) :
    (lift w r Fin.elim0 (nativePositionLocalPairColors χ) j).plane Set.univ = 0 := by
  cases r with
  | zero =>
    have hZero (η : Fin 0 → Bool) (β : Fin 2 → Bool × Bool) (o : Slots 2 0) :
        ordered w 0 η β o = 0 := by
      rw [Subsingleton.elim η (Fin.elim0 : Fin 0 → Bool)]
      exact finiteWindow_orderedQuadratic_zero w β o
    unfold lift
    simp only [referenceUV_symmetrizeCoefficient, hZero, map_zero, treeLift,
      VectorMeasure.withDensity_zero_vectorMeasure, VectorMeasure.map_zero, Finset.sum_const_zero,
      smul_zero, zero_apply]
  | succ r => exact quadratic_plane_univ_zero_of_pos w hL (r+1) (Nat.succ_pos _) χ j

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
