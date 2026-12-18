-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalReflection
public import TiltedIsing.Impl.Reference.GMT17NativeBareTranslation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Horizontal reflection of the full periodic bare interaction

The reflection reverses the order of the bonds of a horizontal row,
or reverses each bond in a vertical row. The latter Grassmann sign
cancels the conjugation of the vertical bond prefactor. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

def bondSlots (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

private theorem bondSlots_val (k : ℕ) (i : Fin k × Fin 2) :
    (bondSlots k i).val = i.2.val + 2 * i.1.val := rfl

theorem contourOffset_bondSlots (dir : Bool) (k : ℕ) (i : Fin k × Fin 2) :
    contourOffset dir k (bondSlots k i) =
      (i.1.val : ℤ) • transverseDirection dir + (i.2.val : ℤ) • bondDirection dir := by
  have h := i.2.isLt
  unfold contourOffset
  simp only [bondSlots_val]
  rw [show (i.2.val + 2 * i.1.val) / 2 = i.1.val by omega,
    show (i.2.val + 2 * i.1.val) % 2 = i.2.val by omega]

private def reverseBondOrder (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  (bondSlots k).permCongr (Equiv.prodCongrLeft fun _ : Fin 2 => Fin.revPerm)

private def reverseBondEndpoints (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  (bondSlots k).permCongr (Equiv.prodCongrRight fun _ : Fin k => Equiv.swap 0 1)

private theorem reverseBondOrder_sign (k : ℕ) :
    Equiv.Perm.sign (reverseBondOrder k) = 1 := by
  rw [reverseBondOrder, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Int.units_sq _

private theorem reverseBondEndpoints_sign (k : ℕ) :
    Equiv.Perm.sign (reverseBondEndpoints k) = (-1) ^ k := by
  rw [reverseBondEndpoints, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Equiv.Perm.sign_swap (by decide)]

private def reflectedContourShift (dir : Bool) (k : ℕ) : Position :=
  if dir then (0, -((k - 1 : ℕ) : ℤ)) else (0, -1)

private theorem reflectY_contourOffset (dir : Bool) (k : ℕ) (x : Position) (i : Fin (2 * k)) :
    reflectY (x + contourOffset dir k i) =
      reflectY x + reflectedContourShift dir k +
        contourOffset dir k ((if dir then reverseBondOrder k else reverseBondEndpoints k) i) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (bondSlots k).surjective i
  have ha := a.isLt
  cases dir
  · simp only [Bool.false_eq_true, ite_false, reverseBondEndpoints, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Equiv.prodCongrRight_apply, contourOffset_bondSlots,
      reflectedContourShift, transverseDirection, bondDirection, Bool.not_false, ite_true]
    fin_cases b <;> apply Prod.ext <;> simp [reflectY, e₁, e₂, add_comm]
  · simp only [ite_true, reverseBondOrder, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Equiv.prodCongrLeft_apply, contourOffset_bondSlots,
      reflectedContourShift, transverseDirection, bondDirection, Bool.not_true, Bool.false_eq_true,
      ite_false, Fin.revPerm_apply]
    apply Prod.ext <;> simp [reflectY, e₁, e₂, Fin.val_rev] <;> omega

theorem contourActivity_star (n k : ℕ) (v : ℝ) :
    star (contourActivity n k (plaquetteActivity v)) =
      contourActivity n k (plaquetteActivity v) := by
  rw [contourActivity_eq]
  split_ifs <;> simp [plaquetteActivity, star_mul, star_pow, star_div₀, mul_comm]

private theorem horizontalReflect_contourVertex (n : ℕ) (v : ℝ) (dir : Bool)
    (k : ℕ) (x : Position) :
    horizontalReflect n (contourVertex n v dir k x) =
      contourVertex n v dir k (reflectY x + reflectedContourShift dir k) := by
  unfold contourVertex horizontalReflect
  rw [conjugateExterior_smul, conjugateExterior_ιMulti]
  have hword :
      horizontalReflectGen n ∘ (fun i : Fin (2 * k) => siteVector n (x + contourOffset dir k i)) =
      (fun i : Fin (2 * k) => siteVector n (reflectY x + reflectedContourShift dir k +
        contourOffset dir k i)) ∘ (if dir then reverseBondOrder k else reverseBondEndpoints k) := by
    funext i
    rw [Function.comp_apply, horizontalReflectGen_siteVector, reflectY_contourOffset,
      Function.comp_apply]
    cases dir <;> rfl
  rw [hword]
  cases dir
  · simp only [Bool.false_eq_true, ite_false]
    rw [AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
    have hpow : (-Complex.I) ^ k * (-1 : ℂ) ^ k = Complex.I ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    simp only [Bool.false_eq_true, ite_false, reverseBondEndpoints_sign, bondPrefactor,
      star_mul, star_pow, star_neg, star_one, contourActivity_star,
      Complex.star_def, Complex.conj_I, Units.val_pow_eq_pow_val, Int.cast_pow,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    congr 1
    calc
      _ = ((-1 : ℂ) ^ k * contourActivity n k (plaquetteActivity v)) *
          ((-Complex.I) ^ k * (-1 : ℂ) ^ k) := by ring
      _ = _ := by rw [hpow]
  · simp only [ite_true]
    rw [AlternatingMap.map_perm, reverseBondOrder_sign, one_smul]
    simp only [bondPrefactor, ite_true, star_mul, star_pow, star_neg, star_one, contourActivity_star,
      one_pow, one_mul, mul_comm]

private def reflectSiteShift (n : ℕ) (t : Position) : Equiv.Perm (Site n) :=
  ((Equiv.refl _).prodCongr (Equiv.neg _)).trans (Equiv.addRight (reduceSite n t))

private theorem reduceSite_reflect_add (n : ℕ) (x : Site n) (t : Position) :
    reduceSite n (reflectY (liftSite x) + t) = reflectSiteShift n t x := by
  apply Prod.ext
  · change (((x.1.val : ℤ) + t.1 : ℤ) : ZMod (side n)) = x.1 + (t.1 : ZMod (side n))
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  · change ((-(x.2.val : ℤ) + t.2 : ℤ) : ZMod (side n)) = -x.2 + (t.2 : ZMod (side n))
    rw [Int.cast_add, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem contourVertex_at_reduce (n : ℕ) (v : ℝ) (dir : Bool) (k : ℕ) (x : Position) :
    contourVertex n v dir k x = contourVertex n v dir k (liftSite (reduceSite n x)) := by
  calc
    _ = contourVertex n v dir k (liftSite (reduceSite n x) +
        periodDisplacement n (x.1 / (side n : ℤ), x.2 / (side n : ℤ))) :=
      congrArg (contourVertex n v dir k) (liftSite_reduce_add_period n x).symm
    _ = _ := contourVertex_add_period n v dir k _ _

private theorem contourVertex_reflect_full_horizontal (n : ℕ) (v : ℝ) (x : Position) :
    contourVertex n v true (side n) (reflectY x + reflectedContourShift true (side n)) =
      contourVertex n v true (side n) (reflectY x) := by
  have h : reflectedContourShift true (side n) =
      (-((side n - 1 : ℕ) : ℤ)) • transverseDirection true := by
    apply Prod.ext <;> simp [reflectedContourShift, transverseDirection, bondDirection, e₂]
  rw [h, contourVertex_zsmul_transverse_full]

private theorem horizontalReflect_sum_contour (n : ℕ) (v : ℝ) (dir : Bool)
    (k : ℕ) (hk : k ≤ side n) :
    (∑ x : Site n, horizontalReflect n
        (if countContour dir k x then contourVertex n v dir k (liftSite x) else 0)) =
      ∑ x : Site n, if countContour dir k x then contourVertex n v dir k (liftSite x) else 0 := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · refine Fintype.sum_equiv (reflectSiteShift n (reflectedContourShift dir k)) _ _ ?_
    intro x
    have hcount (y : Site n) : countContour dir k y := Or.inl hlt
    simp only [hcount, ite_true, horizontalReflect_contourVertex]
    rw [contourVertex_at_reduce, reduceSite_reflect_add]
  · cases dir
    · refine Fintype.sum_equiv (reflectSiteShift n (reflectedContourShift false (side n))) _ _ ?_
      intro x
      have hcount : countContour false (side n)
          (reflectSiteShift n (reflectedContourShift false (side n)) x) ↔
          countContour false (side n) x := by
        simp [countContour, reflectSiteShift, reflectedContourShift, reduceSite]
      simp only [hcount]
      split_ifs
      · rw [horizontalReflect_contourVertex, contourVertex_at_reduce, reduceSite_reflect_add]
      · exact map_zero _
    · refine Fintype.sum_equiv (reflectSiteShift n 0) _ _ ?_
      intro x
      have hcount : countContour true (side n) (reflectSiteShift n 0 x) ↔
          countContour true (side n) x := by
        simp [countContour, reflectSiteShift, reduceSite]
      simp only [hcount]
      split_ifs
      · rw [horizontalReflect_contourVertex, contourVertex_reflect_full_horizontal,
          ← add_zero (reflectY (liftSite x)), contourVertex_at_reduce, reduceSite_reflect_add]
      · exact map_zero _

private theorem horizontalReflect_plaquetteVertex (n : ℕ) (x : Position) :
    horizontalReflect n (plaquetteVertex n x) =
      plaquetteVertex n (reflectY x + reflectedContourShift true 2) := by
  unfold horizontalReflect plaquetteVertex
  rw [conjugateExterior_ιMulti]
  have hoff (i : Fin 4) : plaquetteOffset i = contourOffset true 2 i := by
    fin_cases i <;> decide
  have hword :
      horizontalReflectGen n ∘ (fun i : Fin 4 => siteVector n (x + plaquetteOffset i)) =
      (fun i : Fin 4 => siteVector n (reflectY x + reflectedContourShift true 2 +
        plaquetteOffset i)) ∘ reverseBondOrder 2 := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, horizontalReflectGen_siteVector, hoff,
      reflectY_contourOffset]
    simp only [ite_true, hoff]
  have hsign : Equiv.Perm.sign (α := Fin 4) (reverseBondOrder 2) = 1 :=
    reverseBondOrder_sign 2
  rw [hword, AlternatingMap.map_perm, hsign, one_smul]

private theorem plaquetteVertex_at_reduce (n : ℕ) (x : Position) :
    plaquetteVertex n x = plaquetteVertex n (liftSite (reduceSite n x)) := by
  calc
    _ = plaquetteVertex n (liftSite (reduceSite n x) +
        periodDisplacement n (x.1 / (side n : ℤ), x.2 / (side n : ℤ))) :=
      congrArg (plaquetteVertex n) (liftSite_reduce_add_period n x).symm
    _ = _ := plaquetteVertex_add_period n _ _

/-- The bare zero-source action (2.43)–(2.52) has the physical symmetry
(B.1), including the corrected full winding rows. -/
theorem horizontalReflect_barePotential (n : ℕ) (v : ℝ) :
    horizontalReflect n (barePotential n v) = barePotential n v := by
  have hscalar (c : ℂ) (U : Alg (pairCount n)) :
      horizontalReflect n (c • U) = star c • horizontalReflect n U :=
    conjugateExterior_smul _ _ _
  have hact : star (2 * plaquetteActivity v) = 2 * plaquetteActivity v := by
    simp [plaquetteActivity, star_mul, star_div₀, mul_comm]
  have htop : horizontalReflect n (∑ x : Site n, plaquetteVertex n (liftSite x)) =
      ∑ x : Site n, plaquetteVertex n (liftSite x) := by
    rw [map_sum]
    refine Fintype.sum_equiv (reflectSiteShift n (reflectedContourShift true 2)) _ _ ?_
    intro x
    rw [horizontalReflect_plaquetteVertex, plaquetteVertex_at_reduce, reduceSite_reflect_add]
  have hhigher : horizontalReflect n (bareHigher n v) = bareHigher n v := by
    simp only [bareHigher, map_sum]
    apply Finset.sum_congr rfl
    intro dir _
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_congr rfl
    intro k hk
    exact horizontalReflect_sum_contour n v dir k (Finset.mem_Icc.mp hk).2
  rw [barePotential, map_add, hscalar, hact, htop, hhigher]

end TiltedIsing.Impl.Reference.GMT17Native
