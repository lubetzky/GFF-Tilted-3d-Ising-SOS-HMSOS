-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeFixedPlacementLimit
import all TiltedIsing.Impl.Reference.GMT17NativeBareRooted
import all TiltedIsing.Impl.Reference.GMT17NativeTwistedLifts
import Mathlib.Tactic

/-! # Exact finite rooting of a translated bare word

One external site restricts the contributing translates to the
occurrences of that site in the word. Antiperiodic signs cancel on
the whole even word when its starting point is changed to the chosen
integer lift.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock Filter

private theorem evenSiteWord_add_period (n : ℕ) {k : ℕ} (h : Even k)
    (p : Fin k → Position) (x q : Position) :
    ExteriorAlgebra.ιMulti ℂ k (fun i => siteVector n (x + periodDisplacement n q + p i)) =
      ExteriorAlgebra.ιMulti ℂ k (fun i => siteVector n (x + p i)) := by
  have he : (fun i => siteVector n (x + periodDisplacement n q + p i)) =
      fun i => windingSign q • siteVector n (x + p i) := by
    funext i
    rw [add_right_comm, siteVector_add_period]
  rw [he, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨m, hm⟩ := h
  have hs : windingSign q ^ k = 1 := by
    rw [hm, ← two_mul, pow_mul, windingSign_sq, one_pow]
  rw [hs, one_smul]

private theorem phaseStrippedKernel_unanchored_word_zero (n : ℕ) {k : ℕ}
    (w : Fin k → Leg) (p : Fin k → Position) (root : Fin k)
    (h : ∀ i, reduceSite n (p i) ≠ reduceSite n (w root).1) :
    phaseStrippedKernel n (ExteriorAlgebra.ιMulti ℂ k (fun i => siteVector n (p i))) w = 0 := by
  rw [phaseStrippedKernel_ιMulti]
  have hz : (Matrix.of fun i j => siteVector n (p i)
      (fieldIndex (reduceSite n (w j).1) (w j).2)).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero root
    intro i
    rw [Matrix.of_apply, siteVector_coordinate, ite_eq_right (h i)]
  rw [hz, mul_zero]

/-- The translated even site word, evaluated at fixed lifted external legs,
has exactly its plane coefficient once all candidate translates fit the
common window. The index `root` is one external occurrence. -/
theorem translatedBareWord_kernel_eq_plane_of_window (n D : ℕ) (hD : D < n + 2)
    {k : ℕ} (hk : Even k) (root : Fin k) (w : Fin k → Leg) (p : Fin k → Position)
    (hinj : Function.Injective p)
    (hp : ∀ i, |(p i).1| ≤ (D : ℤ) ∧ |(p i).2| ≤ (D : ℤ))
    (hw : ∀ i, |(w i).1.1| ≤ (D : ℤ) ∧ |(w i).1.2| ≤ (D : ℤ))
    (hpos : ∀ i j, |((w root).1 - p i + p j).1| ≤ (D : ℤ) ∧
      |((w root).1 - p i + p j).2| ≤ (D : ℤ)) :
    (∑ x : Site n, phaseStrippedKernel n
      (ExteriorAlgebra.ιMulti ℂ k (fun i => siteVector n (liftSite x + p i))) w) =
      ∑ i : Fin k, planeBareWordKernel (fun j => (w root).1 - p i + p j) w := by
  classical
  let start (i : Fin k) := (w root).1 - p i
  let b (i : Fin k) := reduceSite n (start i)
  let F (x : Site n) := phaseStrippedKernel n
    (ExteriorAlgebra.ιMulti ℂ k (fun i => siteVector n (liftSite x + p i))) w
  have hb : Function.Injective b := by
    intro i j he
    apply hinj
    apply reduceSite_injOn_box n D hD (hp i) (hp j)
    have h : reduceSite n (w root).1 - reduceSite n (p i) =
        reduceSite n (w root).1 - reduceSite n (p j) := by
      simpa only [b, start, reduceSite_sub] using he
    exact sub_right_injective h
  have hF (x : Site n) (hx : x ∉ Finset.univ.image b) : F x = 0 := by
    apply phaseStrippedKernel_unanchored_word_zero n w _ root
    intro i hi
    apply hx
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp only [b, start, reduceSite_sub]
    rw [reduceSite_add, reduceSite_liftSite, ← eq_sub_iff_add_eq] at hi
    exact hi.symm
  calc
    _ = ∑ x ∈ Finset.univ.image b, F x := by
      exact (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hF x hx)).symm
    _ = ∑ i, F (b i) := Finset.sum_image (f := F) hb.injOn
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let q : Position := ((start i).1 / (side n : ℤ), (start i).2 / (side n : ℤ))
      have hq : liftSite (b i) + periodDisplacement n q = start i :=
        liftSite_reduce_add_period n (start i)
      calc
        F (b i) = phaseStrippedKernel n
            (ExteriorAlgebra.ιMulti ℂ k (fun j => siteVector n (start i + p j))) w := by
          rw [← hq, evenSiteWord_add_period n hk]
        _ = _ := phaseStrippedKernel_bareWord_eq_plane_in_box n D hD _ w (hpos i) hw

/-- The same identity for an arbitrary fixed lifted word and offsets,
with the common window chosen from their finitely many positions. -/
theorem translatedBareWord_kernel_eventually_eq_plane {k : ℕ} (hk : Even k)
    (root : Fin k) (w : Fin k → Leg) (p : Fin k → Position) (hinj : Function.Injective p) :
    ∀ᶠ n : ℕ in atTop,
      (∑ x : Site n, phaseStrippedKernel n
        (ExteriorAlgebra.ιMulti ℂ k (fun i => siteVector n (liftSite x + p i))) w) =
        ∑ i : Fin k, planeBareWordKernel (fun j => (w root).1 - p i + p j) w := by
  classical
  let q (ij : Fin k × Fin k) := (w root).1 - p ij.1 + p ij.2
  let X := Finset.univ.image p ∪ Finset.univ.image (fun i => (w i).1) ∪ Finset.univ.image q
  let m (x : Position) := max x.1.natAbs x.2.natAbs
  let D := X.sup m
  have hX (x : Position) (hx : x ∈ X) : |x.1| ≤ (D : ℤ) ∧ |x.2| ≤ (D : ℤ) := by
    have h : m x ≤ D := Finset.le_sup hx
    constructor
    · rw [← Int.natCast_natAbs]
      exact_mod_cast (le_max_left x.1.natAbs x.2.natAbs).trans h
    · rw [← Int.natCast_natAbs]
      exact_mod_cast (le_max_right x.1.natAbs x.2.natAbs).trans h
  filter_upwards [eventually_ge_atTop D] with n hn
  refine translatedBareWord_kernel_eq_plane_of_window n D (by omega) hk root w p hinj ?_ ?_ ?_
  · intro i
    exact hX (p i) (by simp [X])
  · intro i
    exact hX (w i).1 (by simp [X])
  · intro i j
    exact hX (q (i, j)) (by simp [X])

end TiltedIsing.Impl.Reference.GMT17Native
