-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopDatumReindex
import Mathlib.Tactic

/-! # Pinning complete words in the leading top-shell diagrams

After choosing a determinant permutation at each input vertex, every
slot in a nonzero term has the position of its assigned contour site.
The first outgoing leg fixes its input vertex's anchor. The remaining
anchors are unconstrained lattice positions.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- At fixed incoming degrees the Wick index is exactly an external
embedding and one leg assignment on its complement. -/
def planeTopWickDatumFixedDegreeEquiv {s m : ℕ} (degree : Fin s → ℕ) :
    {D : PlaneWickDatum s m // D.degree = degree} ≃
      Σ e : Fin (2 * (m + 1)) ↪ PlaneSlot degree,
        {b : PlaneSlot degree // b ∉ Set.range e} → Leg where
  toFun := by
    rintro ⟨⟨d, e, l⟩, h⟩
    change d = degree at h
    subst d
    exact ⟨e, l⟩
  invFun := fun ⟨e, l⟩ => ⟨⟨degree, e, l⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨d, e, l⟩, h⟩
    change d = degree at h
    subst d
    rfl
  right_inv := by rintro ⟨e, l⟩; rfl

/-- The support of the restored-word reindexing consists exactly of
the full words whose selected occurrences form an allowed probe. -/
theorem planeTopRestoreDatum_mem_range_iff {s m : ℕ} {ι : Type*}
    (probe : ι → Fin (2 * (m + 1)) → Leg) (d : PlaneTopRestoredDatum s m) :
    d ∈ Set.range (planeTopRestoreDatum (s := s) probe) ↔
      ∃ i : ι, ∀ j, d.2.1 (d.2.2 j) = probe i j := by
  constructor
  · rintro ⟨⟨i, D⟩, rfl⟩
    exact ⟨i, fun j => planeDatumLeg_external D (probe i) j⟩
  · rcases d with ⟨degree, word, ext⟩
    rintro ⟨i, hi⟩
    let D : PlaneWickDatum s m := ⟨degree, ext, fun b => word b.1⟩
    refine ⟨(i, D), ?_⟩
    change (⟨degree, planeDatumLeg D (probe i), ext⟩ : PlaneTopRestoredDatum s m) =
      ⟨degree, word, ext⟩
    apply congrArg (fun f => (⟨degree, f, ext⟩ : PlaneTopRestoredDatum s m))
    funext b
    by_cases hb : b ∈ Set.range ext
    · obtain ⟨j, rfl⟩ := hb
      exact (planeDatumLeg_external D (probe i) j).trans (hi j).symm
    · exact planeDatumLeg_internal D (probe i) ⟨b, hb⟩

/-- A kinetic word is rooted at zero and has two color-zero selected
occurrences. There is no constraint on the other occurrence sites. -/
theorem planeTopKineticRestoreDatum_mem_range_iff {s : ℕ} (d : PlaneTopRestoredDatum s 0) :
    d ∈ Set.range (planeTopRestoreDatum (s := s) planeTopKineticProbe) ↔
      (d.2.1 (d.2.2 0)).1 = 0 ∧ ∀ j, (d.2.1 (d.2.2 j)).2 = 0 := by
  rw [planeTopRestoreDatum_mem_range_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨congrArg Prod.fst (hr 0), ?_⟩
    intro j
    have hj := congrArg Prod.snd (hr j)
    fin_cases j <;> exact hj
  · rintro ⟨h0, hc⟩
    refine ⟨-(d.2.1 (d.2.2 1)).1, ?_⟩
    intro j
    fin_cases j
    · exact Prod.ext h0 (hc 0)
    · exact Prod.ext (neg_neg _).symm (hc 1)

/-- A quartic word is rooted at zero and runs through each Majorana
color once at the four selected occurrences. -/
theorem planeTopQuarticRestoreDatum_mem_range_iff {s : ℕ} (d : PlaneTopRestoredDatum s 1) :
    d ∈ Set.range (planeTopRestoreDatum (s := s) planeTopQuarticProbe) ↔
      (d.2.1 (d.2.2 0)).1 = 0 ∧ Function.Injective (fun j => (d.2.1 (d.2.2 j)).2) := by
  rw [planeTopRestoreDatum_mem_range_iff]
  constructor
  · rintro ⟨⟨x, σ⟩, h⟩
    refine ⟨congrArg Prod.fst (h 0), ?_⟩
    intro i j hij
    apply σ.injective
    exact (congrArg Prod.snd (h i)).symm.trans (hij.trans (congrArg Prod.snd (h j)))
  · rintro ⟨h0, hc⟩
    let w (j : Fin 4) := d.2.1 (d.2.2 j)
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (fun j => (w j).2) hc.bijective_of_finite
    refine ⟨⟨((w 1).1, (w 2).1, (w 3).1), σ⟩, ?_⟩
    intro j
    fin_cases j
    · exact Prod.ext h0 rfl
    · rfl
    · rfl
    · rfl

/-- For a fixed assignment of contour sites to slots, reindex the
supported full position words rooted at the chosen occurrence by the
unrooted vertex anchors. The assignment may include the permutations
from the bare determinants. -/
noncomputable def planeTopPinnedPlacementEquiv {s : ℕ} {degree : Fin s → ℕ}
    (offset : PlaneSlot degree → Position) (root : PlaneSlot degree) :
    {x : PlaneSlot degree → Position //
      x root = 0 ∧ ∀ b,
        x b = x ⟨b.1, 0⟩ - offset ⟨b.1, 0⟩ + offset b} ≃
      ({i : Fin s // i ≠ root.1} → Position) where
  toFun x i := x.val ⟨i, 0⟩ - offset ⟨i, 0⟩
  invFun t := by
    classical
    let anchor (i : Fin s) := if hi : i = root.1 then -offset root else t ⟨i, hi⟩
    refine ⟨fun b => anchor b.1 + offset b, ?_, ?_⟩
    · simp [anchor]
    · intro b
      rw [add_sub_cancel_right]
  left_inv x := by
    classical
    apply Subtype.ext
    funext b
    change (if hi : b.1 = root.1 then -offset root else
      x.val ⟨b.1, 0⟩ - offset ⟨b.1, 0⟩) + offset b = x.val b
    by_cases hi : b.1 = root.1
    · have hr := x.property.2 root
      rw [x.property.1] at hr
      have ha : -offset root = x.val ⟨root.1, 0⟩ - offset ⟨root.1, 0⟩ := by
        calc
          -offset root = (x.val ⟨root.1, 0⟩ - offset ⟨root.1, 0⟩ + offset root) -
              offset root := by rw [← hr, zero_sub]
          _ = _ := add_sub_cancel_right _ _
      rw [dite_eq_left hi, ha, ← hi]
      exact (x.property.2 b).symm
    · rw [dite_eq_right hi]
      exact (x.property.2 b).symm
  right_inv t := by
    classical
    funext i
    change (if hi : i.val = root.1 then -offset root else t ⟨i, hi⟩) +
      offset ⟨i.val, 0⟩ - offset ⟨i.val, 0⟩ = t i
    rw [dite_eq_right i.property, add_sub_cancel_right]

/-- With one input vertex the anchor determined by the rooted probe
leaves no lattice summation. -/
noncomputable def planeTopPinnedPlacement_one {degree : Fin 1 → ℕ}
    (offset : PlaneSlot degree → Position) (root : PlaneSlot degree) :
    Unique {x : PlaneSlot degree → Position //
      x root = 0 ∧ ∀ b, x b = x ⟨b.1, 0⟩ - offset ⟨b.1, 0⟩ + offset b} := by
  let rootWord : {x : PlaneSlot degree → Position //
      x root = 0 ∧ ∀ b, x b = x ⟨b.1, 0⟩ - offset ⟨b.1, 0⟩ + offset b} :=
    ⟨fun b => -offset root + offset b, by simp, fun b => by rw [add_sub_cancel_right]⟩
  refine ⟨⟨rootWord⟩, fun x => (planeTopPinnedPlacementEquiv offset root).injective ?_⟩
  funext i
  exact (i.property (Subsingleton.elim _ _)).elim

/-- With two input vertices the remaining anchor is exactly one
lattice translation. -/
noncomputable def planeTopPinnedPlacement_two {degree : Fin 2 → ℕ}
    (offset : PlaneSlot degree → Position) (root : PlaneSlot degree) :
    {x : PlaneSlot degree → Position //
      x root = 0 ∧ ∀ b, x b = x ⟨b.1, 0⟩ - offset ⟨b.1, 0⟩ + offset b} ≃ Position := by
  let other : {i : Fin 2 // i ≠ root.1} := ⟨1 - root.1, by
    rcases Fin.eq_zero_or_eq_succ root.1 with h | ⟨i, h⟩
    · rw [h]
      decide
    · have hi : i = 0 := Subsingleton.elim _ _
      rw [hi] at h
      rw [h]
      decide⟩
  have hother (x : {i : Fin 2 // i ≠ root.1}) : x = other := by
    apply Subtype.ext
    have hx := x.property
    have ho := other.property
    have neq (i j : Fin 2) (hn : i ≠ j) : i.val ≠ j.val :=
      fun h => hn (Fin.ext h)
    exact Fin.ext (by
      have := neq x.val root.1 hx
      have := neq other.val root.1 ho
      have := x.val.isLt
      have := other.val.isLt
      have := root.1.isLt
      omega)
  exact (planeTopPinnedPlacementEquiv offset root).trans
    { toFun := fun f => f other
      invFun := fun t _ => t
      left_inv := fun f => funext fun x => congrArg f (hother x).symm
      right_inv := fun _ => rfl }

/-- When the contracted data have been transported by each vertex
permutation, its signature and the shuffled signature compose to the
signature on the transported word. The resulting sum pays exactly
the vertex factorial. -/
theorem planeTopSignedPermutation_average {m n : ℕ}
    (insert : Equiv.Perm (Fin m) → Equiv.Perm (Fin n)) (F : Equiv.Perm (Fin n) → ℂ) :
    ((m.factorial : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign (insert σ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          F (insert σ * τ)) =
    ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℂ) * F τ := by
  have h (σ : Equiv.Perm (Fin m)) :
      (∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign (insert σ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          F (insert σ * τ)) =
        ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℂ) * F τ := by
    apply Fintype.sum_equiv (Equiv.mulLeft (insert σ))
    intro τ
    change _ = ((Equiv.Perm.sign (insert σ * τ) : ℤ) : ℂ) * F (insert σ * τ)
    simp only [map_mul, Units.val_mul, Int.cast_mul]
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

end TiltedIsing.Impl.Reference.GMT17Native
