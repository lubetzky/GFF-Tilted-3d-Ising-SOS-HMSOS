-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourWeightedSelection
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOutputOrder
import Mathlib.Tactic

/-! # Nested signed fast selections of an inherited contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The directed block determinant on the original physical sites. -/
@[expose] noncomputable def printedPreparedDirectedPhysicalDet {p : ℕ}
    (L : Position → Position → ℂ) (B W : Fin p → Position) : ℂ :=
  (Matrix.of fun i j =>
    if chartSiteParity (B i) = 0 ∧ chartSiteParity (W j) = 1 then L (B i) (W j) else 0).det

/-- A directed determinant followed by a weight on the retained word,
summed over the signed orders of the input word. The normalizing factor
accounts for the fast orders alone. -/
@[expose] noncomputable def printedPreparedContourOrderedFastSum {p N M : ℕ}
    (h : p + p + N = M) (L : Position → Position → ℂ) (x : Fin M → Position)
    (G : (Fin N → Position) → ℂ) : ℂ :=
  (pairNormalization p / (p.factorial : ℂ)^2) *
    ∑ σ : Equiv.Perm (Fin M), (Equiv.Perm.sign σ : ℂ) *
      (printedPreparedDirectedPhysicalDet L
          (fun i => x (σ (Fin.cast h (Fin.castAdd N (Fin.castAdd p i)))))
          (fun j => x (σ (Fin.cast h (Fin.castAdd N (Fin.natAdd p j))))) *
        G (fun i => x (σ (Fin.cast h (Fin.natAdd (p + p) i)))))

/-- The signed physical Pfaffian of the fast complement of an ordered
retained embedding. The empty complement is excluded from the fast sector. -/
@[expose] noncomputable def printedPreparedContourUnaryWeight {m d : ℕ}
    (L : Position → Position → ℂ) (x : Fin (2 * (m + 1)) → Position)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m)) : ℂ :=
  let A : PlaneWickDatum 1 d := ⟨fun _ => m, R, fun _ => (0, 0)⟩
  let fast := planeInternalSlots A
  if fast.isEmpty then 0 else planeExternalSign A *
    planePfaffian (fun i j => L (x i.2) (x j.2)) fast.length fast

/-- With a nonempty fast block, the normalized sum of directed
determinants restores the signed Pfaffian on each retained embedding.
The test on the retained tuple may itself perform another contraction. -/
theorem printedPreparedContour_orderedFastSum_eq_selection
    (L : Position → Position → ℂ) (hskew : ∀ x y, L x y = -L y x)
    (hsame : ∀ x y, chartSiteParity x = chartSiteParity y → L x y = 0)
    {m d p : ℕ} (hp : 0 < p) (h : p + p + 2 * (d + 1) = 2 * (m + 1))
    (x : Fin (2 * (m + 1)) → Position) (G : (Fin (2 * (d + 1)) → Position) → ℂ) :
    printedPreparedContourOrderedFastSum h L x G =
      ∑ R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m),
        printedPreparedContourUnaryWeight L x R * G (fun i => x (R i).2) := by
  classical
  let N := 2 * (d + 1)
  let degree : Fin 1 → ℕ := fun _ => m
  let l := planeSlots degree
  have hSlots : l.map (oneContourIndex m) = List.finRange (2 * (m + 1)) :=
    oneContourIndex_slots m
  have hl : l.length = p + p + N := by
    have he := congrArg List.length hSlots
    rwa [List.length_map, List.length_finRange, ← h] at he
  let Y (i : Fin (p + p + N)) := l.get (Fin.cast hl.symm i)
  have hY (i : Fin (p + p + N)) : (Y i).2 = Fin.cast h i := by
    have hi : i.val < (List.finRange (2 * (m + 1))).length := by
      rw [List.length_finRange, ← h]
      exact i.isLt
    have hl' : i.val < (l.map (oneContourIndex m)).length := by rwa [hSlots]
    have he := congrArg (fun l : List (Fin (2 * (m + 1))) => l[i.val]?) hSlots
    rw [List.getElem?_eq_getElem hl', List.getElem?_eq_getElem hi] at he
    apply Fin.ext
    simpa only [Y, oneContourIndex, List.getElem_map, List.getElem_finRange,
      List.get_eq_getElem, Fin.val_cast, Equiv.coe_fn_mk] using
        congrArg Fin.val (Option.some.inj he)
  let E := (finCongr h).permCongr
  let W (σ : Equiv.Perm (Fin (2 * (m + 1)))) :=
    printedPreparedDirectedPhysicalDet L
      (fun i : Fin p => x (σ (Fin.cast h (Fin.castAdd N (Fin.castAdd p i)))))
      (fun j : Fin p => x (σ (Fin.cast h (Fin.castAdd N (Fin.natAdd p j))))) *
      G (fun i : Fin N => x (σ (Fin.cast h (Fin.natAdd (p + p) i))))
  let W' (σ : Equiv.Perm (Fin (p + p + N))) :=
    printedPreparedDirectedPhysicalDet L
      (fun i : Fin p => x (Y (σ (Fin.castAdd N (Fin.castAdd p i)))).2)
      (fun j : Fin p => x (Y (σ (Fin.castAdd N (Fin.natAdd p j)))).2) *
      G (fun i : Fin N => x (Y (σ (Fin.natAdd (p + p) i))).2)
  have hPerm (σ : Equiv.Perm (Fin (p + p + N))) : W' σ = W (E σ) := by
    have hE (i : Fin (p + p + N)) : E σ (Fin.cast h i) = Fin.cast h (σ i) := by
      simp only [E, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_refl]
      rfl
    simp only [W, W', hY, hE]
  have hsum : (∑ σ, (Equiv.Perm.sign σ : ℂ) * W σ) =
      ∑ σ, (Equiv.Perm.sign σ : ℂ) * W' σ := by
    symm
    apply Fintype.sum_equiv E
    intro σ
    rw [hPerm]
    change _ * _ = (Equiv.Perm.sign ((finCongr h).permCongr σ) : ℂ) * _
    rw [Equiv.Perm.sign_permCongr]
  change (pairNormalization p / (p.factorial : ℂ)^2) *
    (∑ σ, (Equiv.Perm.sign σ : ℂ) * W σ) = _
  rw [hsum]
  refine (printedPreparedContour_physicalDet_weighted_eq_orderedSelection
    L hskew hsame degree hl (fun i => x i.2) (fun R => G (fun i => x (R i).2))).trans ?_
  refine Finset.sum_congr rfl fun R _ => ?_
  let A : PlaneWickDatum 1 d := ⟨degree, R, fun _ => (0, 0)⟩
  let fast := planeInternalSlots A
  have hLen := barePrinted_slotLength A
  change l.length = fast.length + N at hLen
  have hpos : 0 < fast.length := by omega
  have hne : fast.isEmpty = false := by
    cases hf : fast with
    | nil => simp only [hf, List.length_nil] at hpos; omega
    | cons i tail => rfl
  change _ = (if fast.isEmpty then 0 else planeExternalSign A * _) * _
  rw [hne]
  rfl

/-- Two nonempty fast blocks are matched on the successive retained words.
The second Pfaffian sees the original sites surviving the first selection,
and the final test sees the original sites surviving both. -/
theorem printedPreparedContour_nestedFastSum_eq_selection
    (L₀ L₁ : Position → Position → ℂ)
    (hskew₀ : ∀ x y, L₀ x y = -L₀ y x)
    (hsame₀ : ∀ x y, chartSiteParity x = chartSiteParity y → L₀ x y = 0)
    (hskew₁ : ∀ x y, L₁ x y = -L₁ y x)
    (hsame₁ : ∀ x y, chartSiteParity x = chartSiteParity y → L₁ x y = 0)
    {e m d p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h₀ : p + p + 2 * (m + 1) = 2 * (e + 1))
    (h₁ : q + q + 2 * (d + 1) = 2 * (m + 1))
    (x : Fin (2 * (e + 1)) → Position) (G : (Fin (2 * (d + 1)) → Position) → ℂ) :
    let X (R : Fin (2 * (m + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e))
        (i : Fin (2 * (m + 1))) := x (R i).2
    printedPreparedContourOrderedFastSum h₀ L₀ x
      (fun y => printedPreparedContourOrderedFastSum h₁ L₁ y G) =
      ∑ R : Fin (2 * (m + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e),
        ∑ S : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m),
          (printedPreparedContourUnaryWeight L₀ x R * printedPreparedContourUnaryWeight L₁ (X R) S) *
            G (fun i => X R (S i).2) := by
  intro X
  rw [printedPreparedContour_orderedFastSum_eq_selection L₀ hskew₀ hsame₀ hp]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [printedPreparedContour_orderedFastSum_eq_selection L₁ hskew₁ hsame₁ hq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => (mul_assoc _ _ _).symm

end TiltedIsing.Impl.Reference.GMT17Printed
