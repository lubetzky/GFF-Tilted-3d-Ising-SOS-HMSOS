-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopDoublePairReadout
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopFlatQuartic
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopCanonicalSectors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourSummability
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrderedSelections
import Mathlib.Tactic

/-! # Relative displacement and ordered selections at two plaquettes -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- Flatten the two plaquettes in vertex order. -/
def planeTopPairIndex : PlaneSlot (fun _ : Fin 2 => 1) ≃ Fin 8 :=
  (Equiv.sigmaEquivProd (Fin 2) (Fin 4)).trans finProdFinEquiv

private theorem planeTopPairIndex_slots :
    (planeSlots (fun _ : Fin 2 => 1)).map planeTopPairIndex = List.finRange 8 := by
  decide

/-- The displacements in the unpinned two-plaquette word. -/
def planeTopPairPosition (t : Position) (i : Fin 8) : Position :=
  let b := planeTopPairIndex.symm i
  if b.1 = 0 then plaquetteOffset b.2 else plaquetteOffset b.2 + t

/-- The two owners of a fast pair are read from its flat slot indices. -/
def planeTopPairOwner (i : Fin 8) : Fin 2 :=
  (planeTopPairIndex.symm i).1

/-- Product of two lines with the disconnected contribution removed. -/
noncomputable def planeTopPairProduct (t : Position) (a b c d : Fin 8) : ℂ :=
  if planeTopPairOwner a = planeTopPairOwner b ∧ planeTopPairOwner c = planeTopPairOwner d
  then 0 else
    planeTopPhysicalLine (planeTopPairPosition t a - planeTopPairPosition t b) *
      planeTopPhysicalLine (planeTopPairPosition t c - planeTopPairPosition t d)

/-- The three pairings in the order of the fast slots. -/
noncomputable def planeTopPairPfaffian (t : Position) (f : List (Fin 8)) : ℂ :=
  let a := f.getD 0 0
  let b := f.getD 1 0
  let c := f.getD 2 0
  let d := f.getD 3 0
  planeTopPairProduct t a b c d - planeTopPairProduct t a c b d + planeTopPairProduct t a d b c

/-- The signed color coefficient of an ordered retained list
in the unpinned two-plaquette word. -/
def planeTopPairExternal (e : Fin 4 → Fin 8) (t : Position) : ℤ :=
  planeTopFlatSign e * planeTopQuarticColorEnumeration (planeTopPairPosition t ∘ e)

/-- The flat term at a fixed translation after both color sums. -/
noncomputable def planeTopPairFlatTerm (e : Fin 4 ↪ Fin 8) (t : Position) : ℂ :=
  (planeTopPairExternal e t : ℂ) * planeTopPairPfaffian t (planeTopFlatFast e)

private def pairTranslationEquiv : Position ≃ (Fin 1 → Position) where
  toFun t _ := t
  invFun t := t 0
  left_inv _ := rfl
  right_inv t := funext fun j => congrArg t (Subsingleton.elim _ _)

private theorem pairPosition_eq (t : Position) (i : PlaneSlot (fun _ : Fin 2 => 1)) :
    planeTopPairPosition t (planeTopPairIndex i) = Fin.cases 0 (pairTranslationEquiv t) i.1 +
      planeTopPlaquetteOffsets 1 i := by
  simp only [planeTopPairPosition, Equiv.symm_apply_apply, planeTopPlaquetteOffsets]
  obtain ⟨j, k⟩ := i
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [ite_true, Fin.cases_zero, zero_add]
  · rw [ite_eq_right (Fin.succ_ne_zero _), Fin.cases_succ]
    exact add_comm _ _

private theorem planeTopPair_color_reindexed
    (e : Fin 4 ↪ PlaneSlot (fun _ : Fin 2 => 1)) (t : Position) :
    (∑ c : PlaneSlot (fun _ : Fin 2 => 1) → Fin 4,
      planeTopContourTerm (planeCovariance 0 0) (planeTopPlaquetteOffsets 1)
        planeTopOrderedQuarticWeight (fun _ => 1)
        (⟨fun b => (planeTopRelativePositions (planeTopPlaquetteOffsets 1) (e 0)
          (pairTranslationEquiv t) b, c b), e⟩ : PlaneTopContourDatum (fun _ : Fin 2 => 1) 1)) =
      planeTopPairFlatTerm (postcomposeEmbedding planeTopPairIndex e) t := by
  classical
  let offset := planeTopPlaquetteOffsets 1
  let p := planeTopRelativePositions offset (e 0) (pairTranslationEquiv t)
  let D : PlaneWickDatum 2 1 := ⟨fun _ => 1, e, fun j => (p j.val, 0)⟩
  obtain ⟨a, b, c, d, hab⟩ := exists_list_four (planeInternalSlots D)
    (planeTopTwoQuartic_fast_length D rfl)
  have hp : ∃ t' : Fin 2 → Position, ∀ j, p j = t' j.1 + offset j :=
    (planeTopRelativePlacementEquiv offset (e 0) (pairTranslationEquiv t)).property.2
  change (∑ c : PlaneSlot (fun _ : Fin 2 => 1) → Fin 4,
    planeTopContourTerm (planeCovariance 0 0) offset planeTopOrderedQuarticWeight (fun _ => 1)
      (⟨fun j => (p j, c j), e⟩ : PlaneTopContourDatum (fun _ : Fin 2 => 1) 1)) = _
  have hpair := planeTopContourTwoPairs_colorSum (m := 1) (degree := fun _ : Fin 2 => 1)
    offset p e hp planeTopOrderedQuarticWeight a b c d hab
  rw [hpair]
  dsimp only
  rw [planeTopOrderedQuarticWeight_sum_colors _ (sub_self _)]
  have ht (i : PlaneSlot (fun _ : Fin 2 => 1)) :
      p i = planeTopPairPosition t (planeTopPairIndex i) -
        planeTopPairPosition t (planeTopPairIndex (e 0)) := by
    rw [pairPosition_eq, pairPosition_eq]
    rfl
  have hsub (i j : PlaneSlot (fun _ : Fin 2 => 1)) :
      p i - p j = planeTopPairPosition t (planeTopPairIndex i) -
        planeTopPairPosition t (planeTopPairIndex j) := by rw [ht, ht]; abel
  have hc : (fun i => p (e i)) =
      (fun i => (planeTopPairPosition t ∘ planeTopPairIndex ∘ e) i +
        (-planeTopPairPosition t (planeTopPairIndex (e 0)))) := by
    funext i
    exact (ht _).trans (sub_eq_add_neg _ _)
  rw [hc, planeTopQuarticColorEnumeration_translate,
    planeExternalSign_eq_flat D planeTopPairIndex planeTopPairIndex_slots]
  simp_rw [hsub]
  have hf := planeInternalSlots_map_flat D planeTopPairIndex planeTopPairIndex_slots
  rw [hab] at hf
  change [planeTopPairIndex a, planeTopPairIndex b, planeTopPairIndex c, planeTopPairIndex d] =
    planeTopFlatFast (planeTopPairIndex ∘ e) at hf
  rw [planeTopPairFlatTerm, planeTopPairExternal, Int.cast_mul, planeTopPairPfaffian]
  have he : (postcomposeEmbedding planeTopPairIndex e : Fin 4 → Fin 8) =
      planeTopPairIndex ∘ e := rfl
  simp only [he, ← hf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, planeTopPairProduct, planeTopPairOwner, Equiv.symm_apply_apply]
  rfl

/-- The two-plaquette contour sum in one relative coordinate and flat
slot indices, after restoring all the colors. -/
theorem planeTopPairContour_tsum_eq_flat :
    (∑' q : PlaneTopContourDatum (fun _ : Fin 2 => 1) 1,
      planeTopContourTerm (planeCovariance 0 0) (planeTopPlaquetteOffsets 1)
        planeTopOrderedQuarticWeight (fun _ => 1) q) =
    ∑ e : Fin 4 ↪ Fin 8, ∑' t : Position, planeTopPairFlatTerm e t := by
  classical
  have hs := (planeTopContourTwoPlaquettes_norm_summable (planeTopPlaquetteOffsets 1)
    planeTopOrderedQuarticWeight planeTopOrderedQuarticWeight_zero_of_unpinned
    1 planeTopOrderedQuarticWeight_norm_le).of_norm
  rw [planeTopContour_tsum_eq_relative _ _ _ planeTopOrderedQuarticWeight_zero_of_unpinned hs]
  apply Fintype.sum_equiv (postcomposeEmbedding planeTopPairIndex)
  intro e
  rw [← pairTranslationEquiv.tsum_eq]
  exact tsum_congr (planeTopPair_color_reindexed e)

/-- The external factorial cancels the multiplicity of retained-slot
orders at each translation, preserving the signs of the fast pairs. -/
theorem planeTopPairContour_sorted :
    ((24 : ℂ)⁻¹ *
      ∑' q : PlaneTopContourDatum (fun _ : Fin 2 => 1) 1,
        planeTopContourTerm (planeCovariance 0 0) (planeTopPlaquetteOffsets 1)
          planeTopOrderedQuarticWeight (fun _ => 1) q) =
    ∑ S : {S : Finset (Fin 8) // S.card = 4}, ∑' t : Position,
      planeTopPairFlatTerm (planeTopSortedSelection S) t := by
  rw [planeTopPairContour_tsum_eq_flat]
  let F (e : Fin 4 ↪ Fin 8) := ∑' t : Position, planeTopPairFlatTerm e t
  change (((Nat.factorial 4) : ℂ)⁻¹ * (∑ e, F e)) = _
  apply planeTopOrderedSelection_average_of_invariant
  intro e σ
  apply tsum_congr
  intro t
  simp only [planeTopPairFlatTerm, planeTopPairExternal, Int.cast_mul]
  exact planeTopFlatQuartic_invariant planeTopPairIndex planeTopPairIndex_slots
    (planeTopPairPosition t) (planeTopPairPfaffian t) e σ

end TiltedIsing.Impl.Reference.GMT17Native
