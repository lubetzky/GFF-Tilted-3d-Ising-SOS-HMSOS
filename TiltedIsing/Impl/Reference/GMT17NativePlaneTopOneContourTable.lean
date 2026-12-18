-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopCanonicalSextic
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopCanonicalCoordinates
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopFlatSlots
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopExternalProbeColors
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSigns
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourSummability
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSinglePairReadout
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopKineticPermutation
import Mathlib.Tactic

/-! # One-contour canonical sums in displacement coordinates -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private def oneContourIndex (d : ℕ) :
    PlaneSlot (fun _ : Fin 1 => d) ≃ Fin (2 * (d + 1)) where
  toFun b := b.2
  invFun b := ⟨0, b⟩
  left_inv := fun ⟨i, b⟩ => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  right_inv := fun _ => rfl

private theorem oneContourIndex_slots (d : ℕ) :
    (planeSlots (fun _ : Fin 1 => d)).map (oneContourIndex d) = List.finRange (2 * (d + 1)) := by
  simp only [planeSlots, List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_map]
  exact List.map_id' _

private def postcomposeEmbedding {α β γ : Type*} (E : β ≃ γ) : (α ↪ β) ≃ (α ↪ γ) where
  toFun e := e.trans E.toEmbedding
  invFun e := e.trans E.symm.toEmbedding
  left_inv _ := Function.Embedding.ext fun _ => E.symm_apply_apply _
  right_inv _ := Function.Embedding.ext fun _ => E.apply_symm_apply _

/-- The canonical one-contour sum reduces to a finite sum of its
external color weight times the signed fast displacement line. -/
theorem planeTopOneContour_tsum_eq_flat {m : ℕ}
    (site : Fin (2 * (m + 2)) → Position) (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hw : ∀ w, (w 0).1 ≠ 0 → weight w = 0) :
    (∑' q : PlaneTopContourDatum (fun _ : Fin 1 => m + 1) m,
      planeTopContourTerm (planeCovariance 0 0) (fun b => site b.2) weight (fun _ => 1) q) =
    ∑ e : Fin (2 * (m + 1)) ↪ Fin (2 * (m + 2)),
      let x := (planeTopFlatFast e).getD 0 0
      let y := (planeTopFlatFast e).getD 1 0
      (planeTopFlatSign e : ℂ) *
        (∑ c : Fin (2 * (m + 1)) → Fin 4,
          weight (fun i => (site (e i) - site (e 0), c i)) *
            ∏ i, constantSiteVector (site (e i) - site (e 0)) (c i)) *
        planeTopPhysicalLine (site x - site y) := by
  classical
  let d : Fin 1 → ℕ := fun _ => m + 1
  let E := oneContourIndex (m + 1)
  let offset : PlaneSlot d → Position := fun b => site b.2
  have hs := (planeTopContourOne_norm_summable (m := m) (planeCovariance 0 0) offset weight hw).of_norm
  rw [planeTopContour_tsum_eq_relative _ offset weight hw hs]
  apply Fintype.sum_equiv (postcomposeEmbedding E)
  intro e
  let t : Fin 0 → Position := Fin.elim0
  let pos := planeTopRelativePositions offset (e 0) t
  have ht : ∀ t' : Fin 0 → Position, t' = t := fun t' => funext fun i => Fin.elim0 i
  rw [tsum_eq_single t (fun t' ht' => (ht' (ht t')).elim)]
  change (∑ c : PlaneSlot d → Fin 4, planeTopContourTerm (planeCovariance 0 0) offset weight
    (fun _ => 1) (⟨fun b => (pos b, c b), e⟩ : PlaneTopContourDatum d m)) = _
  let D : PlaneWickDatum 1 m := ⟨d, e, fun j => (pos j.val, 0)⟩
  have hlen := (planeSlots_perm_selected D).length_eq
  have hN := congrArg List.length (oneContourIndex_slots (m + 1))
  simp only [List.length_map, List.length_finRange] at hN
  change (planeSlots d).length = _ at hN
  change (planeSlots d).length = (List.ofFn (fun i => e i) ++ planeInternalSlots D).length at hlen
  rw [hN, List.length_append, List.length_ofFn] at hlen
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp
    (show (planeInternalSlots D).length = 2 by omega)
  have hpos : ∃ t' : Fin 1 → Position, ∀ j, pos j = t' j.1 + offset j :=
    (planeTopRelativePlacementEquiv offset (e 0) t).property.2
  rw [planeTopContourOnePair_colorSum offset pos e hpos weight a b hab]
  dsimp only
  have hf := planeInternalSlots_map_flat D E (oneContourIndex_slots (m + 1))
  rw [hab] at hf
  change [E a, E b] = planeTopFlatFast (E ∘ e) at hf
  have hσ := planeExternalSign_eq_flat D E (oneContourIndex_slots (m + 1))
  have hp (j : PlaneSlot d) : pos j = site (E j) - site (E (e 0)) := by
    unfold pos planeTopRelativePositions
    rw [show j.1 = 0 from Subsingleton.elim _ _, show (e 0).1 = 0 from Subsingleton.elim _ _]
    simp only [Fin.cases_zero, zero_add]
    rfl
  have hp' : pos a - pos b = site (E a) - site (E b) := by rw [hp, hp]; abel
  rw [hp', hσ]
  simp_rw [hp]
  change _ = (planeTopFlatSign (E ∘ e) : ℂ) * _ *
    planeTopPhysicalLine (site ((planeTopFlatFast (E ∘ e)).getD 0 0) -
      site ((planeTopFlatFast (E ∘ e)).getD 1 0))
  rw [← hf]
  rfl

private def kineticFlatExternal (e : Fin 2 → Fin 4) : Position :=
  plaquetteOffset (e 0) - plaquetteOffset (e 1)

private def kineticFlatFast (e : Fin 2 → Fin 4) : Position :=
  plaquetteOffset ((planeTopFlatFast e).getD 0 0) -
    plaquetteOffset ((planeTopFlatFast e).getD 1 0)

private def kineticFlatCount (e : Fin 2 → Fin 4) : ℤ :=
  if (kineticFlatFast e).1 % 2 = (kineticFlatFast e).2 % 2 then 0
  else planeTopFlatSign e * (kineticFlatExternal e).1 * (kineticFlatFast e).1

private theorem kineticFlatCount_sum :
    (∑ e : Fin 2 → Fin 4, if Function.Injective e then kineticFlatCount e else 0) = 4 := by
  decide

private theorem kineticFlat_cases (e : Fin 2 ↪ Fin 4) :
    (kineticFlatExternal e).1 = 0 ∨
      (kineticFlatFast e).1 % 2 = (kineticFlatFast e).2 % 2 ∨
      kineticFlatFast e = e₁ ∨ kineticFlatFast e = -e₁ := by
  let P (f : Fin 2 → Fin 4) :=
    (kineticFlatExternal f).1 = 0 ∨
      (kineticFlatFast f).1 % 2 = (kineticFlatFast f).2 % 2 ∨
      kineticFlatFast f = e₁ ∨ kineticFlatFast f = -e₁
  exact (show ∀ f, Function.Injective f → P f by decide) e e.injective

private theorem kineticFlat_term (e : Fin 2 ↪ Fin 4) :
    (planeTopFlatSign e : ℂ) * ((kineticFlatExternal e).1 : ℂ) *
      planeTopPhysicalLine (kineticFlatFast e) =
    (kineticFlatCount e : ℂ) * planeTopPhysicalLine e₁ := by
  unfold kineticFlatCount
  rcases kineticFlat_cases e with h | h | h | h
  · simp [h]
  · simp [h, topPhysicalLine_zero_of_same_parity _ h]
  · have hp : e₁.1 % 2 ≠ e₁.2 % 2 := by decide
    rw [h, ite_eq_right hp]
    simp [e₁]
  · have hp : (-e₁).1 % 2 ≠ (-e₁).2 % 2 := by decide
    rw [h, ite_eq_right hp, planeTopPhysicalLine_neg]
    push_cast
    norm_num [e₁]

/-- The exact kinetic coefficient of the plane readout has the signed
one-plaquette displacement table and the bare activity `-1/16`. -/
theorem planeTopLinearRatioCoeff_eq_kineticTable :
    planeTopLinearRatioCoeff = (-1 / 16 : ℂ) * (topKineticSignTable.map (fun dc =>
      (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum := by
  classical
  rw [planeTopLinearRatioCoeff_eq_canonical]
  change (-1 / 32 : ℂ) * (∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 1) 0,
    planeTopContourTerm (planeCovariance 0 0) (fun b => plaquetteOffset b.2)
      planeTopOrderedKineticWeight (fun _ => 1) q) = _
  rw [planeTopOneContour_tsum_eq_flat (m := 0) plaquetteOffset planeTopOrderedKineticWeight
    planeTopOrderedKineticWeight_zero_of_unpinned]
  have hcolor (e : Fin 2 ↪ Fin 4) :
      (∑ c : Fin 2 → Fin 4,
        planeTopOrderedKineticWeight (fun i => (plaquetteOffset (e i) - plaquetteOffset (e 0), c i)) *
          ∏ i, constantSiteVector (plaquetteOffset (e i) - plaquetteOffset (e 0)) (c i)) =
        ((kineticFlatExternal e).1 : ℂ) := by
    rw [planeTopOrderedKineticWeight_sum_colors _ (sub_self _), neg_sub]
    rfl
  dsimp only
  simp_rw [hcolor]
  change (-1 / 32 : ℂ) * (∑ e : Fin 2 ↪ Fin 4, (planeTopFlatSign e : ℂ) *
    ((kineticFlatExternal e).1 : ℂ) * planeTopPhysicalLine (kineticFlatFast e)) = _
  simp_rw [kineticFlat_term]
  rw [← Finset.sum_mul, ← Int.cast_sum]
  have hc : (∑ e : Fin 2 ↪ Fin 4, kineticFlatCount e) = 4 := by
    calc
      _ = ∑ e : {f : Fin 2 → Fin 4 // Function.Injective f}, kineticFlatCount e.val :=
        Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _).symm _ _ (fun _ => rfl)
      _ = ∑ e ∈ Finset.univ.filter Function.Injective, kineticFlatCount e :=
        (Finset.sum_subtype _ (by simp) _).symm
      _ = _ := by rw [Finset.sum_filter]; exact kineticFlatCount_sum
  rw [hc, topKineticSignTable_eq]
  have h : planeTopPhysicalLine (-1, 0) = -planeTopPhysicalLine e₁ :=
    planeTopPhysicalLine_neg e₁
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_neg, Int.cast_one, neg_one_mul, add_zero, h, neg_neg]
  push_cast
  ring

end TiltedIsing.Impl.Reference.GMT17Native
