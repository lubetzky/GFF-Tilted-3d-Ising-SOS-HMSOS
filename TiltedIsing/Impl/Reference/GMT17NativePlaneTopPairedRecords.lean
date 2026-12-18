-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairParity
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairParity
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSigns
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSexticTable
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSingleCross
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrderedSelections
import Mathlib.Tactic

/-! # Finite paired records after summing the relative translation

Each one-cross contribution vanishes by inversion in its own parity
class. The two-cross records preserve their signed displacement and
their multiplicity.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private def pairBase (i : Fin 8) : Position := plaquetteOffset (planeTopPairIndex.symm i).2

private def crossShift (i j : Fin 8) : Position :=
  if planeTopPairOwner i = 0 then pairBase i - pairBase j else pairBase j - pairBase i

private def crossSign (i : Fin 8) : ℤ :=
  if planeTopPairOwner i = 0 then 1 else -1

private theorem pair_same_displacement (t : Position) (a b : Fin 8)
    (h : planeTopPairOwner a = planeTopPairOwner b) :
    planeTopPairPosition t a - planeTopPairPosition t b = pairBase a - pairBase b := by
  unfold planeTopPairPosition
  change (if planeTopPairOwner a = 0 then pairBase a else pairBase a + t) -
    (if planeTopPairOwner b = 0 then pairBase b else pairBase b + t) = _
  rw [h]
  split_ifs <;> abel

private theorem pair_cross_line (t : Position) (a b : Fin 8)
    (h : planeTopPairOwner a ≠ planeTopPairOwner b) :
    planeTopPhysicalLine (planeTopPairPosition t a - planeTopPairPosition t b) =
      (crossSign a : ℂ) * planeTopPhysicalLine (crossShift a b - t) := by
  change planeTopPhysicalLine
    ((if planeTopPairOwner a = 0 then pairBase a else pairBase a + t) -
      (if planeTopPairOwner b = 0 then pairBase b else pairBase b + t)) = _
  by_cases ha : planeTopPairOwner a = 0
  · have hb : planeTopPairOwner b ≠ 0 := fun hb => h (ha.trans hb.symm)
    simp only [ha, hb, ite_true, ite_false, crossSign, crossShift, Int.cast_one, one_mul]
    congr 1
    abel
  · have hb : planeTopPairOwner b = 0 := by
      have ha₁ : planeTopPairOwner a = 1 := Fin.eq_of_val_eq (by
        have hlt := (planeTopPairOwner a).isLt
        have hne : (planeTopPairOwner a).val ≠ 0 := fun hz => ha (Fin.eq_of_val_eq hz)
        omega)
      have hb₁ : planeTopPairOwner b ≠ 1 := fun hb => h (ha₁.trans hb.symm)
      apply Fin.eq_of_val_eq
      have hlt := (planeTopPairOwner b).isLt
      have hne : (planeTopPairOwner b).val ≠ 1 := fun hz => hb₁ (Fin.eq_of_val_eq hz)
      omega
    simp only [ha, hb, ite_true, ite_false, crossSign, crossShift, Int.cast_neg,
      Int.cast_one, neg_one_mul]
    rw [← planeTopPhysicalLine_neg]
    congr 1
    abel

private abbrev PairRecord := (Position × Position) × ℤ

private noncomputable def pairRecordValue (p : PairRecord) : ℂ :=
  (p.2 : ℂ) * ∑' t, planeTopCorrelationTerm p.1.1 p.1.2 t

private def pairTermRecord (e : Fin 4 → Fin 8) (r : Position)
    (g : ℤ) (a b c d : Fin 8) : Option PairRecord :=
  let A := crossShift a b
  let B := crossShift c d
  let z := g * planeTopPairExternal e r * crossSign a * crossSign c
  if planeTopPairOwner a ≠ planeTopPairOwner b ∧ planeTopPairOwner c ≠ planeTopPairOwner d ∧
      oddSite (A - r) ∧ oddSite (B - r) ∧ z ≠ 0 then
    some (canonicalCorrelation r A B, z)
  else none

private theorem pairTerm_hasSum (e : Fin 4 → Fin 8) (g : ℤ) (a b c d : Fin 8) :
    HasSum (fun t : Position =>
      (g * planeTopPairExternal e t : ℤ) * planeTopPairProduct t a b c d)
      (∑ r : Fin 4, (pairTermRecord e (plaquetteOffset r) g a b c d).elim 0 pairRecordValue) := by
  let A := crossShift a b
  let B := crossShift c d
  let f (r : Position) : ℂ := (g * planeTopPairExternal e r : ℤ)
  have hf (t : Position) : f t = f (paritySite t) :=
    congrArg (fun z : ℤ => ((g * z : ℤ) : ℂ)) (planeTopPairExternal_residue e t)
  by_cases hab : planeTopPairOwner a = planeTopPairOwner b <;>
    by_cases hcd : planeTopPairOwner c = planeTopPairOwner d
  · simp only [planeTopPairProduct, hab, hcd, and_self, ite_true, mul_zero, pairTermRecord,
      ne_eq, not_true_eq_false, false_and, ite_false, Option.elim, Finset.sum_const_zero]
    exact (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0)
  · simp only [pairTermRecord, ne_eq, hab, not_true_eq_false, false_and, ite_false, Option.elim,
      Finset.sum_const_zero]
    have h := planeTopSingleCross_hasSum_zero B (fun r =>
        f r * planeTopPhysicalLine (pairBase a - pairBase b) * (crossSign c : ℂ))
    refine h.congr_fun fun t => ?_
    change f t * planeTopPairProduct t a b c d = _
    rw [planeTopPairProduct, ite_eq_right (fun h => hcd h.2),
      pair_same_displacement t a b hab, pair_cross_line t c d hcd, hf]
    dsimp only [B, paritySite]
    ring
  · simp only [pairTermRecord, ne_eq, hcd, not_true_eq_false, false_and, and_false, ite_false,
      Option.elim, Finset.sum_const_zero]
    have h := planeTopSingleCross_hasSum_zero A (fun r =>
        f r * (crossSign a : ℂ) * planeTopPhysicalLine (pairBase c - pairBase d))
    refine h.congr_fun fun t => ?_
    change f t * planeTopPairProduct t a b c d = _
    rw [planeTopPairProduct, ite_eq_right (fun h => hab h.1),
      pair_cross_line t a b hab, pair_same_displacement t c d hcd, hf]
    dsimp only [A, paritySite]
    ring
  · let F (r : Position) := f r * (crossSign a : ℂ) * (crossSign c : ℂ)
    have h := planeTopTwoCross_hasSum_correlation A B F
    have hval (r : Fin 4) :
        F (plaquetteOffset r) * (∑' t,
          planeTopCorrelationTerm (canonicalCorrelation (plaquetteOffset r) A B).1
            (canonicalCorrelation (plaquetteOffset r) A B).2 t) =
        (pairTermRecord e (plaquetteOffset r) g a b c d).elim 0 pairRecordValue := by
      let x := plaquetteOffset r
      let z := g * planeTopPairExternal e x * crossSign a * crossSign c
      have hz : F x = (z : ℂ) := by simp only [F, f, z, Int.cast_mul]
      change _ = (pairTermRecord e x g a b c d).elim 0 pairRecordValue
      rw [hz]
      simp only [pairTermRecord, ne_eq, hab, hcd, not_false_eq_true, true_and]
      change _ = (if oddSite (A - x) ∧ oddSite (B - x) ∧ z ≠ 0 then
        some (canonicalCorrelation x A B, z) else none).elim 0 pairRecordValue
      split_ifs with hgood
      · rfl
      · by_cases hzero : z = 0
        · simp [hzero]
        · have hbad : oddSite (A - x) = false ∨ oddSite (B - x) = false := by
            cases ha : oddSite (A - x)
            · exact Or.inl rfl
            cases hb : oddSite (B - x)
            · exact Or.inr rfl
            · exact (hgood ⟨by first | exact ha | rfl, by first | exact hb | rfl, hzero⟩).elim
          rw [planeTopCanonicalCorrelation_zero_of_even x A B hbad, mul_zero]
          rfl
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 4))) rfl (fun r _ => hval r)
    rw [hsum] at h
    refine h.congr_fun fun t => ?_
    change f t * planeTopPairProduct t a b c d = _
    rw [planeTopPairProduct, ite_eq_right (fun h => hab h.1),
      pair_cross_line t a b hab, pair_cross_line t c d hcd, hf]
    dsimp only [F, A, B]
    ring

private def pairRecords (e : Fin 4 → Fin 8) (r : Position) : List PairRecord :=
  let fast := planeTopFlatFast e
  let a := fast.getD 0 0
  let b := fast.getD 1 0
  let c := fast.getD 2 0
  let d := fast.getD 3 0
  ([(1, a, b, c, d), (-1, a, c, b, d), (1, a, d, b, c)] :
    List (ℤ × Fin 8 × Fin 8 × Fin 8 × Fin 8)).filterMap
    fun (g, i, j, k, l) => pairTermRecord e r g i j k l

private theorem pairFlatTerm_hasSum (e : Fin 4 ↪ Fin 8) :
    HasSum (planeTopPairFlatTerm e)
      (∑ r : Fin 4, ((pairRecords e (plaquetteOffset r)).map pairRecordValue).sum) := by
  let f := planeTopFlatFast e
  let a := f.getD 0 0
  let b := f.getD 1 0
  let c := f.getD 2 0
  let d := f.getD 3 0
  have hs := ((pairTerm_hasSum e 1 a b c d).add
    (pairTerm_hasSum e (-1) a c b d)).add (pairTerm_hasSum e 1 a d b c)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hs
  have ht (r : Fin 4) :
      (((pairTermRecord e (plaquetteOffset r) 1 a b c d).elim 0 pairRecordValue +
        (pairTermRecord e (plaquetteOffset r) (-1) a c b d).elim 0 pairRecordValue) +
        (pairTermRecord e (plaquetteOffset r) 1 a d b c).elim 0 pairRecordValue) =
      ((pairRecords e (plaquetteOffset r)).map pairRecordValue).sum := by
    have h := multiset_sum_map_filterMap
      ([(1, a, b, c, d), (-1, a, c, b, d), (1, a, d, b, c)] :
        Multiset (ℤ × Fin 8 × Fin 8 × Fin 8 × Fin 8))
      (fun (g, i, j, k, l) => pairTermRecord e (plaquetteOffset r) g i j k l) pairRecordValue
    simp only [Multiset.filterMap_coe, Multiset.map_coe, Multiset.sum_coe,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    exact (add_assoc _ _ _).trans h.symm
  simp_rw [ht] at hs
  refine hs.congr_fun fun t => ?_
  simp only [planeTopPairFlatTerm, planeTopPairPfaffian, one_mul, Int.cast_neg, neg_mul,
    f, a, b, c, d]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
