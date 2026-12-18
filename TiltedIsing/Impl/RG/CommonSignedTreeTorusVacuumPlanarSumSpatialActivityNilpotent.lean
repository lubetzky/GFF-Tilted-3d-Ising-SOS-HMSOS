-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialRawDegrees
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowReadoutLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumProjection
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowPartition
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.Grassmann.ExpAdd
import Mathlib.Tactic

/-! # Nilpotence of the finite outer and jet insertions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- Every term of the finite ordered jet polynomial has positive even
degree, giving one nilpotence exponent throughout the source space. -/
theorem vacuumPlanarSpatial_rawPolynomial_pow_eq_zero
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U : Raw) :
    (vacuumPlanarSpatial_rawPolynomial V cut ix U)^((grassmannEvenPositiveSupports m).card+1) = 0 := by
  classical
  rw [vacuumPlanarSpatial_rawPolynomial_eq_degreeSum]
  apply grassmannEven_zeroScalar_pow
  · apply grassmannEven_sum
    intro n _
    split_ifs with hn
    · apply GrassmannEven.smul
      apply grassmannEven_sum
      intro y _
      apply GrassmannEven.smul
      exact grassmannEven_of_mem_exteriorPower hn.2 (ExteriorAlgebra.ιMulti_range ℂ n ⟨_,rfl⟩)
    · simpa only [map_zero] using grassmannEven_algebraMap m 0
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro n _
    split_ifs with hn
    · simp only [map_smul, map_sum, vacuumPlanarSpatial_scalarPart_wedge_eq_zero
        ((by decide : 0 < 2).trans_le hn.1), smul_zero, Finset.sum_const_zero]
    · exact map_zero _

/-- Every original site vertex contributes a positive product of paired
generators. The outer activity exponential is uniformly finite. -/
theorem vacuumPlanarSpatial_outerInsertion_pow_eq_zero
    {m : ℕ} (W : Finset HexVertex) (loc : HexVertex → Fin m)
    (c : TorusFirstTreesPlanarInput → ℂ) :
    (∑ P ∈ vacuumPlanarWindowInputs W, vacuumPlanarWindowInput loc c P)^
      ((grassmannEvenPositiveSupports m).card+1) = 0 := by
  classical
  let u (x : HexVertex) := if x.2 then whiteVector (loc x) else blackVector (loc x)
  let word (P : TorusFirstTreesPlanarInput) := P.edges.toList.flatMap (fun t => [t.1,t.2])
  have hlen (P : TorusFirstTreesPlanarInput) : (word P).length = 2*P.edges.card := by
    have hh (l : List (HexVertex × HexVertex)) : (l.flatMap (fun t => [t.1,t.2])).length = 2*l.length := by
      induction l with
      | nil => rfl
      | cons x l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil, ih]; omega
    simpa only [word, Finset.length_toList] using hh P.edges.toList
  have hn (P : TorusFirstTreesPlanarInput) : 0 < (word P).length := by
    rw [hlen]
    apply Nat.mul_pos (by decide)
    apply Finset.card_pos.mpr
    cases P with
    | inl P =>
      obtain ⟨e,he⟩ := P.nonempty
      exact ⟨e, P.2.1.mem_toFinset.mpr he⟩
    | inr e => exact Finset.singleton_nonempty _
  have hw (P : TorusFirstTreesPlanarInput) :
      vacuumPlanarWindowInput loc c P = c P • ExteriorAlgebra.ιMulti ℂ (word P).length
        (u ∘ (word P).get) := by
    rw [vacuumPlanarWindowInput_eq_pairWord]
    rw [ExteriorAlgebra.ιMulti_apply]
    exact congrArg (fun l : List (Algebra m) => c P • l.prod)
      (List.ofFn_getElem_eq_map (word P) (fun x => ExteriorAlgebra.ι ℂ (u x))).symm
  apply grassmannEven_zeroScalar_pow
  · apply grassmannEven_sum
    intro P _
    rw [hw]
    apply GrassmannEven.smul
    apply grassmannEven_of_mem_exteriorPower (k := (word P).length)
    · exact ⟨P.edges.card, by rw [hlen]; omega⟩
    · exact ExteriorAlgebra.ιMulti_range ℂ _ ⟨_,rfl⟩
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro P _
    rw [hw, map_smul, vacuumPlanarSpatial_scalarPart_wedge_eq_zero (hn P), smul_zero]

end TiltedIsing.Impl.RG.Packet3

