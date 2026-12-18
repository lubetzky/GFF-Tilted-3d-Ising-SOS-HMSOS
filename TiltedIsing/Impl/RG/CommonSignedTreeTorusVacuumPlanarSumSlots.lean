-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumOmittedPlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # The retained choices of an original vacuum history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- The original paired word sees exactly the support of each planar
endpoint, including the singleton free-source branch. -/
theorem vacuumPlanar_bareWords_mem_iff_support {k : ℕ}
    (P : Fin k → TorusFirstTreesPlanarInput) (i : Fin k) (x : HexVertex) :
    x ∈ vacuumBarePlanarWords P i ↔ x ∈ (P i).support := by
  classical
  cases hi : P i <;>
    simp [vacuumBarePlanarWords, hi, TorusFirstTreesPlanarInput.edges, TorusFirstTreesPlanarInput.support,
      rgPlanarPatternSupportFinset, List.mem_flatMap, eq_comm]

/-- Occurrences of a single planar input have distinct physical sites.
Coinciding sites in different inputs still carry their original owners. -/
theorem vacuumPlanar_bareWords_nodup {k : ℕ}
    (P : Fin k → TorusFirstTreesPlanarInput) (i : Fin k) : (vacuumBarePlanarWords P i).Nodup := by
  classical
  cases hi : P i with
  | inr e =>
    simpa [vacuumBarePlanarWords, hi, TorusFirstTreesPlanarInput.edges] using e.property.1.ne
  | inl Q =>
    simp only [vacuumBarePlanarWords, hi, TorusFirstTreesPlanarInput.edges]
    apply List.nodup_flatMap.mpr
    constructor
    · intro e he
      have h := Q.1.2.1 e (Q.2.1.mem_toFinset.mp (Finset.mem_toList.mp he))
      simpa using h.ne
    · apply (Finset.nodup_toList (rgPlanarPatternEdges Q)).imp_of_mem
      intro e f he hf hne y hey hfy
      have he' := Q.2.1.mem_toFinset.mp (Finset.mem_toList.mp he)
      have hf' := Q.2.1.mem_toFinset.mp (Finset.mem_toList.mp hf)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hey hfy
      apply hne (Q.1.2.2 e he' f hf' ?_)
      rcases hey with hey | hey <;> rcases hfy with hfy | hfy
      · exact Or.inl (hey.symm.trans hfy)
      · exact Or.inr (Or.inl (hey.symm.trans hfy))
      · exact Or.inr (Or.inr (Or.inl (hey.symm.trans hfy)))
      · exact Or.inr (Or.inr (Or.inr (hey.symm.trans hfy)))

private theorem vacuumPlanar_external_eq_zero
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    {a : GaussianOccurrenceFamily V N} {colour : Fin N → Bool}
    (i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) :
    firstTreeRoleCount (firstTreeChoiceRole colour i.1.val) .external = 0 :=
  Nat.eq_zero_of_not_pos fun h => Fin.elim0 (i.2.2.2 ⟨0,h⟩)

/-- Every history in the original degree-zero carrier selects the
entire input word. An external slot would require a label in `Fin 0`. -/
theorem vacuumPlanar_bbfVacuumChoice_eq_univ
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    {a : GaussianOccurrenceFamily V N} {colour : Fin N → Bool}
    (i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) : i.1.val = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro j
  by_contra hj
  have hrole : firstTreeChoiceRole colour i.1.val j = .external := by
    simp [firstTreeChoiceRole, hj]
  have hcount : 0 < firstTreeRoleCount (firstTreeChoiceRole colour i.1.val) .external :=
    Fintype.card_pos_iff.mpr ⟨⟨j,hrole⟩⟩
  exact (Nat.ne_of_gt hcount) (vacuumPlanar_external_eq_zero i)

private theorem vacuumPlanar_exteriorFactor_eq_one {t : ℕ}
    (e : Fin t → GeneratorSpace 0) (out : Fin t → Fin (2 * 0)) (ht : t = 0) :
    (∏ j, e j (out j)) * (monomialBasis 0).coord ∅
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (out j) 1)) = 1 := by
  subst t
  rw [Fin.prod_univ_zero, one_mul, ExteriorAlgebra.ιMulti_zero_apply, ← monomialBasis_empty 0]
  simp

/-- The magnitude of one original vacuum coordinate is its selected
line product times the interpolated residual minor. The two signs and
the empty exterior assignment have unit norm. -/
theorem vacuumPlanar_bbfVacuumEntry_norm_eq_history
    {V : Type*} [Fintype V] [LinearOrder V] {N m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace 0)
    (i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) :
    let role := firstTreeChoiceRole colour i.1.val
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role i.1.property)
    let h := i.2.2.1.val
    let C' := C.submatrix (b ∘ firstTreeRoleBlackSlot role i.1.property)
      (w ∘ firstTreeRoleWhiteSlot role i.1.property)
    ‖torusFirstStepBBFCoordinateEntry C a colour b w e ∅ i‖ =
      ‖contractionCovarianceProduct C' h‖ *
        ‖outerResidualIntegral i.2.1.val f.blackVertex f.whiteVertex h C'‖ := by
  intro role f h C'
  have hExt := vacuumPlanar_exteriorFactor_eq_one (e ∘ firstTreeRoleExternalSlot role i.1.property)
    i.2.2.2 (vacuumPlanar_external_eq_zero i)
  have hs : ‖f.wickSign‖ = 1 := by
    obtain ⟨s, he⟩ := f.wickSign_is_unit_sign
    rw [he, firstTree_unitSign_norm]
  let core := f.wickSign * (contractionHistorySign h : ℂ) * contractionCovarianceProduct C' h *
    outerResidualIntegral i.2.1.val f.blackVertex f.whiteVertex h C'
  change ‖core * (∏ j, (e ∘ firstTreeRoleExternalSlot role i.1.property) j (i.2.2.2 j)) *
    (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (i.2.2.2 j) 1))‖ = _
  rw [mul_assoc core, hExt, mul_one]
  simp only [core, norm_mul, hs, firstTree_unitSign_norm, one_mul]

end TiltedIsing.Impl.RG.Packet3

