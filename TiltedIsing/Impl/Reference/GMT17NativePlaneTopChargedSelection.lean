-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectedWick
public import TiltedIsing.Impl.Reference.GMT17NativePlaneSampling
import all TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
import all TiltedIsing.Impl.RG.TruncatedExpectationOccurrenceAssembly
import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import Mathlib.Tactic

/-! # The charged cumulant realizing a bare-plane contraction

For a fixed external selection, attach independent spectator generators
to the selected slots and duplicate the fast Majoranas into two charged
copies. The replica sum of this finite word realizes the same connected
Pfaffian at the chosen positions before any absolute value or spatial sum.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical Filter TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open scoped Topology

/-- The plane line inherits the skew symmetry of the regulated line. -/
theorem planeCovariance_skew_of_norm_lt_one (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    (a b : Leg) : planeCovariance j z a b = -planeCovariance j z b a := by
  apply tendsto_nhds_unique (finiteCovariance_tendsto_plane j hz a b)
  refine (finiteCovariance_tendsto_plane j hz b a).neg.congr fun n => ?_
  exact (finiteCovariance_skew n j z b a).symm

/-- Half of a skew Majorana line on the duplicated occurrence carrier.
Two opposite charge choices contribute the two halves of each entry. -/
noncomputable def planeSelectionCovariance {s m N : ℕ} (D : PlaneWickDatum s m)
    (w : Fin (2 * (m + 1)) → Leg) (index : PlaneSlot D.degree ≃ Fin N)
    (C : Leg → Leg → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => C (planeDatumLeg D w (index.symm i))
    (planeDatumLeg D w (index.symm j)) / 2

/-- Selected slots are external spectators. The independent two-charge
copy of each unselected slot carries its Majorana contraction. -/
noncomputable def planeSelectionVector {s m N d : ℕ} (D : PlaneWickDatum s m)
    (index : PlaneSlot D.degree ≃ Fin N) (e : Fin (2 * (m + 1)) → GeneratorSpace d)
    (b : PlaneSlot D.degree) : GeneratorSpace N × GeneratorSpace d :=
  if h : b ∈ Set.range D.external then (0, e (Classical.choose h))
  else (duplicateMajorana N (Pi.single (index b) 1), 0)

/-- A selected slot is exactly its assigned spectator generator. -/
theorem planeSelectionVector_external {s m N d : ℕ} (D : PlaneWickDatum s m)
    (index : PlaneSlot D.degree ≃ Fin N) (e : Fin (2 * (m + 1)) → GeneratorSpace d)
    (i : Fin (2 * (m + 1))) :
    planeSelectionVector D index e (D.external i) = (0, e i) := by
  have hi : D.external i ∈ Set.range D.external := Set.mem_range_self i
  rw [planeSelectionVector, dite_eq_left hi,
    D.external.injective (Classical.choose_spec hi)]

private theorem planeSelectionVector_support {s m N d : ℕ} (D : PlaneWickDatum s m)
    (index : PlaneSlot D.degree ≃ Fin N) (e : Fin (2 * (m + 1)) → GeneratorSpace d)
    (b : PlaneSlot D.degree) :
    ExteriorAlgebra.ι ℂ (planeSelectionVector D index e b).1 ∈
      Submodule.span ℂ (gaussianColourWordsOn {j : Fin N | (index.symm j).1 = b.1}) := by
  unfold planeSelectionVector
  split_ifs
  · rw [map_zero]
    exact Submodule.zero_mem _
  · simp only [duplicateMajorana_single, map_add]
    apply Submodule.add_mem
    · exact colour_support_black _ _ (by simp)
    · exact colour_support_white _ _ (by simp)

private theorem planeSelectionPairing_masked {s m N d : ℕ} (D : PlaneWickDatum s m)
    (w : Fin (2 * (m + 1)) → Leg) (index : PlaneSlot D.degree ≃ Fin N)
    (e : Fin (2 * (m + 1)) → GeneratorSpace d) (C : Leg → Leg → ℂ)
    (hskew : ∀ a b, C a b = -C b a) (P : Setoid (Fin s))
    (b : PlaneSlot D.degree) (hb : b ∈ planeInternalSlots D)
    (c : PlaneSlot D.degree) (hc : c ∈ planeInternalSlots D) :
    chargedJointPairing
      (gaussianBlockMatrix (fun i => Quotient.mk P (index.symm i).1)
        (fun i => Quotient.mk P (index.symm i).1) (planeSelectionCovariance D w index C))
      (planeSelectionVector D index e b) (planeSelectionVector D index e c) =
      if P b.1 c.1 then C (planeDatumLeg D w b) (planeDatumLeg D w c) else 0 := by
  rw [planeSelectionVector, dite_eq_right ((planeInternalSlots_mem D b).mp hb),
    planeSelectionVector, dite_eq_right ((planeInternalSlots_mem D c).mp hc)]
  change chargedPairing _ (duplicateMajorana N (Pi.single (index b) 1))
    (duplicateMajorana N (Pi.single (index c) 1)) = _
  rw [chargedPairing_duplicate]
  simp only [gaussianBlockMatrix, Equiv.symm_apply_apply, Quotient.eq,
    planeSelectionCovariance, Matrix.of_apply]
  by_cases hp : P b.1 c.1
  · rw [ite_eq_left hp, ite_eq_left (P.symm' hp)]
    rw [hskew (planeDatumLeg D w c) (planeDatumLeg D w b)]
    rw [ite_eq_left hp]
    ring
  · have hn : ¬ P c.1 b.1 := fun h => hp (P.symm' h)
    rw [ite_eq_right hp, ite_eq_right hn, sub_self, ite_eq_right hp]

private theorem planeSelection_inputWord {s m N d : ℕ} (D : PlaneWickDatum s m)
    (index : PlaneSlot D.degree ≃ Fin N) (e : Fin (2 * (m + 1)) → GeneratorSpace d) :
    let v := planeSelectionVector D index e
    (((Finset.univ.sort (· ≤ ·)).map
        (fun i : Fin s => ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1))
          (fun j => v ⟨i, j⟩))).prod) =
      exteriorWord ((planeSlots D.degree).map v) := by
  dsimp only
  rw [Fin.sort_univ]
  simp only [planeSlots, List.flatMap, exteriorWord, List.map_flatten, List.prod_flatten,
    List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [List.finRange, List.map_ofFn, Function.comp_def]

/-- The fixed-selection scalar in the raw Wick datum is the corresponding
charged cumulant coefficient up to a unit sign independent of the mask.
No different selections are identified in this comparison. -/
theorem planeConnectedPfaffian_eq_selectedCumulant {s m N d : ℕ}
    (D : PlaneWickDatum (s + 1) m) (w : Fin (2 * (m + 1)) → Leg)
    (index : PlaneSlot D.degree ≃ Fin N) (e : Fin (2 * (m + 1)) → GeneratorSpace d)
    (C : Leg → Leg → ℂ) (hskew : ∀ a b, C a b = -C b a) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧
      gaussianCovarianceJointCumulant (planeSelectionCovariance D w index C)
        (fun i : Fin (s + 1) => ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1))
          (fun j => planeSelectionVector D index e ⟨i, j⟩)) =
      (ε * planeConnectedPfaffian C D w) • exteriorWord (List.ofFn e) := by
  let v := planeSelectionVector D index e
  have hs (i : Fin (s + 1)) :
      ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1)) (fun j => v ⟨i, j⟩) ∈
        Submodule.span ℂ (gaussianExternalWordsOn {a : Fin N | (index.symm a).1 = i}) := by
    apply gaussianExternalWordsOn_monomial
    intro j
    exact planeSelectionVector_support D index e ⟨i, j⟩
  obtain ⟨ε, hε, he⟩ := planeSlots_exteriorWord_selected_unit D v
  refine ⟨ε, hε, ?_⟩
  rw [gaussianCovarianceJointCumulant_eq_replica_of_supported
    (planeSelectionCovariance D w index C) (fun a => (index.symm a).1)
    (fun i => 2 * (D.degree i + 1)) (fun i j => v ⟨i, j⟩)
    (fun i => even_two_mul _) hs, planeSelection_inputWord D index e, he]
  have hf (i : PlaneSlot D.degree) (hi : i ∈ planeInternalSlots D) : (v i).2 = 0 := by
    dsimp only [v]
    rw [planeSelectionVector, dite_eq_right ((planeInternalSlots_mem D i).mp hi)]
  have hl (i : PlaneSlot D.degree) (hi : i ∈ List.ofFn (fun j => D.external j)) :
      (v i).1 = 0 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    simp only [v, planeSelectionVector_external]
  have hext : (List.ofFn (fun j => D.external j)).map (fun i => (v i).2) =
      List.ofFn e := by
    rw [List.map_ofFn]
    apply List.ofFn_inj.mpr
    funext j
    simp only [Function.comp_apply, v, planeSelectionVector_external]
  simp_rw [map_smul, planeTop_selected_maskedMoment _ _ _ _ _ hf hl
    (planeSelectionPairing_masked D w index e C hskew _), hext, smul_smul]
  rw [planeConnectedPfaffian_eq_replica_sum, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun P _ => by congr 1; ring)

end TiltedIsing.Impl.Reference.GMT17Native
