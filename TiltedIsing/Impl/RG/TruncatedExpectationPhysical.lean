-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrenceAssembly
import Mathlib.Tactic

/-! # Physical field labels and their occurrence representation

Theorem 5.10 [`thm:truncated_expectation_bound`]. The black and white physical labels may repeat arbitrarily.
Each occurrence remains a distinct tree marking. Physical moments are the
actual normalized Berezin moments, as proved by covariance naturality.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The source's actual physical black, white and external generators,
with arbitrary repeated physical labels. -/
@[expose] noncomputable def gaussianPhysicalSourceVectors {m q d t : ℕ}
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d) :
    Fin (q + q + t) → (GeneratorSpace m × GeneratorSpace d) :=
  Fin.append (Fin.append (fun i => (blackVector (b i), 0))
    (fun j => (whiteVector (w j), 0))) (fun j => (0, e j))

/-- The full occurrence covariance is the pullback of the physical one.
Both maps are defined on the entire occurrence carrier; the unused colour
copies are genuine physical fields, not exceptional-value branches. -/
@[expose] noncomputable def gaussianPhysicalOccurrenceCovariance {m q : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : Fin q → Fin m) :
    Matrix (Fin (q + q)) (Fin (q + q)) ℂ :=
  C.submatrix (Fin.append b b) (Fin.append w w)

/-- The covariance between the actual black and white occurrences is
exactly the physical propagator, even when physical labels repeat. -/
theorem gaussianPhysicalOccurrenceCovariance_restrict {m q : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : Fin q → Fin m) :
    (gaussianPhysicalOccurrenceCovariance C b w).submatrix
      (Fin.castAdd q) (Fin.natAdd q) = C.submatrix b w := by
  ext i j
  simp only [gaussianPhysicalOccurrenceCovariance, Matrix.submatrix_apply,
    Fin.append_left, Fin.append_right]

theorem gaussianPhysicalSourceVectors_map {m q d t : ℕ}
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (i : Fin (q + q + t)) :
    gaussianExternalGeneratorMap (Fin.append b b) (Fin.append w w)
      (gaussianSourceVectors e i) = gaussianPhysicalSourceVectors b w e i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [gaussianSourceVectors, gaussianPhysicalSourceVectors, Fin.append_left,
        gaussianExternalGeneratorMap_inl, gaussianGeneratorMap_black]
    · simp only [gaussianSourceVectors, gaussianPhysicalSourceVectors, Fin.append_left,
        Fin.append_right, gaussianExternalGeneratorMap_inl, gaussianGeneratorMap_white]
  · simp only [gaussianSourceVectors, gaussianPhysicalSourceVectors, Fin.append_right,
      gaussianExternalGeneratorMap_inr]

theorem GaussianOccurrenceFamily.physical_insertion_map
    {V : Type*} [Fintype V] [LinearOrder V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d) (i : V) :
    ExteriorAlgebra.map (gaussianExternalGeneratorMap (Fin.append b b) (Fin.append w w))
      (a.insertion (gaussianSourceVectors e) i) =
      a.insertion (gaussianPhysicalSourceVectors b w e) i := by
  simp only [insertion, map_list_prod, List.map_map, Function.comp_def,
    ExteriorAlgebra.map_apply_ι, gaussianPhysicalSourceVectors_map]

/-- Identification with the actual physical Berezin cumulant, before
external extraction and without assuming a tree formula. -/
theorem GaussianOccurrenceFamily.physical_cumulant
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin m) (Fin m) ℂ) (heven : ∀ i, Even (a.words i).length) :
    gaussianCovarianceJointCumulant C (a.insertion (gaussianPhysicalSourceVectors b w e)) =
      (a.wickSign * gaussianReplicaConnectedMoment
        (fun j : Fin q => a.owner (Fin.castAdd t (Fin.castAdd q j)))
        (fun j : Fin q => a.owner (Fin.castAdd t (Fin.natAdd q j)))
        (C.submatrix b w)) • ExteriorAlgebra.ιMulti ℂ t e := by
  have hm := gaussianCovarianceJointCumulant_naturality C (Fin.append b b) (Fin.append w w)
    (a.insertion (gaussianSourceVectors e))
  simp_rw [a.physical_insertion_map] at hm
  rw [hm]
  change gaussianCovarianceJointCumulant (gaussianPhysicalOccurrenceCovariance C b w) _ = _
  rw [a.source_cumulant e _ heven, gaussianPhysicalOccurrenceCovariance_restrict]

end TiltedIsing.Impl.RG
