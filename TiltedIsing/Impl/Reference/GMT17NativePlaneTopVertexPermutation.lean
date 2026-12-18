-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopShuffleSign
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # Simultaneous permutation of the selected and contracted occurrences

The signed fast coefficient is a coordinate of the finite exterior
cumulant. Relabelling all occurrences of each vertex preserves the
line matrix on the common carrier. The alternating vertex word then
supplies exactly the determinant signature.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Transport the selected slots and the fast labels by the same
permutation of each complete input word. -/
noncomputable abbrev planeWickDatumPermute {s m : ℕ} (D : PlaneWickDatum s m)
    (σ : ∀ i, Equiv.Perm (Fin (2 * (D.degree i + 1)))) : PlaneWickDatum s m :=
  let p := Equiv.sigmaCongrRight σ
  { degree := D.degree
    external := D.external.trans p.toEmbedding
    internal := fun b => D.internal ⟨p.symm b.1, fun ⟨j, hj⟩ =>
      b.2 ⟨j, by simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        hj, Equiv.apply_symm_apply]⟩⟩ }

/-- Restoring the selected and fast legs commutes with the complete
vertex permutations. -/
theorem planeDatumLeg_permute {s m : ℕ} (D : PlaneWickDatum s m)
    (σ : ∀ i, Equiv.Perm (Fin (2 * (D.degree i + 1)))) (w : Fin (2 * (m + 1)) → Leg)
    (b : PlaneSlot D.degree) :
    planeDatumLeg (planeWickDatumPermute D σ) w (Equiv.sigmaCongrRight σ b) =
      planeDatumLeg D w b := by
  let p := Equiv.sigmaCongrRight σ
  let E := planeWickDatumPermute D σ
  change planeDatumLeg E w (p b) = _
  by_cases h : b ∈ Set.range D.external
  · obtain ⟨j, rfl⟩ := h
    change planeDatumLeg E w (E.external j) = _
    rw [planeDatumLeg_external, planeDatumLeg_external]
  · have hE : p b ∉ Set.range E.external := fun ⟨j, hj⟩ => h ⟨j, p.injective hj⟩
    unfold planeDatumLeg
    rw [dite_eq_right hE, dite_eq_right h]
    apply congrArg D.internal
    exact Subtype.ext (p.symm_apply_apply b)

private theorem planeSelectionVector_permute {s m N d : ℕ} (D : PlaneWickDatum s m)
    (σ : ∀ i, Equiv.Perm (Fin (2 * (D.degree i + 1))))
    (index : PlaneSlot D.degree ≃ Fin N) (e : Fin (2 * (m + 1)) → GeneratorSpace d)
    (b : PlaneSlot D.degree) :
    planeSelectionVector (planeWickDatumPermute D σ)
        ((Equiv.sigmaCongrRight σ).symm.trans index) e (Equiv.sigmaCongrRight σ b) =
      planeSelectionVector D index e b := by
  let p := Equiv.sigmaCongrRight σ
  let E := planeWickDatumPermute D σ
  let idx := p.symm.trans index
  change planeSelectionVector E idx e (p b) = _
  by_cases h : b ∈ Set.range D.external
  · obtain ⟨j, rfl⟩ := h
    change planeSelectionVector E idx e (E.external j) = _
    rw [planeSelectionVector_external, planeSelectionVector_external]
  · have hE : p b ∉ Set.range E.external := fun ⟨j, hj⟩ => h ⟨j, p.injective hj⟩
    unfold planeSelectionVector
    rw [dite_eq_right hE, dite_eq_right h]
    simp only [idx, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Transport of the complete signed Pfaffian under the permutations
in the bare determinants. The fast reordering and the external
shuffle together give the product of vertex signatures. -/
theorem planeSignedConnectedPfaffian_permute {s m : ℕ} (D : PlaneWickDatum (s + 1) m)
    (σ : ∀ i, Equiv.Perm (Fin (2 * (D.degree i + 1))))
    (w : Fin (2 * (m + 1)) → Leg) (C : Leg → Leg → ℂ)
    (hskew : ∀ a b, C a b = -C b a) :
    let E := planeWickDatumPermute D σ
    planeExternalSign D * planeConnectedPfaffian C D w =
      (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) *
        (planeExternalSign E * planeConnectedPfaffian C E w) := by
  intro E
  let p := Equiv.sigmaCongrRight σ
  let index := Fintype.equivFin (PlaneSlot D.degree)
  let idx := p.symm.trans index
  let e := fun i : Fin (2 * (m + 1)) => (Pi.single i 1 : GeneratorSpace (m + 1))
  have hC : planeSelectionCovariance E w idx C = planeSelectionCovariance D w index C := by
    ext i j
    change C (planeDatumLeg E w (p (index.symm i))) (planeDatumLeg E w (p (index.symm j))) / 2 =
      C (planeDatumLeg D w (index.symm i)) (planeDatumLeg D w (index.symm j)) / 2
    rw [planeDatumLeg_permute D σ, planeDatumLeg_permute D σ]
  let Y (i : Fin (s + 1)) :=
    ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1))
      (fun j => planeSelectionVector E idx e ⟨i, j⟩)
  let c (i : Fin (s + 1)) := ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)
  have hY (i : Fin (s + 1)) :
      (ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1))
        (fun j => planeSelectionVector D index e ⟨i, j⟩)) = c i • Y i := by
    let v := fun j : Fin (2 * (D.degree i + 1)) => planeSelectionVector E idx e ⟨i, j⟩
    have hv (j : Fin (2 * (D.degree i + 1))) :
        planeSelectionVector D index e ⟨i, j⟩ = v (σ i j) :=
      (planeSelectionVector_permute D σ index e ⟨i, j⟩).symm
    simp_rw [hv]
    change ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1)) (v ∘ σ i) =
      c i • ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1)) v
    simpa only [c, Units.smul_def, Int.cast_smul_eq_zsmul] using
      (ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1))).map_perm v (σ i)
  have hD := planeConnectedPfaffian_eq_signedSelectedCumulant D w index e C hskew
  have hE := planeConnectedPfaffian_eq_signedSelectedCumulant E w idx e C hskew
  change gaussianCovarianceJointCumulant (planeSelectionCovariance E w idx C) Y = _ at hE
  rw [hC] at hE
  simp_rw [hY] at hD
  rw [firstTreeCovarianceCumulant_smul_inputs, hE, smul_smul] at hD
  let F := (monomialBasis (m + 1)).coord Finset.univ
  have hword : exteriorWord (List.ofFn e) = monomialBasis (m + 1) Finset.univ := by
    rw [monomialBasis_univ, ExteriorAlgebra.ιMulti_apply]
    simp only [exteriorWord, List.map_ofFn, Function.comp_def, e, Pi.basisFun_apply]
  rw [hword] at hD
  have h := congrArg F hD
  simp only [F, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
  exact h.symm

end TiltedIsing.Impl.Reference.GMT17Native
