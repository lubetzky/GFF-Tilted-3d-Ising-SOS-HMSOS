-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRelabel
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost

/-! # The signed finite logarithm under balanced occurrence permutations -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

private theorem replicaMoment_submatrix {s k : ℕ} (b w : Fin k → Fin s)
    (C : Matrix (Fin k) (Fin k) ℂ) (p q : Equiv.Perm (Fin k)) :
    gaussianReplicaConnectedMoment (b ∘ p) (w ∘ q) (C.submatrix p q) =
      ((p.sign : ℂ)*(q.sign : ℂ)) * gaussianReplicaConnectedMoment b w C := by
  classical
  unfold gaussianReplicaConnectedMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  have hM : gaussianReplicaMatrix P (b ∘ p) (w ∘ q) (C.submatrix p q) =
      ((gaussianReplicaMatrix P b w C).submatrix p id).submatrix id q := by
    ext i j
    rfl
  rw [hM, Matrix.det_permute', Matrix.det_permute]
  simp only [Complex.real_smul]
  ring

/-- The signs of the reordered fast blocks cancel the signs of the
two replica determinant permutations. Thus the actual signed scalar
cumulant transforms by the sign of the retained permutation. -/
theorem finiteWindow_vertexCumulant_rolePerm {s k f : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (k+k+f))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin k) (Fin k) ℂ)
    (p q : Equiv.Perm (Fin k)) (u : Equiv.Perm (Fin f)) :
    renormalizedVertexCumulant (relabelledFamily a p q u) (C.submatrix p q) =
      (u.sign : ℂ) * renormalizedVertexCumulant a C := by
  let b := relabelledFamily a p q u
  have hb : ∀ i, Even (b.words i).length :=
    firstTreeOccurrenceRelabel_even a _ heven
  have h (A : GaussianOccurrenceFamily (Fin s) (k+k+f))
      (hA : ∀ i, Even (A.words i).length) (M : Matrix (Fin k) (Fin k) ℂ) :
      renormalizedVertexCumulant A M =
        A.wickSign * gaussianReplicaConnectedMoment A.blackVertex A.whiteVertex M := by
    unfold renormalizedVertexCumulant
    rw [A.physical_cumulant id id (renormalizedExternalVectors f) M hA, Matrix.submatrix_id_id,
      renormalizedExternalVectors_monomial, map_smul]
    simp only [smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one]
    rfl
  rw [h b hb, h a heven]
  have hB : b.blackVertex = a.blackVertex ∘ p :=
    funext (relabelledFamily_blackVertex a p q u)
  have hW : b.whiteVertex = a.whiteVertex ∘ q :=
    funext (relabelledFamily_whiteVertex a p q u)
  rw [hB, hW, replicaMoment_submatrix, relabelledFamily_wickSign]
  have hSign (v : Equiv.Perm (Fin k)) : (v.sign : ℂ) * (v.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or v.sign with h | h <;> simp [h]
  linear_combination
    ((q.sign : ℂ)^2 * (u.sign : ℂ) * a.wickSign *
      gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex C) * hSign p +
    ((u.sign : ℂ) * a.wickSign *
      gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex C) * hSign q

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
