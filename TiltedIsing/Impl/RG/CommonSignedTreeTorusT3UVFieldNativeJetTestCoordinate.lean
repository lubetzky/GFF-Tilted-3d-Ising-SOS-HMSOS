-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetTestLog
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-! # Ordered coordinate tests for native receiving histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private def uvFieldTestSlot {d : ℕ} (i : Fin d) : Fin (2*d) :=
  ⟨i.val, by omega⟩

/-- Keep the ordered receiving tests as independent linear coordinates
on an auxiliary exterior space. -/
@[expose] noncomputable def uvFieldWordTestMap
    {M A : Type*} [AddCommMonoid M] [Module ℂ M] {d : ℕ}
    (recv : A → M →ₗ[ℂ] ℂ) (z : Fin d → A) : M →ₗ[ℂ] GeneratorSpace d :=
  LinearMap.pi fun j => if h : (j : ℕ) < d then recv (z ⟨j,h⟩) else 0

private theorem uvFieldWordTestMap_apply_slot
    {M A : Type*} [AddCommMonoid M] [Module ℂ M] {d : ℕ}
    (recv : A → M →ₗ[ℂ] ℂ) (z : Fin d → A) (u : M) (i : Fin d) :
    uvFieldWordTestMap recv z u (uvFieldTestSlot i) = recv (z i) u := by
  simp [uvFieldWordTestMap, uvFieldTestSlot, i.isLt]

/-- Select only the specified exterior degree and apply the ordered
determinant test. No Fourier emission is used by this coordinate. -/
noncomputable def uvFieldWordTest (d : ℕ) : Algebra d →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating (fun n =>
    if h : n = d then Matrix.detRowAlternating.compLinearMap
      (LinearMap.pi (fun i : Fin n => LinearMap.proj (uvFieldTestSlot (Fin.cast h i))))
    else 0)

private theorem uvFieldWordTest_wedge {d n : ℕ} (u : Fin n → GeneratorSpace d) :
    uvFieldWordTest d (ExteriorAlgebra.ιMulti ℂ n u) =
      if h : n = d then (Matrix.of fun j i : Fin n => u j (uvFieldTestSlot (Fin.cast h i))).det
      else 0 := by
  rw [uvFieldWordTest, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  split <;> rfl

private theorem uvFieldWordTest_smul_wedge
    {M A : Type*} [AddCommMonoid M] [Module ℂ M] {d n : ℕ}
    (recv : A → M →ₗ[ℂ] ℂ) (z : Fin d → A) (p : Fin n → M) (b : ℂ) :
    uvFieldWordTest d (b • ExteriorAlgebra.ιMulti ℂ n (fun j => uvFieldWordTestMap recv z (p j))) =
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℂ) *
        (if e : d = n then b * ∏ j, recv ((z ∘ σ) (Fin.cast e.symm j)) (p j) else 0) := by
  rw [map_smul, smul_eq_mul, uvFieldWordTest_wedge]
  by_cases he : d = n
  · subst n
    simp only [dite_eq_left (rfl : d = d), dite_true, Fin.cast_refl, id_eq, Function.comp_apply,
      uvFieldWordTestMap_apply_slot]
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    ring
  · simp only [dite_eq_right he, dite_eq_right (Ne.symm he), mul_zero, Finset.sum_const_zero]

private theorem uvFieldWordTest_sum_eq_permutations
    {M A H : Type*} [AddCommMonoid M] [Module ℂ M] [Fintype H] {d : ℕ}
    (recv : A → M →ₗ[ℂ] ℂ) (z : Fin d → A)
    (degree : H → ℕ) (weight : H → ℂ) (word : (h : H) → Fin (degree h) → M) :
    uvFieldWordTest d (∑ h, weight h • ExteriorAlgebra.ιMulti ℂ (degree h)
      (fun j => uvFieldWordTestMap recv z (word h j))) =
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℂ) *
        ∑ h, if e : d = degree h then weight h * ∏ j, recv ((z ∘ σ) (Fin.cast e.symm j)) (word h j)
        else 0 := by
  simp only [map_sum, uvFieldWordTest_smul_wedge, Finset.mul_sum]
  exact Finset.sum_comm

/-- At the selected degree, the independent test of the formal log
gives the signed permutation sum of the complete history fibre. The
coefficient uses the original BBF factors and no exterior projector. -/
theorem uvFieldWordTest_nativeLog_eq_historyDeterminants
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {A : Type*} (recv : A → GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] ℂ)
    {d : ℕ} (hd : 0 < d) (z : Fin d → A) (k : ℕ) :
    let J := (∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let H := {h : PhysicalTorusOuterHistory J (k+1) 1 // h.2.2.2.2 = fun _ => 0}
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    let row (w : Fin d → A) :=
      ∑ h : H, if e : d = physicalT3OuterEmittedDegree h.val then
        physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0 *
          ∏ j, recv (w (Fin.cast e.symm j))
            (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val j))
      else 0
    uvFieldWordTest d (uvFieldNativeTestLog F β ξ hT cut y C (uvFieldWordTestMap recv z) (k+1)) =
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℂ) * row (z ∘ σ) := by
  intro J H
  let : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  intro row
  let slot : Fin (2*d) := ⟨0, by omega⟩
  let degree (h : H) := physicalT3OuterEmittedDegree h.val
  let weight (h : H) := physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
    (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
  let word (h : H) (j : Fin (degree h)) :=
    physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val j)
  have hHist : uvFieldNativeTestLog F β ξ hT cut y C (uvFieldWordTestMap recv z) (k+1) =
      ∑ h, weight h • ExteriorAlgebra.ιMulti ℂ (degree h)
        (fun j => uvFieldWordTestMap recv z (word h j)) :=
    uvFieldNativeTestLog_eq_histories F β ξ hT cut y C (uvFieldWordTestMap recv z) slot k
  exact (congrArg (uvFieldWordTest d) hHist).trans
    (uvFieldWordTest_sum_eq_permutations recv z degree weight word)

end TiltedIsing.Impl.RG.Packet3
