-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChargedWick
public import TiltedIsing.Impl.Reference.GMT17NativePartialWickExterior
import all TiltedIsing.Impl.Reference.GMT17NativeChargedWick
import Mathlib.Tactic

/-! # Exact doubling of the native covariance

Each Majorana generator is sent to the sum of a black copy and a white
copy. Using half the skew covariance in the charged matrix reproduces
the two possible cross-colour contractions. External fields are returned
through the black coordinates after integration.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private def slowIndex (m : ℕ) (i : Fin (2 * m)) : Fin (4 * m) :=
  i.castLE (by omega)

private def fastIndex (m : ℕ) (i : Fin (2 * m)) : Fin (4 * m) :=
  ⟨i.val + 2 * m, by have := i.isLt; omega⟩

private theorem slow_or_fast (m : ℕ) (i : Fin (4 * m)) :
    (∃ k, i = slowIndex m k) ∨ ∃ k, i = fastIndex m k := by
  by_cases hi : i.val < 2 * m
  · exact Or.inl ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - 2 * m, by have := i.isLt; omega⟩, Fin.ext (by
      simp only [fastIndex]
      omega)⟩

private theorem slowIndex_phi (m : ℕ) (i : Fin (2 * m)) : InPhiBlock (slowIndex m i) := i.isLt

private theorem fastIndex_not_phi (m : ℕ) (i : Fin (2 * m)) : ¬ InPhiBlock (fastIndex m i) := by
  change ¬ i.val + 2 * m < 2 * m
  omega

private def slowCoordinates (m : ℕ) : Gen m →ₗ[ℂ] (Fin (2 * m) → ℂ) :=
  LinearMap.pi fun i => LinearMap.proj (slowIndex m i)

private def fastCoordinates (m : ℕ) : Gen m →ₗ[ℂ] (Fin (2 * m) → ℂ) :=
  LinearMap.pi fun i => LinearMap.proj (fastIndex m i)

private theorem slowCoordinates_slow (m : ℕ) (i : Fin (2 * m)) :
    slowCoordinates m (Pi.single (slowIndex m i) 1) = Pi.single i 1 := by
  ext j
  simp [slowCoordinates, slowIndex, Pi.single_apply, Fin.ext_iff]

private theorem slowCoordinates_fast (m : ℕ) (i : Fin (2 * m)) :
    slowCoordinates m (Pi.single (fastIndex m i) 1) = 0 := by
  ext j
  have hij : ¬i.val + 2 * m = j.val := by omega
  simp [slowCoordinates, fastIndex, slowIndex, Fin.ext_iff, hij]

private theorem fastCoordinates_fast (m : ℕ) (i : Fin (2 * m)) :
    fastCoordinates m (Pi.single (fastIndex m i) 1) = Pi.single i 1 := by
  ext j
  simp [fastCoordinates, fastIndex, Pi.single_apply, Fin.ext_iff]

private theorem fastCoordinates_slow (m : ℕ) (i : Fin (2 * m)) :
    fastCoordinates m (Pi.single (slowIndex m i) 1) = 0 := by
  ext j
  have hij : ¬i.val = j.val + 2 * m := by omega
  simp [fastCoordinates, fastIndex, slowIndex, Fin.ext_iff, hij]

/-- Duplicate every generator into the two charged copies. -/
noncomputable def duplicateMajorana (d : ℕ) : (Fin d → ℂ) →ₗ[ℂ] GeneratorSpace d :=
  (Pi.basisFun ℂ (Fin d)).constr ℂ fun i => blackVector i + whiteVector i

theorem duplicateMajorana_single (d : ℕ) (i : Fin d) :
    duplicateMajorana d (Pi.single i 1) = blackVector i + whiteVector i := by
  rw [← Pi.basisFun_apply, duplicateMajorana, Module.Basis.constr_basis]

/-- Joint embedding of the native integrated and external Majorana generators. -/
noncomputable def nativeChargedJoint (m : ℕ) : Gen m →ₗ[ℂ]
    (GeneratorSpace (2 * m) × GeneratorSpace (2 * m)) :=
  ((duplicateMajorana (2 * m)).comp (fastCoordinates m)).prod
    ((duplicateMajorana (2 * m)).comp (slowCoordinates m))

/-- Project the charged external field to the original Majorana block. -/
noncomputable def nativeChargedExternalReturn (m : ℕ) : GeneratorSpace (2 * m) →ₗ[ℂ] Gen m :=
  ((Pi.basisFun ℂ (Fin (2 * m))).constr ℂ
    (fun i => Pi.single (slowIndex m i) 1)).comp (blackCoordinates (2 * m))

private theorem chargedReturn_duplicate (m : ℕ) (i : Fin (2 * m)) :
    nativeChargedExternalReturn m (duplicateMajorana (2 * m) (Pi.single i 1)) =
      Pi.single (slowIndex m i) 1 := by
  rw [nativeChargedExternalReturn, LinearMap.comp_apply, duplicateMajorana_single,
    map_add, blackCoordinates_black, blackCoordinates_white, add_zero, ← Pi.basisFun_apply,
    Module.Basis.constr_basis]

/-- The charged matrix is half the ordered native covariance. -/
noncomputable def nativeChargedCovariance (n : ℕ) (C : Leg → Leg → ℂ) :
    Matrix (Fin (2 * pairCount n)) (Fin (2 * pairCount n)) ℂ :=
  Matrix.of fun i j => C (internalLeg n (fastIndex (pairCount n) i))
    (internalLeg n (fastIndex (pairCount n) j)) / 2

private theorem chargedPairing_duplicate {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) :
    chargedPairing C (duplicateMajorana d (Pi.single i 1)) (duplicateMajorana d (Pi.single j 1)) =
      C i j - C j i := by
  simp [duplicateMajorana_single, map_add, LinearMap.add_apply, chargedPairing_black_black,
    chargedPairing_white_white, chargedPairing_black_white, chargedPairing_white_black, sub_eq_add_neg,
    add_comm]

private theorem nativeChargedJoint_pairing (n : ℕ) (C : Leg → Leg → ℂ)
    (hC : ∀ a b, C b a = -C a b) (u v : Gen (pairCount n)) :
    chargedJointPairing (nativeChargedCovariance n C)
      (nativeChargedJoint (pairCount n) u) (nativeChargedJoint (pairCount n) v) =
      internalPairing n C u v := by
  let m := pairCount n
  let A := chargedJointPairing (e := 2 * m) (nativeChargedCovariance n C)
  let F := nativeChargedJoint m
  have h : A.compl₁₂ F F = internalPairing n C := by
    let b := Pi.basisFun ℂ (Fin (4 * m))
    refine b.ext fun i => b.ext fun j => ?_
    simp only [LinearMap.compl₁₂_apply, b, Pi.basisFun_apply]
    change chargedPairing (nativeChargedCovariance n C)
      (duplicateMajorana (2 * m) (fastCoordinates m (Pi.single i 1)))
      (duplicateMajorana (2 * m) (fastCoordinates m (Pi.single j 1))) =
      internalPairing n C (Pi.single i 1) (Pi.single j 1)
    rw [internalPairing_single]
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) := slow_or_fast m i <;>
      obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) := slow_or_fast m j
    · rw [if_pos (Or.inl (slowIndex_phi m i))]
      simp [fastCoordinates_slow]
    · rw [if_pos (Or.inl (slowIndex_phi m i))]
      simp [fastCoordinates_slow]
    · rw [if_pos (Or.inr (slowIndex_phi m j))]
      simp [fastCoordinates_slow]
    · rw [if_neg (not_or.mpr ⟨fastIndex_not_phi m i, fastIndex_not_phi m j⟩)]
      rw [fastCoordinates_fast, fastCoordinates_fast, chargedPairing_duplicate]
      simp only [nativeChargedCovariance, Matrix.of_apply]
      rw [hC]
      ring
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

private theorem chargedProjection_eq_drop (n : ℕ) (U : Alg (pairCount n)) :
    ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
      (ExteriorAlgebra.map (LinearMap.snd ℂ _ _)
        (ExteriorAlgebra.map (nativeChargedJoint (pairCount n)) U)) = dropInternal n U := by
  let m := pairCount n
  let E := (ExteriorAlgebra.map (nativeChargedExternalReturn m)).comp
    ((ExteriorAlgebra.map (LinearMap.snd ℂ _ _)).comp (ExteriorAlgebra.map (nativeChargedJoint m)))
  have h : E = dropInternal n := by
    apply ExteriorAlgebra.hom_ext
    refine (Pi.basisFun ℂ (Fin (4 * m))).ext fun i => ?_
    rw [Pi.basisFun_apply]
    change E (gen i) = dropInternal n (gen i)
    rw [dropInternal, torus_gen]
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) := slow_or_fast m i
    · rw [if_pos (slowIndex_phi m i)]
      simp [E, gen, ExteriorAlgebra.map_apply_ι, nativeChargedJoint, slowCoordinates_slow,
        chargedReturn_duplicate]
    · rw [if_neg (fastIndex_not_phi m i)]
      simp [E, gen, ExteriorAlgebra.map_apply_ι, nativeChargedJoint, slowCoordinates_fast]
  exact AlgHom.congr_fun h U

/-- The native Majorana partial expectation through the determinant
functional. This is an identity on the entire finite two-block algebra
for each skew covariance, including the physical dressed line. -/
theorem majoranaPartialWick_eq_charged_of_skew (n : ℕ) (C : Leg → Leg → ℂ)
    (hC : ∀ a b, C b a = -C a b) (U : Alg (pairCount n)) :
    majoranaPartialWick n C U =
      ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
        (externalCovarianceFunctional (nativeChargedCovariance n C)
          (ExteriorAlgebra.map (nativeChargedJoint (pairCount n)) U)) := by
  rw [externalCovarianceFunctional_eq_exteriorWick, majoranaPartialWick_eq_exteriorWick_of_skew n C hC]
  rw [exteriorWick_natural_of_pairing (nativeChargedJoint (pairCount n))
    (internalPairing n C) (chargedJointPairing (nativeChargedCovariance n C))
    (internalPairing_alternating_of_skew n C hC) (chargedJointPairing_self _)
    (nativeChargedJoint_pairing n C hC)]
  exact (chargedProjection_eq_drop n _).symm

end TiltedIsing.Impl.Reference.GMT17Native
