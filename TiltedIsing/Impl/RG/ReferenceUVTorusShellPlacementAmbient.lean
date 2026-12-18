-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementTransfer
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusBBFPushforward
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import Mathlib.Tactic

/-! # Independence of the ambient probe carrier for shell placements -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A placed word carries internal fields on the finite Fourier
carrier and retained fields in the specified output exterior space. -/
@[expose] noncomputable def referenceUV_torusPlacedWord
    {b d t : ℕ} {f q : Fin b → ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (i : Fin b) (x : (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) :=
  ExteriorAlgebra.ιMulti ℂ (f i) (fun l => (κ i l).elim
    (referenceUV_positionFieldVector L hL M (β i l).1 (β i l).2 (x (.inl l)), 0)
    (fun a => (0, e a)))

/-- Change the finite probe carrier in a placed cumulant by pulling
its Gaussian covariance back to the finite set of field occurrences.
The retained generators and all position coordinates are the same. -/
theorem referenceUV_torusPlacedCumulant_eq_of_ambient
    {b d t : ℕ} {f q : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M M' : ℕ) (h : ℤ) (s : ℕ)
    (hM : h + (s : ℤ) ≤ M) (hM' : h + (s : ℤ) ≤ M')
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) :
    gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h + (s : ℤ)) M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)) =
      gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h + (s : ℤ)) M')
        (fun i => referenceUV_torusPlacedWord L hL M' β κ e i (x i)) := by
  classical
  let m := Fintype.card (Σ i : Fin b, Fin (f i))
  let a : (Σ i : Fin b, Fin (f i)) ≃ Fin m := Fintype.equivFin _
  let χ (j : Fin m) := (β (a.symm j).1 (a.symm j).2).1
  let y (j : Fin m) := x (a.symm j).1 (.inl (a.symm j).2)
  have hχ (i : Fin b) (l : Fin (f i)) : χ (a ⟨i,l⟩) = (β i l).1 := by
    dsimp only [χ]
    rw [a.symm_apply_apply]
  have hy (i : Fin b) (l : Fin (f i)) : y (a ⟨i,l⟩) = x i (.inl l) := by
    dsimp only [y]
    rw [a.symm_apply_apply]
  let X (i : Fin b) : GaussianExternalAlgebra m d :=
    ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      (κ i l).elim ((if (β i l).2 then blackVector (a ⟨i,l⟩) else whiteVector (a ⟨i,l⟩)), 0)
        (fun j => (0, e j)))
  have hp (P : ℕ) :
      gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h + (s : ℤ)) P)
          (fun i => referenceUV_torusPlacedWord L hL P β κ e i (x i)) =
        gaussianCovarianceJointCumulant
          (referenceUV_torusOccurrenceCovariance L hL P h s χ χ y y) X := by
    let B := fun j => referenceUV_positionProbe L hL P (χ j) (y j)
    let W := fun j => referenceUV_positionProbe L hL P (χ j) (-y j)
    let g := (firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    have hw (i : Fin b) :
        ExteriorAlgebra.map g (X i) = referenceUV_torusPlacedWord L hL P β κ e i (x i) := by
      dsimp only [X, referenceUV_torusPlacedWord]
      rw [ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext l
      cases hκ : κ i l with
      | none =>
        cases hc : (β i l).2 <;>
          simp [g, B, W, hχ, hy, hκ, hc, referenceUV_positionFieldVector, Function.comp_def]
      | some j =>
        simp [g, hκ, Function.comp_def]
    simp_rw [← hw]
    rw [referenceUV_covarianceCumulant_linear]
    rw [referenceUV_torusOccurrenceCovariance_eq_pullback L hL P h s χ χ y y]
  rw [hp M, hp M']
  congr 1
  have hband (ω : Bool) (z : ℝ × ℝ) :
      referenceUV_spatialBand L hL M h s ω z =
        referenceUV_spatialBand L hL M' h s ω z := by
    unfold referenceUV_spatialBand
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [referenceTorus_finiteShell_eq_reflected_image L hL M _ (by omega) ω,
      referenceTorus_finiteShell_eq_reflected_image L hL M' _ (by omega) ω]
  ext i j
  simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply, hband]

/-- The retained-slot pushforward of one placed connected contraction
is independent of the ambient Fourier carrier above the integrated
bands. This equality includes its entire collision mass. -/
theorem referenceUV_torusPlacedContraction_eq_of_ambient
    {b d t : ℕ} {q' f : Fin b → ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M M' : ℕ) (h : ℤ) (s n : ℕ)
    (hM : h + (s : ℤ) + (n : ℤ) ≤ M) (hM' : h + (s : ℤ) + (n : ℤ) ≤ M')
    (v : ReferenceUVSquareTorus L → ℂ)
    (r : Fin b → ℕ) (χ : ∀ i, Fin (q' i) → Bool)
    (β : ∀ i, Fin (f i) → Bool × Bool) (j : ∀ i, Fin (f i) ⊕ Fin (q' i))
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (read : Algebra d →ₗ[ℂ] ℂ)
    {Y : Type*} [MeasurableSpace Y]
    (keep : (∀ i, (Fin (f i) ⊕ Fin (q' i)) → ℝ × ℝ) → Y) :
    let k := h + (s : ℤ)
    let ν := fun P => referenceUV_coefficientProduct (fun i =>
      referenceUV_torusRestoredCoefficient (r := r i) L hL v (χ i) (β i) P k n (j i))
    let D := fun P x => read (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h k P)
      (fun i => referenceUV_torusPlacedWord L hL P β κ e i (x i)))
    ((ν M).withDensity (D M) (ContinuousLinearMap.mul ℝ ℂ)).map keep =
      ((ν M').withDensity (D M') (ContinuousLinearMap.mul ℝ ℂ)).map keep := by
  intro k ν D
  have hν : ν M = ν M' := congrArg referenceUV_coefficientProduct (funext fun i =>
    referenceUV_torusRestoredCoefficient_eq_of_ambient L hL v (χ i) (β i) M M' k n
      hM hM' (j i))
  have hD : D M = D M' := funext fun x => congrArg read
    (referenceUV_torusPlacedCumulant_eq_of_ambient L hL M M' h s
      (by omega) (by omega) β κ e x)
  rw [hν, hD]

/-- A finite contraction sum uses the same measure for all ambient
carriers containing the integrated bands. The slot maps and the real
coefficient weights are held fixed when the carrier is changed. -/
theorem referenceUV_torusPlacedContractions_eq_of_ambient
    {A Y : Type*} [MeasurableSpace Y] {d t : ℕ} (S : Finset A) (w : A → ℝ)
    (b : A → ℕ) (q f : ∀ a, Fin (b a) → ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M M' : ℕ) (h : ℤ) (s n : ℕ)
    (hM : h + (s : ℤ) + (n : ℤ) ≤ M) (hM' : h + (s : ℤ) + (n : ℤ) ≤ M')
    (v : ReferenceUVSquareTorus L → ℂ)
    (r : ∀ a, Fin (b a) → ℕ) (χ : ∀ a i, Fin (q a i) → Bool)
    (β : ∀ a i, Fin (f a i) → Bool × Bool) (j : ∀ a i, Fin (f a i) ⊕ Fin (q a i))
    (κ : ∀ a i, Fin (f a i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (read : Algebra d →ₗ[ℂ] ℂ)
    (keep : ∀ a, (∀ i, (Fin (f a i) ⊕ Fin (q a i)) → ℝ × ℝ) → Y) :
    let k := h + (s : ℤ)
    let ν := fun P a => referenceUV_coefficientProduct (fun i =>
      referenceUV_torusRestoredCoefficient (r := r a i) L hL v (χ a i) (β a i) P k n (j a i))
    let D := fun P a (x : ∀ i, (Fin (f a i) ⊕ Fin (q a i)) → ℝ × ℝ) =>
      read (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h k P)
        (fun i => referenceUV_torusPlacedWord L hL P (β a) (κ a) e i (x i)))
    (∑ a ∈ S, w a • ((ν M a).withDensity (D M a) (ContinuousLinearMap.mul ℝ ℂ)).map (keep a)) =
      ∑ a ∈ S, w a • ((ν M' a).withDensity (D M' a) (ContinuousLinearMap.mul ℝ ℂ)).map (keep a) := by
  intro k ν D
  refine Finset.sum_congr rfl fun a _ => congrArg (w a • ·) ?_
  exact referenceUV_torusPlacedContraction_eq_of_ambient L hL M M' h s n hM hM' v
    (r a) (χ a) (β a) (j a) (κ a) e read (keep a)

end TiltedIsing.Impl.RG
