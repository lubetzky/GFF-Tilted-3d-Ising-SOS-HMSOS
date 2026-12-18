-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesProjectedExponential
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic

/-! # Regrouping repeated original insertions

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. A finite input family may be selected independently at
every labelled occurrence. The ordered moment–cumulant operation is
multilinear in those insertions, including its full external coefficient.
Thus summing labelled tuples recovers repeated copies of the total
insertion, with the original exponential factorial unchanged.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Positions of the original labels in one ordered block. -/
noncomputable def firstSourceBlockLabels {V : Type*} [Fintype V] [LinearOrder V]
    {r : ℕ} (f : V → Fin r) (j : Fin r) : List V :=
  (firstSourceLabelFibers f j).sort (· ≤ ·)

/-- The sorted positions are exactly the original labels of the block. -/
noncomputable def firstSourceBlockLabelEquiv {V : Type*} [Fintype V] [LinearOrder V]
    {r : ℕ} (f : V → Fin r) (j : Fin r) :
    Fin (firstSourceBlockLabels f j).length ≃ {v : V // f v = j} :=
  Equiv.ofBijective
    (fun k => ⟨(firstSourceBlockLabels f j).get k, by
      have h := List.get_mem (firstSourceBlockLabels f j) k
      simpa [firstSourceBlockLabels,firstSourceLabelFibers] using h⟩)
    ⟨fun k l h => (Finset.sort_nodup _ _).injective_get (congrArg Subtype.val h),
      fun v => by
        have hv : v.val ∈ firstSourceBlockLabels f j := by
          simp [firstSourceBlockLabels,firstSourceLabelFibers,v.property]
        obtain ⟨k,hk⟩ := List.mem_iff_get.mp hv
        exact ⟨k,Subtype.ext hk⟩⟩

/-- Every original insertion occurs in exactly one block, in its original order. -/
noncomputable def firstSourceAllBlockLabelsEquiv {V : Type*} [Fintype V] [LinearOrder V]
    {r : ℕ} (f : V → Fin r) :
    (Σ j : Fin r, Fin (firstSourceBlockLabels f j).length) ≃ V :=
  (Equiv.sigmaCongrRight (firstSourceBlockLabelEquiv f)).trans (Equiv.sigmaFiberEquiv f)

/-- Ordered block moments, multilinear in the original complete insertions.
Neither coefficient algebra is assumed commutative. -/
noncomputable def firstSourceBlockMomentMultilinear {V A B : Type*}
    [Fintype V] [LinearOrder V] [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) {r : ℕ} (f : V → Fin r) :
    MultilinearMap ℂ (fun _ : V => A) B :=
  ((MultilinearMap.mkPiAlgebraFin ℂ r B).compMultilinearMap
    (fun j => E.compMultilinearMap
      (MultilinearMap.mkPiAlgebraFin ℂ (firstSourceBlockLabels f j).length A))).domDomCongr
        (firstSourceAllBlockLabelsEquiv f)

theorem firstSourceBlockMomentMultilinear_apply {V A B : Type*}
    [Fintype V] [LinearOrder V] [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) {r : ℕ} (f : V → Fin r) (X : V → A) :
    firstSourceBlockMomentMultilinear E f X =
      (List.ofFn fun j => E (((firstSourceLabelFibers f j).sort (· ≤ ·)).map X).prod).prod := by
  change (List.ofFn fun j => E (List.ofFn fun k =>
    X ((firstSourceBlockLabels f j).get k)).prod).prod = _
  have h (j : Fin r) : (List.ofFn fun k =>
      X ((firstSourceBlockLabels f j).get k)) =
        (firstSourceBlockLabels f j).map X := by
    change List.ofFn (X ∘ (firstSourceBlockLabels f j).get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  rw [h j]
  rfl

/-- The actual ordered logarithmic operation, before external extraction. -/
noncomputable def firstSourceCumulantMultilinear {V A B : Type*}
    [Fintype V] [LinearOrder V] [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) : MultilinearMap ℂ (fun _ : V => A) B :=
  ∑ r ∈ (Finset.range (Fintype.card V+1)).erase 0,
    (((-1 : ℂ)^(r-1))/(r : ℂ)) •
      ∑ f : V → Fin r, if Function.Surjective f then firstSourceBlockMomentMultilinear E f else 0

/-- At the actual Berezin functional this multilinear map is the Gaussian cumulant, even at singular covariance. -/
theorem firstSourceCumulantMultilinear_gaussian {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) :
    firstSourceCumulantMultilinear (externalCovarianceFunctional C) X =
      gaussianCovarianceJointCumulant C X := by
  unfold firstSourceCumulantMultilinear gaussianCovarianceJointCumulant gaussianJointCumulant
  simp only [MultilinearMap.sum_apply,MultilinearMap.smul_apply]
  simp_rw [gaussianOccurrenceLift_jointMoment]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun f hf => ?_)
  by_cases hs : Function.Surjective f
  · simp only [hs,ite_true,firstSourceBlockMomentMultilinear_apply,firstSourceLabelFibers]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    apply congrArg (fun S : Finset V => externalCovarianceFunctional C ((S.sort (· ≤ ·)).map X).prod)
    ext v
    simp
  · simp [hs]

/-- Exact repeated-input regrouping at every connected order. The tuple
carrier contains all repetitions; no distinctness restriction is imposed. -/
theorem firstSourceGaussianCumulant_sum_inputs {n d m : ℕ} {I : Type*} [Fintype I]
    (C : Matrix (Fin n) (Fin n) ℂ) (X : I → GaussianExternalAlgebra n d) :
    (∑ p : Fin m → I, gaussianCovarianceJointCumulant C (fun v => X (p v))) =
      gaussianCovarianceJointCumulant C (fun _ : Fin m => ∑ i, X i) := by
  simp_rw [← firstSourceCumulantMultilinear_gaussian]
  exact ((firstSourceCumulantMultilinear (V := Fin m)
    (externalCovarianceFunctional C)).map_sum (fun _ i => X i)).symm

/-- The exponential coefficient convention survives the regrouping,
including every external Grassmann coefficient. -/
theorem firstSourceGaussianCumulant_sum_inputs_factorial {n d m : ℕ}
    {I : Type*} [Fintype I]
    (C : Matrix (Fin n) (Fin n) ℂ) (X : I → GaussianExternalAlgebra n d) :
    (∑ p : Fin m → I, ((m.factorial : ℂ)⁻¹) •
      gaussianCovarianceJointCumulant C (fun v => X (p v))) =
      ((m.factorial : ℂ)⁻¹) •
        gaussianCovarianceJointCumulant C (fun _ : Fin m => ∑ i, X i) := by
  rw [← Finset.smul_sum,firstSourceGaussianCumulant_sum_inputs]

/-- The same regrouping for the full moment is the ordered distributive
power of the total insertion, without commutativity assumptions. -/
theorem firstSourceGaussianMoment_sum_inputs {n d m : ℕ} {I : Type*} [Fintype I]
    (C : Matrix (Fin n) (Fin n) ℂ) (X : I → GaussianExternalAlgebra n d) :
    (∑ p : Fin m → I, externalCovarianceFunctional C (List.ofFn fun v => X (p v)).prod) =
      externalCovarianceFunctional C ((∑ i, X i)^m) := by
  rw [firstSource_noncomm_sum_pow,map_sum]

end TiltedIsing.Impl.RG
