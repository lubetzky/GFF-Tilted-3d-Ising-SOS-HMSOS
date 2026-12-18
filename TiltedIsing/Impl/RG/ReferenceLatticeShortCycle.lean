-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCycleTrace
public import TiltedIsing.Impl.RG.ReferenceLatticeCycleConservation
public import TiltedIsing.Impl.RG.ReferenceLatticeOddTrace
import Mathlib.Tactic

/-! # One-current carrier cycles -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The one-current cutoff coefficient vanishes by transfer conservation
and the central inversion of the zero-transfer trace. -/
theorem referenceLatticeGroupedCycleWeight_eq_zero_of_card_eq_one
    {A : Type*} [Fintype A] [DecidableEq A]
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (χ : A → Bool) (p : A → ℤ × ℤ)
    (hcard : Fintype.card A = 1) (i : A) :
    let a := referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N)
    referenceDensityGroupedCycleWeight
      (fun i => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i) (p i))
      (fun j => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier (a j).1 (a j).2) = 0 := by
  intro a
  letI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  letI : Unique A := ⟨⟨i⟩, fun x => Subsingleton.elim x i⟩
  by_cases hp : p i = 0
  · have hχ : χ = fun _ => χ i := funext fun j => congrArg χ (Subsingleton.elim j i)
    have hp' : p = 0 := funext fun j => (congrArg p (Subsingleton.elim j i)).trans hp
    rw [hχ, hp']
    let σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j} :=
      ⟨1, fun i j => Equiv.Perm.sameCycle_one.mpr (Subsingleton.elim i j)⟩
    letI : Unique {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j} :=
      ⟨⟨σ⟩, fun _ => Subsingleton.elim _ _⟩
    have hsum (b : A → Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum profile B hB N)))) :
        (∑ τ : {τ : Equiv.Perm A // ∀ i j, τ.SameCycle i j},
          ((Equiv.Perm.sign τ.val : ℤ) : ℂ) * ∏ j,
            referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i) 0 (b j) (b (τ.val j)) *
             ((referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier (a (b j)).1 (a (b j)).2)) =
          ∏ j, referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i) 0 (b j) (b j) *
             ((referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier (a (b j)).1 (a (b j)).2) := by
      rw [Fintype.sum_unique]
      have hd : (default : {τ : Equiv.Perm A // ∀ i j, τ.SameCycle i j}) = σ :=
        Subsingleton.elim _ _
      rw [hd]
      simp [σ]
    unfold referenceDensityGroupedCycleWeight
    simp_rw [Pi.zero_apply, hsum]
    have he := referenceLatticeCarrierCycleOrderWeight_eq_retained (referenceLatticeDatum profile B hB N) (χ i)
      (1 : Equiv.Perm A) (fun _ => 0)
    simp only [Equiv.Perm.one_apply] at he
    rw [he, hcard, pow_one]
    simp only [sub_self, forall_const, ite_true]
    change (referenceLatticeDatum profile B hB N).volume⁻¹ *
      (∑ b : A → ReferenceLatticeRetainedMode profile B hB N,
        ∏ j, referenceLatticePropagatorMultiplier profile B hB N (χ i) (b j)) = 0
    have hprod (b : A → ReferenceLatticeRetainedMode profile B hB N) :
        (∏ j, referenceLatticePropagatorMultiplier profile B hB N (χ i) (b j)) =
          referenceLatticePropagatorMultiplier profile B hB N (χ i) (b i) := by
      rw [Fintype.prod_unique]
      rfl
    simp_rw [hprod]
    let e : (A → ReferenceLatticeRetainedMode profile B hB N) ≃ ReferenceLatticeRetainedMode profile B hB N :=
      { toFun := fun b => b i
        invFun := fun k _ => k
        left_inv := fun b => funext fun j => congrArg b (Subsingleton.elim i j)
        right_inv := fun _ => rfl }
    have he' := Fintype.sum_equiv e
      (fun b => referenceLatticePropagatorMultiplier profile B hB N (χ i) (b i))
      (referenceLatticePropagatorMultiplier profile B hB N (χ i)) (fun _ => rfl)
    rw [he']
    have h := referenceLattice_odd_raw_trace_eq_zero profile B hB N (χ i) 1 (by decide)
    have hz : (∑ k : ReferenceLatticeRetainedMode profile B hB N,
        referenceLatticePropagatorMultiplier profile B hB N (χ i) k) = 0 := by
      simpa only [pow_one, referenceLatticePropagatorMultiplier,
        referenceLatticeRawPropagatorMultiplier] using h
    rw [hz, mul_zero]
  · exact referenceLatticeCarrierGroupedCycleWeight_eq_zero_of_totalTransfer_ne_zero (referenceLatticeDatum profile B hB N) χ p
      (by rwa [Fintype.sum_unique])

end TiltedIsing.Impl.RG
