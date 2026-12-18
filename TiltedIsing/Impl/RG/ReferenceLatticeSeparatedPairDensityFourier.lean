-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairDensityTransfer
public import TiltedIsing.Impl.RG.ReferenceLatticeWardDensityTransport
import all TiltedIsing.Impl.RG.ReferenceLatticeWardFourierInversion
import all TiltedIsing.Impl.RG.ReferenceUVBareTwoSourceCumulant
import Mathlib.Tactic

/-! # Finite position reconstruction for the equal-chirality Ward channel -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The two-label terminal coefficient is the connected difference of the
normalized one- and two-point moments. -/
theorem referenceLatticeTerminalCoefficient_two (M : Finset (Fin 2) → ℂ) (Z : ℂ) :
    referenceTorus_terminalCoefficient M Z = M Finset.univ / Z - M {0} * M {1} / Z ^ 2 := by
  classical
  let A (S : Finset (Fin 2)) := M S / Z
  let T (r : ℕ) (f : Fin 2 → Fin r) := ∏ j, A (Finset.univ.filter fun i => f i = j)
  have h₁ : (∑ f : Fin 2 → Fin 1, if Function.Surjective f then T 1 f else 0) = A Finset.univ := by
    have hs (f : Fin 2 → Fin 1) : Function.Surjective f :=
      fun j => ⟨0, Subsingleton.elim _ _⟩
    have hf (f : Fin 2 → Fin 1) (j : Fin 1) : (Finset.univ.filter fun i => f i = j) =
        Finset.univ := Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _
    simp only [T, hs, hf, ite_true, Fintype.prod_unique, Fintype.sum_unique]
  have h₂ : (∑ f : Fin 2 → Fin 2, if Function.Surjective f then T 2 f else 0) =
      A {0} * A {1} + A {1} * A {0} := by
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun f : Fin 2 → Fin 2 => Function.Surjective f) = {![0,1], ![1,0]} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        two_surjective_labels]
    have hdiff : (![0,1] : Fin 2 → Fin 2) ≠ ![1,0] :=
      fun h => (by decide : (0 : Fin 2) ≠ 1) (congrFun h 0)
    rw [hf, Finset.sum_pair hdiff]
    have ha : (Finset.univ.filter fun i : Fin 2 => (![0,1] : Fin 2 → Fin 2) i = 0) = {0} := by decide
    have hb : (Finset.univ.filter fun i : Fin 2 => (![0,1] : Fin 2 → Fin 2) i = 1) = {1} := by decide
    have hc : (Finset.univ.filter fun i : Fin 2 => (![1,0] : Fin 2 → Fin 2) i = 0) = {1} := by decide
    have hd : (Finset.univ.filter fun i : Fin 2 => (![1,0] : Fin 2 → Fin 2) i = 1) = {0} := by decide
    simp only [T, Fin.prod_univ_two, ha, hb, hc, hd]
  dsimp only [T, A] at h₁ h₂
  rw [referenceTorus_terminalCoefficient, referenceUV_labeledLog_coeff,
    show (Finset.range (Fintype.card (Fin 2) + 1)).erase 0 = {1,2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  calc
    _ = (((-1 : ℂ) ^ (1 - 1 : ℕ)) / ((1 : ℕ) : ℂ)) • (M Finset.univ / Z) +
        (((-1 : ℂ) ^ (2 - 1 : ℕ)) / ((2 : ℕ) : ℂ)) •
          (M {0} / Z * (M {1} / Z) + M {1} / Z * (M {0} / Z)) := by
      congr 1
      · congr 1
        refine Eq.trans (Finset.sum_congr (by ext; simp) fun f _ => ?_) h₁
        by_cases hf : Function.Surjective f
        · simp only [ite_eq_left hf]
        · simp only [ite_eq_right hf]
      · congr 1
        refine Eq.trans (Finset.sum_congr (by ext; simp) fun f _ => ?_) h₂
        by_cases hf : Function.Surjective f
        · simp only [ite_eq_left hf]
        · simp only [ite_eq_right hf]
    _ = _ := by
      norm_num [smul_eq_mul]
      ring

/-- The finite equal-chirality position covariance is the Fourier sum of
the same connected two-source readouts used for the fixed-transfer limit.
Only opposite Fourier labels occur, including the zero-transfer term. -/
theorem referenceLatticeTwoEdgeCovariance_same_eq_fourierSum
    (P : GMT20WardTorusParameters) (hZ : P.wavefunction.val = 1) (hΔ : P.discriminant.val = 1)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (ω : Bool) (x : ℝ × ℝ) :
    let D := referenceLatticeDatum χ B hB N
    let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
    let J (p : ℤ × ℤ) : Fin 2 → ReferenceDensityTorusSource :=
      fun i => if i = 0 then {⟨ω, p, 1⟩} else {⟨ω, -p, 1⟩}
    let W p A := referenceLatticeCarrierWardInsertion D (P.bareQuartic : ℂ) v
      (referenceLatticeCarrierHigherSourceProduct D (J p) A)
    referenceLatticeTwoEdgeCovariance P χ B hB N false ω ω (referenceLatticeWardDualPosition P x) =
      ∑ p ∈ referenceLatticeCarrierDifferenceSet D,
        referenceLatticeDifferencePhase B x p * referenceTorus_terminalCoefficient (W p) (W p ∅) := by
  intro D v J W
  let pm := referenceLatticePeriodicMomentum B
  let vol := referenceLatticeVolume B
  let hvol := (referenceLatticeVolume_pos B hB).ne'
  let E := referenceLatticeWardInsertionLinear P D pm vol hvol
  let A := referenceLatticeCarrierDensityFourier D ω
  let S := referenceLatticeCarrierDifferenceSet D
  have he (F) : E F = referenceLatticeGMT20WardInsertion P χ B hB N F :=
    referenceLatticeWardInsertionLinear_apply P D pm vol hvol F
  have hleft : referenceLatticeCarrierDensity D ω x =
      ∑ p ∈ S, referenceLatticeDifferencePhase B x p • A p := rfl
  have hright : referenceLatticeCarrierDensity D ω 0 = ∑ p ∈ S, (1 : ℂ) • A p := by
    change (∑ p ∈ S, referenceLatticeDifferencePhase B 0 p • A p) = _
    exact Finset.sum_congr rfl fun p _ => by simp [referenceLatticeDifferencePhase]
  have hz : referenceLatticeWardDualPosition P 0 = 0 := by
    simp [referenceLatticeWardDualPosition, momentumPairing]
  have hc : referenceLatticeTwoEdgeCovariance P χ B hB N false ω ω
        (referenceLatticeWardDualPosition P x) =
      referenceLatticeWardPairing E (referenceLatticeCarrierDensity D ω x)
        (referenceLatticeCarrierDensity D ω 0) := by
    let X := referenceLatticeTwoEdgeBilinear P χ B hB N false ω (referenceLatticeWardDualPosition P x)
    let Y := referenceLatticeTwoEdgeBilinear P χ B hB N false ω 0
    have hPair : referenceLatticeTwoEdgeCovariance P χ B hB N false ω ω
          (referenceLatticeWardDualPosition P x) = referenceLatticeWardPairing E X Y := by
      simp only [referenceLatticeTwoEdgeCovariance, referenceLatticeCarrierTwoEdgeCovariance,
        referenceLatticeWardPairing, E, referenceLatticeWardInsertionLinear_apply, X, Y,
        referenceLatticeTwoEdgeBilinear, D, pm, vol]
    rw [hPair]
    have hX := referenceLatticeTwoEdgeBilinear_density_eq_neg_adapted P χ B hB N ω x
    have hY := referenceLatticeTwoEdgeBilinear_density_eq_neg_adapted P χ B hB N ω (0 : ℝ × ℝ)
    rw [hz] at hY
    rw [show X = _ from hX, show Y = _ from hY]
    simp [referenceLatticeWardPairing, D]
  rw [hc, hleft, hright, referenceLatticeWardPairing_sum_left]
  apply Finset.sum_congr rfl
  intro p hp
  rw [referenceLatticeWardPairing_sum_right]
  simp only [one_mul]
  rw [Finset.sum_eq_single_of_mem (-p) (referenceLattice_neg_mem_differenceSet χ B hB N hp)]
  · congr 1
    have hunit (F) : E F =
        referenceLatticeCarrierWardInsertion D (P.bareQuartic : ℂ) v F := by
      rw [he]
      exact referenceLatticeGMT20WardInsertion_eq_unit_normalization P hZ hΔ χ B hB N F
    have hJ₀ : J p 0 = {⟨ω, p, 1⟩} := by simp [J]
    have hJ₁ : J p 1 = {⟨ω, -p, 1⟩} := by simp [J]
    rw [referenceLatticeTerminalCoefficient_two, referenceLatticeWardPairing]
    simp only [W, hunit, referenceLatticeCarrierHigherSourceProduct, Finset.prod_empty,
      Finset.prod_singleton, Subalgebra.coe_one, Fin.prod_univ_two, Subalgebra.coe_mul,
      hJ₀, hJ₁, referenceLatticeCarrierSourceInsertion, Finset.sum_singleton, one_smul, A]
  · intro k _ hk
    unfold referenceLatticeWardPairing
    simp only [E, referenceLatticeWardInsertionLinear_apply]
    exact referenceLatticeWardConnected_densityFourier_eq_zero P D pm vol hvol ω ω p k
      (fun h => hk (eq_neg_of_add_eq_zero_right h))

end TiltedIsing.Impl.RG
