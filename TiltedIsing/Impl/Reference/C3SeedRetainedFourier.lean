-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
public import TiltedIsing.Impl.Reference.C3SeedRestorePhase
import all TiltedIsing.Impl.Reference.C3QuarticSlowProbeMass
import Mathlib.Tactic

/-! # Signed Fourier expansion of the ordinary retained UV coordinate -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem retainedProbe_apply
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (x : ℝ × ℝ) (i : Fin (irDim c L)) (p : Bool) :
    let m := (irEquiv c L).symm i
    packet7C3RetainedPositionProbe c L T a β x (phiIdx i p) =
      if β = (decide (m.2 = 1), !p) then
        (a⁻¹ * ((T : ℂ)^2)⁻¹) * (if p then 1 else -1) *
          Complex.exp (referenceDensityTorusRawFourierPhase T m.1.val
            (packet7C3RetainedPhaseSign (!p) • x))
      else 0 := by
  classical
  intro m
  unfold packet7C3RetainedPositionProbe
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single m]
  · rw [show irEquiv c L m = i from (irEquiv c L).apply_symm_apply i]
    rcases β with ⟨b,q⟩
    have hc : (b = decide (m.2 = 1)) ↔ (decide (m.2 = 1) = b) := eq_comm
    cases p <;> cases q <;>
      simp only [packet7C3RetainedPhaseSign, Prod.mk.injEq, hc, phiIdx_inj, Bool.not_true,
        Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, and_true, and_false,
        ite_true, ite_false, one_smul, neg_one_smul, mul_one, mul_zero] <;>
      split_ifs <;> ring
  · intro k _ hk
    have he : phiIdx i p ≠ phiIdx (irEquiv c L k) (!β.2) := by
      intro h
      exact hk ((irEquiv c L).injective
        ((phiIdx_inj.mp h).1.symm.trans ((irEquiv c L).apply_symm_apply i).symm))
    simp only [he, ite_false, mul_zero]
  · exact fun hm => (hm (Finset.mem_univ m)).elim

private theorem retainedCoordinate_eq_det {d l : ℕ} (hl : 2*d = l)
    (u : Finset (Fin l)) (v : Fin u.card → Fin l → ℂ) :
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin l))).coord u
      (ExteriorAlgebra.ιMulti ℂ u.card v) =
        (Matrix.of fun i j => v i (u.orderEmbOfFin rfl j)).det := by
  subst l
  exact occupiedExterior_coord_eq_det u v

/-- On an ordered retained exterior word, the ordinary Haar test is
the signed permutation sum of the actual antiperiodic leg characters.
The common inverse field conversion and inverse area occur once per
leg. Each permutation allocates the native chirality and colour labels. -/
theorem packet7C3WardRetainedTest_eq_fourierSum
    (c L T : ℝ) (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool)
    (hu : ∀ k, u.orderEmbOfFin rfl k = phiIdx (i k) (p k))
    (β : Fin u.card → Bool × Bool) (x : (Fin u.card ⊕ Fin 0) → ℝ × ℝ) :
    let m k := (irEquiv c L).symm (i k)
    let labels k := (decide ((m k).2 = 1), !(p k))
    packet7C3WardRetainedTest c L T a u β Fin.elim0 x =
      (a⁻¹ * ((T : ℂ)^2)⁻¹)^u.card * (∏ k, if p k then (1 : ℂ) else -1) *
        ∑ π : Equiv.Perm (Fin u.card), (π.sign : ℂ) *
          (if β = labels ∘ π then packet7C3RetainedFourierPhase T
            (fun k => (m (π k)).1.val) (fun k => !(p (π k))) x else 0) := by
  classical
  intro m labels
  unfold packet7C3WardRetainedTest
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have hlen : 2 * (2 * irDim c L) = 4 * irDim c L := by omega
  rw [show TwoBlock.basis (irDim c L) =
    Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4*irDim c L))) from rfl,
    retainedCoordinate_eq_det hlen, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Matrix.transpose_apply, Matrix.of_apply, hu, retainedProbe_apply]
  by_cases hβ : β = labels ∘ π
  · rw [ite_eq_left hβ]
    have hlabel k : β k = (decide ((m (π k)).2 = 1), !p (π k)) := congrFun hβ k
    simp only [m, hlabel, ite_true, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, packet7C3RetainedFourierPhase]
    rw [Equiv.prod_comp π (fun k => if p k then (1 : ℂ) else -1)]
    ring
  · rw [ite_eq_right hβ, mul_zero, mul_zero]
    obtain ⟨k, hk⟩ : ∃ k, β k ≠ (labels ∘ π) k := by
      by_contra! h
      exact hβ (funext h)
    have hz : (∏ j, if β j = (decide (((irEquiv c L).symm (i (π j))).2 = 1), !p (π j))
        then (a⁻¹ * ((T : ℂ)^2)⁻¹) * (if p (π j) then 1 else -1) *
          Complex.exp (referenceDensityTorusRawFourierPhase T
            ((irEquiv c L).symm (i (π j))).1.val
            (packet7C3RetainedPhaseSign (!p (π j)) • x (.inl j)))
        else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      exact ite_eq_right hk
    rw [hz, mul_zero]

end TiltedIsing.Impl.Reference
