-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCompensatorEntries
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
import Mathlib.Tactic

/-! # Exterior realization of the onsite compensator -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

private theorem vacuumPlanarSpatial_delta_sum
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Fin 2 → JetLeg) (g : JetLeg → M) :
    ((2 : ℕ).factorial : ℂ)⁻¹ •
      (∑ a : Fin 2 → JetLeg, jetWordDelta b a • ExteriorAlgebra.ιMulti ℂ 2 (g ∘ a)) =
        ExteriorAlgebra.ιMulti ℂ 2 (g ∘ b) := by
  classical
  let w (a : Fin 2 → JetLeg) := ExteriorAlgebra.ιMulti ℂ 2 (g ∘ a)
  have hdelta (a : Fin 2 → JetLeg) :
      jetWordDelta b a =
        ∑ σ : Equiv.Perm (Fin 2), if a ∘ σ = b then (σ.sign : ℂ) else 0 := by
    change (Matrix.of (fun i j : Fin 2 => if a i = b j then (1 : ℂ) else 0)).det = _
    rw [Matrix.det_apply']
    simp only [Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : a ∘ σ = b
    · have hcomp (i : Fin 2) : a (σ i) = b i := congrFun h i
      simp only [hcomp, ite_true, Finset.prod_const_one, mul_one, h]
    · have hne : ∃ i, a (σ i) ≠ b i := by
        by_contra! hall
        exact h (funext hall)
      obtain ⟨i,hi⟩ := hne
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  change ((2 : ℕ).factorial : ℂ)⁻¹ • (∑ a, jetWordDelta b a • w a) = w b
  simp only [hdelta, Finset.sum_smul]
  rw [Finset.sum_comm]
  have hf (σ : Equiv.Perm (Fin 2)) :
      (∑ a : Fin 2 → JetLeg, (if a ∘ σ = b then (σ.sign : ℂ) else 0) • w a) = w b := by
    have h₀ : (b ∘ σ.symm) ∘ σ = b := by funext i; simp
    rw [Finset.sum_eq_single (b ∘ σ.symm)]
    · rw [ite_eq_left h₀]
      have h := (ExteriorAlgebra.ιMulti ℂ 2).map_perm (g ∘ (b ∘ σ.symm)) σ
      rw [Function.comp_assoc, h₀] at h
      simpa only [w, Units.smul_def, Int.cast_smul_eq_zsmul] using h.symm
    · intro a _ ha
      rw [ite_eq_right, zero_smul]
      intro he
      apply ha
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun he (σ.symm i)
    · simp
  simp_rw [hf]
  have hfct : ((2 : ℕ).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hfct, one_smul]

private theorem vacuumPlanarSpatial_onsiteQuadratic_polynomial
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (p : Fin 2 → ℝ × ℝ) (V : Finset Pt) (g : JetLeg × V → M)
    (w : Fin 2) (j : JetMultiIndex) (c : ℂ) :
    ((2 : ℕ).factorial : ℂ)⁻¹ •
      (∑ a : Fin 2 → JetLeg, ∑ x : Fin 2 → V,
        (jetLocalQuadratic p w j c).value 2 a (fun i => (x i).val) •
          ExteriorAlgebra.ιMulti ℂ 2 (fun i => g (a i,x i))) =
      ∑ x : V, c • ExteriorAlgebra.ιMulti ℂ 2 (fun i => g (jetQuadraticWord w j i,x)) := by
  classical
  have hrestrict (a : Fin 2 → JetLeg) :
      (∑ x : Fin 2 → V, (jetLocalQuadratic p w j c).value 2 a (fun i => (x i).val) •
          ExteriorAlgebra.ιMulti ℂ 2 (fun i => g (a i,x i))) =
        ∑ x : V, (c * jetWordDelta (jetQuadraticWord w j) a) •
          ExteriorAlgebra.ιMulti ℂ 2 (fun i => g (a i,x)) := by
    let f (x : Fin 2 → V) :=
      (jetLocalQuadratic p w j c).value 2 a (fun i => (x i).val) •
        ExteriorAlgebra.ιMulti ℂ 2 (fun i => g (a i,x i))
    let e := (finTwoArrowEquiv V).symm
    change ∑ x, f x = _
    rw [← e.sum_comp f, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single x]
    · have h : e (x,x) = fun _ => x := by
        funext i
        fin_cases i <;> rfl
      simp only [f, h, jetLocalQuadratic, JetKernel.onsite, dite_true, forall_const, ite_true,
        Fin.cast_refl, Function.comp_id]
    · intro y _ h
      have hne : ¬ ∀ i j, (e (x,y) i).val = (e (x,y) j).val :=
        fun he => h (Subtype.ext ((he 0 1).symm))
      simp only [f, jetLocalQuadratic, JetKernel.onsite, dite_true, hne, ite_false,
        zero_smul]
    · simp
  simp_rw [hrestrict]
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [mul_smul, ← Finset.smul_sum]
  rw [smul_comm]
  exact congrArg (c • ·) (vacuumPlanarSpatial_delta_sum (jetQuadraticWord w j)
    (fun a => g (a,x)))

/-- Summing the ordered bilinear coefficients of the compensating jet on
retained positions gives exactly one copy of each onsite monomial. -/
theorem vacuumPlanarSpatial_compensatingJet_polynomial
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ) (V : Finset Pt)
    (g : JetLeg × V → M) :
    ((2 : ℕ).factorial : ℂ)⁻¹ •
      (∑ a : Fin 2 → JetLeg, ∑ x : Fin 2 → V,
        (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).value 2 a
          (fun i => (x i).val) • ExteriorAlgebra.ιMulti ℂ 2 (fun i => g (a i,x i))) =
      ∑ j : Fin 2 × Option (Fin 2), ∑ x : V,
        lastMode_compensatingJetCoefficient P j.1 j.2 • ExteriorAlgebra.ιMulti ℂ 2
          (fun i => g (jetQuadraticWord j.1 (j.2.elim JetMultiIndex.zero JetMultiIndex.unit) i,x)) := by
  classical
  rw [vacuumPlanarSpatial_compensatingJet_eq_localize]
  simp only [JetKernel.finSum, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2 → V)))]
  rw [← Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact vacuumPlanarSpatial_onsiteQuadratic_polynomial p V g j.1
    (j.2.elim JetMultiIndex.zero JetMultiIndex.unit) (lastMode_compensatingJetCoefficient P j.1 j.2)

end TiltedIsing.Impl.RG.Packet3

