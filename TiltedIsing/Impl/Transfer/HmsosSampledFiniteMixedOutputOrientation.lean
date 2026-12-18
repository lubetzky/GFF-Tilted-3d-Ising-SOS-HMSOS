-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCanonicalSlots
import TiltedIsing.Impl.RG.JetKernelOneStepAlternatingMass
import Mathlib.Tactic

/-! # Output orientation on the original retained occurrences -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped BigOperators

/-- Extract equality of signed factors from equality on distinct
retained occurrence variables. The original physical labels can
repeat since the probe variables are indexed by occurrences. -/
theorem hmsosSampledShell_retainedCoefficient_eq_of_polynomial
    {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : ℂ)
    (h : a • ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n) =
        b • ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n ∘ π)) :
    a = (π.sign : ℂ) * b := by
  have hπ : ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n ∘ π) =
      (π.sign : ℂ) • ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n) := by
    simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using
      (ExteriorAlgebra.ιMulti ℂ n).map_perm (renormalizedExternalVectors n) π
  have hh := congrArg ((monomialBasis n).coord (renormalizedExternalMonomial n)) h
  rw [hπ] at hh
  simp only [smul_smul, map_smul, renormalizedExternalVectors_monomial, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hh
  exact hh.trans (mul_comm _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Reordering an individual output word, together with its sign, leaves
its alternating coefficient unchanged at every requested word. The
identity permits repeated physical labels and works before summing the
selected terms or taking their norms (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_alternatingSingleWord_perm
    {X : Type*} {n : ℕ} (q out : Fin n → X) (π : Equiv.Perm (Fin n)) (c : ℂ) :
    let row (x : Fin n → X) := by classical exact if out = x then c else 0
    let row' (x : Fin n → X) := by
      classical exact if out ∘ π = x then (π.sign : ℂ) * c else 0
    (∑ σ : Equiv.Perm (Fin n), (σ.sign : ℂ) * row' (q ∘ σ)) =
      ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℂ) * row (q ∘ σ) := by
  classical
  intro row row'
  rw [← Equiv.sum_comp (Equiv.mulRight π) (fun σ : Equiv.Perm (Fin n) =>
    (σ.sign : ℂ) * row' (q ∘ σ))]
  apply Finset.sum_congr rfl
  intro σ _
  have he : out ∘ π = q ∘ (σ * π : Equiv.Perm (Fin n)) ↔ out = q ∘ σ := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (π.symm i)
      simpa only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using hi
    · intro h
      rw [h]
      rfl
  have hs : (π.sign : ℂ) * (π.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
  change (((σ * π : Equiv.Perm (Fin n)).sign : ℂ) *
      row' (q ∘ (σ * π : Equiv.Perm (Fin n)))) = _
  by_cases hq : out = q ∘ σ
  · simp only [row, row', ite_eq_left hq, ite_eq_left (he.mpr hq), map_mul,
      Units.val_mul, Int.cast_mul, mul_assoc]
    rw [← mul_assoc ((π.sign : ℂ)), hs, one_mul]
  · simp only [row, row', ite_eq_right hq, ite_eq_right (fun h => hq (he.mp h)), mul_zero]

end TiltedIsing.Impl.Transfer

end
