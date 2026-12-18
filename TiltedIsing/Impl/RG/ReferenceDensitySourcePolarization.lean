-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusCoefficient
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic

/-! # Fourier polarization of arbitrary finite density-source tests -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The original coefficient is the finite multilinear sum of its
unit-coefficient character pairings, with each source independently
selecting a chirality and Fourier transfer. -/
theorem referenceDensityTorusPolarizedCoefficient_eq_characterSum
    {m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) :
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      ∑ a : (i : Fin m) → {a // a ∈ J i}, (∏ i, (a i).val.coefficient) *
        referenceDensityTorusPolarizedCoefficient L hL N vHat
          (fun i => {⟨(a i).val.chirality, (a i).val.momentum, 1⟩}) r := by
  classical
  let E := gaussianExpectationLinearMap (referenceDensityTorusFullKernel L hL N)
    (referenceDensityTorusFullKernelDet_ne_zero L hL N)
  let A := Grassmann.Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))
  let M : MultilinearMap ℂ (fun _ : Fin m ⊕ Fin r => A) ℂ :=
    firstSourceCumulantMultilinear (V := Fin m ⊕ₗ Fin r) E
  let F := M.currySum
  let V : Fin r → A := fun _ => referenceDensityTorusInteraction L hL N 1 vHat
  let Z (i : Fin m) (a : {a // a ∈ J i}) := referenceDensityTorusDensityFourier L hL N
    a.val.chirality a.val.momentum
  have hE : E 1 = 1 := by
    dsimp only [E]
    rw [gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  have hpolar (I : Fin m → ReferenceDensityTorusSource) :
      referenceDensityTorusPolarizedCoefficient L hL N vHat I r =
        (r.factorial : ℂ)⁻¹ * F (fun j => referenceDensityTorusSourceInsertion L hL N (I j)) V := by
    let X : Fin m ⊕ₗ Fin r → A :=
      Sum.elim (fun j => referenceDensityTorusSourceInsertion L hL N (I j)) V
    change (r.factorial : ℂ)⁻¹ * (firstSourceExternalLogMomentPolynomial
      (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))) = _
    rw [referenceDensityLog_apply E hE X]
    rfl
  have hJ (i : Fin m) : referenceDensityTorusSourceInsertion L hL N (J i) =
      ∑ a : {a // a ∈ J i}, a.val.coefficient • Z i a := by
    rw [referenceDensityTorusSourceInsertion, Finset.univ_eq_attach]
    exact (Finset.sum_attach (J i) (fun a => a.coefficient •
      referenceDensityTorusDensityFourier L hL N a.chirality a.momentum)).symm
  have hselect (a : (i : Fin m) → {a // a ∈ J i}) :
      (fun i => referenceDensityTorusSourceInsertion L hL N
        {⟨(a i).val.chirality, (a i).val.momentum, 1⟩}) = fun i => Z i (a i) := by
    funext i
    simp [referenceDensityTorusSourceInsertion, Z]
  simp_rw [hpolar, hJ, hselect]
  rw [F.map_sum]
  simp_rw [F.map_smul_univ, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end TiltedIsing.Impl.RG
