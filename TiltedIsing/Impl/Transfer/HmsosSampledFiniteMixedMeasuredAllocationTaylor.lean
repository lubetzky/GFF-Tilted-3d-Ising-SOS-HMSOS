-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialAllocatedDerivative
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic.Ring

/-! # Canonically labelled Taylor coefficients of the measured child product -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The finite measured endpoint product has the same canonical Taylor
allocation coefficient as the lift histories. This applies to the
periodized endpoint functions of the amplitude once they are analytic.
The factorial is the global Taylor factorial and each child retains
the factorial of its own label fibre (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_productTaylor_eq_canonicalAllocations
    {I : Type*} [Fintype I] [DecidableEq I] {E : Finset CoefficientRgEdge} {m : ℕ}
    (f : I → CoefficientRgFiniteSource E → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (e : Fin m → E) (c : ℂ) :
    let labels (owner : Fin m → I) (i : I) := (Fintype.equivFin {l : Fin m // owner l = i}).symm
    coefficientRgSourceTaylorReadout (fun A => c * ∏ i, f i A) e =
      c * (m.factorial : ℂ)⁻¹ * ∑ owner : Fin m → I, ∏ i,
        ((Fintype.card {l : Fin m // owner l = i}).factorial : ℂ) *
          coefficientRgSourceTaylorReadout (f i) (fun l => e (labels owner i l).val) := by
  intro labels
  let v (i : Fin m) : CoefficientRgFiniteSource E := Pi.single (e i) 1
  let product (A : CoefficientRgFiniteSource E) := ∏ i, f i A
  have hAnalytic : AnalyticAt ℂ product 0 := Finset.univ.analyticAt_fun_prod (fun i _ => hf i)
  have hScale : iteratedFDeriv ℂ m (fun A => c * ∏ i, f i A) 0 v =
      c * iteratedFDeriv ℂ m product 0 v :=
    by
      change iteratedFDeriv ℂ m (fun A => c • product A) 0 v = _
      rw [iteratedFDeriv_const_smul_apply' hAnalytic.contDiffAt]
      rfl
  have hProduct : iteratedFDeriv ℂ m product 0 v = ∑ owner : Fin m → I, ∏ i,
      sourceDirectionalDerivative (sourceAllocatedDirections owner v i) (f i) 0 :=
    iteratedFDeriv_prod_eq_sourceAllocations f hf m v
  unfold coefficientRgSourceTaylorReadout
  change ((m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m (fun A => c * ∏ i, f i A) 0 v) = _
  rw [hScale, hProduct, mul_left_comm, ← mul_assoc]
  apply congrArg (fun z => c * (m.factorial : ℂ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨k, provided, hList⟩ := sourceAllocatedDirections_exists_enumeration owner i
  have hSize : Fintype.card {l : Fin m // owner l = i} = k := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr provided).symm
  subst k
  rw [hList v, sourceDirectionalDerivative_ofFn (hf i)]
  let ofSize := Fintype.card {l : Fin m // owner l = i}
  let u (l : Fin ofSize) : CoefficientRgFiniteSource E := v (labels owner i l).val
  let σ := provided.trans (labels owner i).symm
  have hu : (fun l => v (provided l).val) = u ∘ σ := by
    funext l
    exact congrArg (fun j : {l : Fin m // owner l = i} => v j.val)
      ((labels owner i).apply_symm_apply (provided l)).symm
  rw [hu, (hf i).contDiffAt.iteratedFDeriv_comp_perm u σ]
  change iteratedFDeriv ℂ ofSize (f i) 0 u =
    ((ofSize.factorial : ℂ) * ((ofSize.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ ofSize (f i) 0 u))
  rw [← mul_assoc, mul_inv_cancel₀, one_mul]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

end TiltedIsing.Impl.Transfer

end
