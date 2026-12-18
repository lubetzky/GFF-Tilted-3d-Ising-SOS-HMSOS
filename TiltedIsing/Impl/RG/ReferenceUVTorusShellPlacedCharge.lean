-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedBBF
import TiltedIsing.Impl.RG.FirstTreesUnbalancedChoices
import Mathlib.Tactic

/-! # Colour balance of the placed spatial cumulant -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

/-- An unbalanced placement vanishes pointwise before any variation
estimate. The fast colours count actual shell occurrences, while
surviving generators are fixed by the colour change. -/
theorem referenceUV_torusPlacedCumulant_eq_zero_of_unbalanced
    {b d t : ℕ} {f q : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (s : ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ)
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite ≠
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack) :
    gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h + (s : ℤ)) M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)) = 0 := by
  let a := jetKernelOneStepInputFamily f
  let σ := jetKernelOneStepInputEnum f
  let role := referenceUV_torusPlacedRole β κ
  let χ j := (β (σ.symm j).1 (σ.symm j).2).1
  let y j := x (σ.symm j).1 (.inl (σ.symm j).2)
  let B := fun j => referenceUV_positionProbe L hL M (χ j) (y j)
  let W := fun j => referenceUV_positionProbe L hL M (χ j) (-y j)
  let E := fun j => (κ (σ.symm j).1 (σ.symm j).2).elim 0 e
  let g := (firstStepGaussianLinearGeneratorMap B W).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let V := firstTreeRoleVectors role id id E
  have hw (i : Fin b) :
      ExteriorAlgebra.map g (a.insertion V i) =
        referenceUV_torusPlacedWord L hL M β κ e i (x i) := by
    rw [GaussianOccurrenceFamily.insertion_map_linear]
    simp only [a, GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, referenceUV_torusPlacedWord,
      List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext l
    apply congrArg (ExteriorAlgebra.ι ℂ)
    change g (V (σ ⟨i,l⟩)) = _
    have hh : σ.symm (σ ⟨i,l⟩) = ⟨i,l⟩ := σ.symm_apply_apply ⟨i,l⟩
    have hr : role (σ ⟨i,l⟩) = (match κ i l with
      | some _ => FirstTreeFieldRole.external
      | none => if (β i l).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) := by
      change (match κ (σ.symm (σ ⟨i,l⟩)).1 (σ.symm (σ ⟨i,l⟩)).2 with
        | some _ => FirstTreeFieldRole.external
        | none => if (β (σ.symm (σ ⟨i,l⟩)).1 (σ.symm (σ ⟨i,l⟩)).2).2 then
            FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = _
      rw [hh]
    cases hκ : κ i l <;> cases hβ : (β i l).2 <;>
      simp [g, V, firstTreeRoleVectors, hr, B, W, χ, y, E, hh,
        hκ, hβ, referenceUV_positionFieldVector] <;> rw [hh] <;> simp [hκ]
  simp_rw [← hw]
  rw [referenceUV_covarianceCumulant_linear]
  exact firstTreeUnbalancedChoice_cumulant _ a role id id E (Ne.symm hc)

end TiltedIsing.Impl.RG
