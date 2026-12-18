-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowSelected
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowSelected
import TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
import TiltedIsing.Impl.RG.ReferenceLatticeUVNaturality
import Mathlib.Tactic

/-! # Exact multiplicity of every selected output coordinate -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster

private theorem planeTopCumulant_smul_slots {s q m : ℕ} (degree : Fin s → ℕ)
    (C : Matrix (Fin q) (Fin q) ℂ)
    (a : PlaneSlot degree → ℂ) (u : PlaneSlot degree → GeneratorSpace q × GeneratorSpace m) :
    gaussianCovarianceJointCumulant C (fun i : Fin s =>
      ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => a ⟨i, j⟩ • u ⟨i, j⟩)) =
      (∏ b, a b) • gaussianCovarianceJointCumulant C (fun i : Fin s =>
        ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => u ⟨i, j⟩)) := by
  classical
  let E := Fintype.equivFin (PlaneSlot degree)
  let M := firstTreeCumulantMultilinear (d := m) C (planeTopOccurrenceFamily degree E)
  have he (f : PlaneSlot degree → GeneratorSpace q × GeneratorSpace m) :
      M (f ∘ E.symm) = gaussianCovarianceJointCumulant C (fun i : Fin s =>
        ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => f ⟨i, j⟩)) := by
    rw [show M (f ∘ E.symm) = gaussianCovarianceJointCumulant C
      ((planeTopOccurrenceFamily degree E).insertion (f ∘ E.symm)) from
        firstTreeCumulantMultilinear_apply C _ _]
    congr 1
    funext i
    rw [planeTopOccurrenceFamily_insertion]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [← he u, ← he (fun b => a b • u b)]
  change M (fun k => a (E.symm k) • u (E.symm k)) = _
  rw [M.map_smul_univ]
  congr 1
  exact E.symm.prod_comp a

/-- The selected term reads zero unless each specified retained
coordinate occurs exactly once. The comparison follows by multiplying
just that coordinate by two before and after integration. -/
theorem planeTopSelectedCoefficient_eq_zero_of_count_ne_one {s q m : ℕ}
    (degree : Fin s → ℕ) (C : Matrix (Fin q) (Fin q) ℂ)
    (out : PlaneSlot degree → Option (Fin (2 * m)))
    (u : PlaneSlot degree → GeneratorSpace q × GeneratorSpace m)
    (hfast : ∀ b, out b = none → (u b).2 = 0)
    (hslow : ∀ b j, out b = some j → ∃ c : ℂ, u b = (0, c • Pi.single j 1))
    (j : Fin (2 * m))
    (hcount : (Finset.univ.filter (fun b => out b = some j)).card ≠ 1) :
    topCoefficient m (gaussianCovarianceJointCumulant C (fun i : Fin s =>
      ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun k => u ⟨i,k⟩))) = 0 := by
  classical
  let a (t : Fin (2 * m)) : ℂ := if t = j then 2 else 1
  let L := (Pi.basisFun ℂ (Fin (2 * m))).constr ℂ fun t => a t • Pi.basisFun ℂ (Fin (2 * m)) t
  let g (b : PlaneSlot degree) : ℂ := if out b = some j then 2 else 1
  let X (i : Fin s) := ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun k => u ⟨i,k⟩)
  let Y := gaussianCovarianceJointCumulant C X
  have hL (t : Fin (2 * m)) : L (Pi.single t 1) = a t • Pi.single t 1 := by
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis, Pi.basisFun_apply]
  have hu (b : PlaneSlot degree) :
      ((LinearMap.id : GeneratorSpace q →ₗ[ℂ] GeneratorSpace q).prodMap L) (u b) =
        g b • u b := by
    cases hb : out b with
    | none =>
      simp [LinearMap.prodMap_apply, hfast b hb, g, hb]
      exact Prod.ext rfl (hfast b hb).symm
    | some t =>
      obtain ⟨c, hc⟩ := hslow b t hb
      simp only [hc, LinearMap.prodMap_apply, LinearMap.id_apply, map_smul, hL, Prod.smul_mk, smul_zero,
        smul_smul, a, g, hb, Option.some.injEq]
      rw [mul_comm c (if t = j then (2 : ℂ) else 1)]
  have hX (i : Fin s) :
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace q →ₗ[ℂ] GeneratorSpace q).prodMap L) (X i) =
        ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun k => g ⟨i,k⟩ • u ⟨i,k⟩) := by
    dsimp only [X]
    rw [ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext k
    exact hu ⟨i,k⟩
  have hY : siteScaleBy a Y = (∏ b, g b) • Y := by
    change ExteriorAlgebra.map L (gaussianCovarianceJointCumulant C X) = _
    rw [← referenceLatticeUV_jointCumulant_map C L X]
    simp_rw [hX]
    exact planeTopCumulant_smul_slots degree C g u
  have H := congrArg (topCoefficient m) hY
  rw [topCoefficient, coord_siteScaleBy, map_smul, smul_eq_mul] at H
  have ha : (∏ t, a t) = 2 := by simp [a]
  have hg : (∏ b, g b) = (2 : ℂ) ^ (Finset.univ.filter (fun b => out b = some j)).card := by
    simp [g, Finset.prod_ite]
  change topCoefficient m Y = 0
  have hh : (2 : ℂ) * topCoefficient m Y =
      (2 : ℂ) ^ (Finset.univ.filter (fun b => out b = some j)).card * topCoefficient m Y := by
    simpa only [ha, hg, topCoefficient] using H
  by_contra hne
  have hpow := mul_right_cancel₀ hne hh
  have hpow' : (2 : ℝ) ^ (Finset.univ.filter (fun b => out b = some j)).card = (2 : ℝ) ^ 1 := by
    exact_mod_cast hpow.symm
  exact hcount (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpow')

end TiltedIsing.Impl.Reference.GMT17Native
