-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedAndDiscarded
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import TiltedIsing.Impl.Transfer.LastModeTerminalPhysicalChart
import TiltedIsing.Impl.RG.DiracParityCovarianceChange

/-! # Restriction of the actual terminal partial moment -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

/-- The terminal contraction on a diagonal covariance can use the combined
active and selected array. This keeps the selected fields in the output and
drops exactly the coordinates whose integrated covariance is zero
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalSelectedMoment_restrict
    {d m : ℕ} (E : Fin (m + 2) ↪ Fin d) (g : Fin d → ℂ)
    (hg : ∀ j, j ∉ Set.range (E ∘ Fin.castAdd 2) → g j = 0)
    (t : ℂ) (X : Algebra d) :
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
      (t • lastModeGridRestriction (E ∘ Fin.natAdd m)) X =
    finiteVolumeShellMoment (Matrix.diagonal (g ∘ E ∘ Fin.castAdd 2))
      (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
      (t • lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2)))
      (ExteriorAlgebra.map (lastModeGridRestriction E) X) := by
  classical
  let a : Fin m ↪ Fin (m + 2) := ⟨Fin.castAdd 2, Fin.castAdd_injective m 2⟩
  let b : Fin 2 ↪ Fin (m + 2) := ⟨Fin.natAdd m, Fin.natAdd_injective 2 m⟩
  let e := a.trans E
  let P := lastModeGridRestriction E
  let ξ := lastModeGridRestriction a
  let ψ := t • lastModeGridRestriction b
  let I := gaussianGeneratorMap e e
  have hξ : ξ.comp P = lastModeGridRestriction e := lastModeGridRestriction_comp E a
  have hψ : ψ.comp P = t • lastModeGridRestriction (E ∘ Fin.natAdd m) := by
    change (t • lastModeGridRestriction b).comp P = t • lastModeGridRestriction (b.trans E)
    rw [LinearMap.smul_comp, lastModeGridRestriction_comp E b]
  have hsupport : ∀ j, j ∉ Finset.univ.image e → g j = 0 :=
    fun j hj => hg j (by simpa [Set.mem_range, e, a, Function.comp_def] using hj)
  have hproj : I.comp (lastModeGridRestriction e) =
      finiteVolumeActiveModeProjection (Finset.univ.image e) :=
    lastModeGridRestriction_comp_inclusion e e.injective
  rw [← hψ]
  change finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id (ψ.comp P) X =
    finiteVolumeShellMoment (Matrix.diagonal (g ∘ e)) ξ ψ (ExteriorAlgebra.map P X)
  rw [← finiteVolumeShellMoment_diagonal_project_noise _ g hsupport, ← hproj, ← hξ,
    ← LinearMap.comp_assoc, finiteVolumeShellMoment_restrict]
  unfold finiteVolumeShellMoment
  have hsplit : (I.comp ξ).prod ψ =
      (gaussianExternalGeneratorMap e e).comp (ξ.prod ψ) := rfl
  rw [hsplit, ← ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply]
  have h := LinearMap.congr_fun (externalCovarianceFunctional_naturality (d := 2)
    (Matrix.diagonal g) e e)
    (ExteriorAlgebra.map (ξ.prod ψ) (ExteriorAlgebra.map P X))
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    Matrix.submatrix_diagonal _ _ e.injective] using h

/-- In the terminal field units the covariance is divided by the square
of the field multiplier. The surviving fields are multiplied by that same
factor, so a single rescaled input is used for the vacuum and the connected
action (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalSelectedMoment_rescale
    {d m : ℕ} (E : Fin (m + 2) ↪ Fin d) (g : Fin d → ℂ)
    (hg : ∀ j, j ∉ Set.range (E ∘ Fin.castAdd 2) → g j = 0)
    (c : ℂ) (g' : Fin m → ℂ) (hscale : ∀ i, c ^ 2 * g' i = g (E (Fin.castAdd 2 i)))
    (X : Algebra d) :
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
      (c • lastModeGridRestriction (E ∘ Fin.natAdd m)) X =
    finiteVolumeShellMoment (Matrix.diagonal g')
      (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
      (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2)))
      (ExteriorAlgebra.map ((diracScalarGeneratorMap c id id).comp
        (lastModeGridRestriction E)) X) := by
  rw [lastMode_terminalSelectedMoment_restrict E g hg]
  let ξ := lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2))
  let ψ := lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2))
  let P := lastModeGridRestriction E
  let f (n : ℕ) := diracScalarGeneratorMap (n := n) c id id
  have hf (n : ℕ) : f n = c • LinearMap.id := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro j
    obtain ⟨i | i, rfl⟩ := (colorSumEquiv n).surjective j
    · rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change c • gaussianGeneratorMap id id (blackVector i) = c • blackVector i
      rw [gaussianGeneratorMap_black, id_eq]
    · rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change c • gaussianGeneratorMap id id (whiteVector i) = c • whiteVector i
      rw [gaussianGeneratorMap_white, id_eq]
  have hm : (ξ.prod ψ).comp (f (m + 2)) = (diracJointGeneratorMap c id id).comp (ξ.prod ψ) := by
    change _ = ((f m).prodMap (f 2)).comp (ξ.prod ψ)
    rw [hf, hf, hf]
    apply LinearMap.ext
    intro x
    simp
  have hn : (LinearMap.id.prodMap (f 2)).comp (ξ.prod ψ) = ξ.prod (c • ψ) := by
    rw [hf]
    rfl
  have hcov : c ^ 2 • Matrix.diagonal g' = Matrix.diagonal (g ∘ E ∘ Fin.castAdd 2) := by
    rw [← Matrix.diagonal_smul]
    exact congrArg Matrix.diagonal (funext hscale)
  change finiteVolumeShellMoment _ ξ (c • ψ) (ExteriorAlgebra.map P X) =
    finiteVolumeShellMoment _ ξ ψ (ExteriorAlgebra.map ((f (m + 2)).comp P) X)
  unfold finiteVolumeShellMoment
  have hleft := LinearMap.congr_fun
    (torusFirstStep_fastFunctional_naturality_of_external
      (Matrix.diagonal (g ∘ E ∘ Fin.castAdd 2)) (f 2))
    (ExteriorAlgebra.map (ξ.prod ψ) (ExteriorAlgebra.map P X))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hleft
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hn] at hleft
  let Y := ExteriorAlgebra.map P X
  have hr : ExteriorAlgebra.map ((f (m + 2)).comp P) X = ExteriorAlgebra.map (f (m + 2)) Y := by
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  rw [hr]
  have hright : ExteriorAlgebra.map (ξ.prod ψ) (ExteriorAlgebra.map (f (m + 2)) Y) =
      ExteriorAlgebra.map (diracJointGeneratorMap c id id) (ExteriorAlgebra.map (ξ.prod ψ) Y) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hm,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  rw [hright, externalCovarianceFunctional_scalar_change _ _ c hcov]
  exact hleft

end TiltedIsing.Impl.Transfer
