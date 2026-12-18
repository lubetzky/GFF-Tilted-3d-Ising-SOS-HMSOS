-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSelectedPrefix
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection

/-! # Bare coefficients and accumulated field rescaling of the selected polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge

/-- The accumulated incoming field units of the selected prefix have the
square required of the actual stopped Fourier frame. The chosen outgoing
multiplier is `√N` (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.causalSelectedFieldScale_sq
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (N J : ℕ) :
    ((∏ j ∈ Finset.range J, M.torusHistory.fieldScale j) * (Real.sqrt (N : ℝ) : ℂ)) ^ 2 =
      (N : ℂ) / M.torusHistory.Z J := by
  let H := M.torusHistory
  have ht (k : ℕ) : (∏ j ∈ Finset.range k, H.fieldScale j) ^ 2 * H.Z k = 1 := by
    induction k with
    | zero => simp [H.Z_zero]
    | succ j ih =>
      rw [Finset.prod_range_succ, mul_pow, mul_assoc, H.fieldScale_sq j, ih]
  change ((∏ j ∈ Finset.range J, H.fieldScale j) * (Real.sqrt (N : ℝ) : ℂ)) ^ 2 = _
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
  apply (eq_div_iff (H.Z_ne_zero J)).2
  calc
    _ = ((∏ j ∈ Finset.range J, H.fieldScale j) ^ 2 * H.Z J) * (N : ℂ) := by ring
    _ = _ := by rw [ht, one_mul]

/-- The selected quadratic multiplier at the end of the causal prefix
is precisely the source's bare diagonal coefficient in the rescaled
selected fields (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.causalSelectedKinetic_eq_bareCoefficient
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν))
    (J : ℕ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let P := M.infrared
    let τ := finiteVolumeBBFFlavorTwist P.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let L i := linearDispersion P.shell (grid i).1 (q i)
    let R i := localDispersion P.shell (grid i).1 (q i) - L i
    let K := bilinearForm d (Matrix.diagonal fun i => L i + R i / M.torusHistory.Z J)
    let sel := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let ψ := (Real.sqrt (T.scale : ℝ) : ℂ) • lastModeGridRestriction sel
    ExteriorAlgebra.map ψ K = bilinearForm 2
      (Matrix.diagonal fun ν => lastModeBareCoefficient M.physical T.scale ν
        (S.q ν) (M.torusHistory.Z J)) := by
  classical
  intro Γ P τ q L R K sel ψ
  let c : ℂ := Real.sqrt (T.scale : ℝ)
  let f : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2 := c • LinearMap.id
  let A := lastModeGridRestriction sel
  have hsel : Function.Injective sel := by
    exact grid.symm.injective.comp ((S.terminalGridEmbedding ω (Function.Embedding.refl _)).injective.comp
      (Fin.natAdd_injective 2 S.discarded))
  have hidx (ν : Fin 2) : grid (sel ν) = (ν, ((torusFirstStepCharacterModeIndex T).symm
      (S.order (Fin.natAdd S.discarded ν)).val)⁻¹) := by
    dsimp only [sel, Function.comp_apply]
    rw [grid.apply_symm_apply, S.terminalGridEmbedding_natAdd]
  have he (ν : Fin 2) : q (sel ν) = S.q ν := by
    dsimp only [q]
    rw [hidx]
    exact S.selectedGridMomentum_eq P.shell.p ν (hq ν)
  have hA : ψ = f.comp A := rfl
  let F i := L i + R i / M.torusHistory.Z J
  rw [hA, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  change ExteriorAlgebra.map f (ExteriorAlgebra.map A (bilinearForm d (Matrix.diagonal F))) = _
  rw [lastModeGridRestriction_diagonal sel hsel F]
  have hdiag (g : Fin 2 → ℂ) :
      bilinearForm 2 (Matrix.diagonal g) = ∑ i, g i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  have hp (i : Fin 2) : ExteriorAlgebra.map f (pair i i) = c ^ 2 • pair i i := by
    change ExteriorAlgebra.map f
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) = _
    simp only [f, map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, smul_mul_smul, pow_two]
    rfl
  have hc : c ^ 2 = (T.scale : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    rfl
  rw [hdiag, hdiag, map_sum]
  apply Finset.sum_congr rfl
  intro ν _
  rw [map_smul, hp, smul_smul, hc, M.bareCoefficient_eq_shell]
  dsimp only [F, Function.comp_apply, L, R]
  rw [he, hidx]
  apply congrArg (fun x : ℂ => x • pair ν ν)
  ring

end TiltedIsing.Impl.Transfer
