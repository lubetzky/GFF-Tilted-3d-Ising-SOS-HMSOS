-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalRescaling
public import TiltedIsing.Impl.RG.DiracParityColourExchange
import TiltedIsing.Impl.RG.DiracParityExchangeConnected

/-! # Colour convention in the causal shell history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers

private theorem lastMode_externalMoment_colourExchange {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C
      (ExteriorAlgebra.map ((diracColourExchange n).prodMap (diracColourExchange d)) X) =
    ExteriorAlgebra.map (diracColourExchange d) (externalCovarianceFunctional (-C.transpose) X) := by
  have h : (externalCovarianceFunctional (d := d) C).comp
      (ExteriorAlgebra.map ((diracColourExchange n).prodMap (diracColourExchange d))).toLinearMap =
      (ExteriorAlgebra.map (diracColourExchange d)).toLinearMap.comp
        (externalCovarianceFunctional (-C.transpose)) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r, s, k, b, w, e, _, _, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord, map_mul,
      diracProdMap_inl, diracProdMap_inr, externalCovarianceFunctional_separated, map_smul,
      gaussianCovarianceFunctional_colourExchange]
  exact LinearMap.congr_fun h X

private theorem lastMode_shellMoment_colourExchange {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (t : ℂ) (X : Algebra d) :
    finiteVolumeShellMoment C LinearMap.id (t • LinearMap.id)
      (ExteriorAlgebra.map (diracColourExchange d) X) =
    ExteriorAlgebra.map (diracColourExchange d)
      (finiteVolumeShellMoment (-C.transpose) LinearMap.id (t • LinearMap.id) X) := by
  unfold finiteVolumeShellMoment
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← lastMode_externalMoment_colourExchange,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 3
  apply LinearMap.ext
  intro v
  simp [LinearMap.prod_apply]

/-- Exchanging the two field colours in the entire causal prefix changes
each shell covariance to its negative transpose. This includes the bare
annulus, the local corrections, and arbitrary marked inputs. -/
theorem lastMode_causalGridPrefix_colourExchange {d : ℕ}
    (bare : Matrix (Fin d) (Fin d) ℂ) (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (t : ℕ → ℂ) (A : ℕ → Algebra d) (X : Algebra d)
    (J : ℕ) (hA : ∀ j < J, IsNilpotent (A j)) :
    let swap := ExteriorAlgebra.map (diracColourExchange d)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f (fun j => swap (A j))
      (finiteVolumeShellMoment bare LinearMap.id LinearMap.id (swap X)) J =
    swap (witnessUnnormalizedShellHistory (fun j => -(C j).transpose)
      (fun _ => LinearMap.id) f A (finiteVolumeShellMoment (-bare.transpose) LinearMap.id LinearMap.id X) J) := by
  intro swap f
  induction J with
  | zero =>
    simpa only [witnessUnnormalizedShellHistory, one_smul] using
      lastMode_shellMoment_colourExchange bare 1 X
  | succ j ih =>
    have hj := Nat.lt_succ_self j
    rw [witnessUnnormalizedShellHistory, witnessUnnormalizedShellHistory,
      ih (fun k hk => hA k (hk.trans hj)), ← IsNilpotent.map_exp (hA j hj) swap, ← map_mul]
    exact lastMode_shellMoment_colourExchange (C j) (t j) _

/-- The exchanged physical quadratic insertion has the opposite sign on
every retained diagonal pair. -/
theorem lastMode_causalGridDiagonal_colourExchange {d : ℕ} (a : Fin d → ℂ) :
    ExteriorAlgebra.map (diracColourExchange d) (bilinearForm d (Matrix.diagonal a)) =
      bilinearForm d (Matrix.diagonal fun i => -a i) := by
  classical
  have hd (b : Fin d → ℂ) : bilinearForm d (Matrix.diagonal b) = ∑ i, b i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  have hp (i : Fin d) : ExteriorAlgebra.map (diracColourExchange d) (pair i i) = -pair i i := by
    change ExteriorAlgebra.map (diracColourExchange d)
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) = _
    rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
      diracColourExchange_black, diracColourExchange_white, generator_anticommute]
    rfl
  simp only [hd, map_sum, map_smul, hp, smul_neg, neg_smul]

/-- In the unsigned exchanged convention the physical output-field
compensation has the positive scalar kinetic symbol on active modes.
The covariance has to be transported as in the prefix identity above. -/
theorem LastModeMatchedDispersion.causalKineticInsertion_colourExchange
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (j : ℕ)
    {d : ℕ} (ω : Fin d → Fin 2) (q : Fin d → ℝ × ℝ) :
    let Z := M.bulk.referenceNormalization
    let z := Z (j + 1) / Z j - 1
    let ζ := 1 + M.torusHistory.z (j + 1)
    let χ i := adaptedInfraredCutoff M.infrared (j + 1) (q i)
    let L i := linearDispersion M.infrared.shell (ω i) (q i)
    ExteriorAlgebra.map (diracColourExchange d)
      (ExteriorAlgebra.map (M.torusHistory.fieldScale j • LinearMap.id)
        (bilinearForm d (Matrix.diagonal fun i => if χ i = 0 then 0 else -(z : ℂ) * L i))) =
      bilinearForm d (Matrix.diagonal fun i =>
        if χ i = 0 then 0 else M.torusHistory.z (j + 1) * L i / ζ) := by
  intro Z z ζ χ L
  rw [show ExteriorAlgebra.map (M.torusHistory.fieldScale j • LinearMap.id)
      (bilinearForm d (Matrix.diagonal fun i => if χ i = 0 then 0 else -(z : ℂ) * L i)) =
    bilinearForm d (Matrix.diagonal fun i =>
      if χ i = 0 then 0 else -(M.torusHistory.z (j + 1) * L i / ζ)) from
    M.causalKineticInsertion_eq_in_outputFields j ω q, lastMode_causalGridDiagonal_colourExchange]
  congr 2
  funext i
  split_ifs <;> simp

end TiltedIsing.Impl.Transfer
