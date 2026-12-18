-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.OneInsertionRgLastMode
public import TiltedIsing.Impl.RG.BulkFirstStepDualGaussian
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import all TiltedIsing.Impl.Transfer.LastModeMovingF54SampledTerminalScale
import Mathlib.Tactic

/-! # Undo the sampled field rescaling on the physical marked pencil -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

private theorem witnessEndpoint_scaledLastModeMass_le (a : ℂ) (ha : ‖a‖ ≤ 2) (P : Algebra 2) :
    witnessLastModeAlgebraMass (ExteriorAlgebra.map
      (a • (LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2)) P) ≤
      16 * witnessLastModeAlgebraMass P := by
  classical
  let F := ExteriorAlgebra.map (a • (LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2))
  have hcoeff (I : Finset (Fin 4)) :
      (monomialBasis 2).coord I (F P) = a ^ I.card * (monomialBasis 2).coord I P := by
    calc
      _ = (monomialBasis 2).coord I (F (∑ K, (monomialBasis 2).coord K P • monomialBasis 2 K)) :=
        congrArg (fun S => (monomialBasis 2).coord I (F S)) ((monomialBasis 2).sum_repr P).symm
      _ = _ := by
        simp only [F, map_sum, map_smul, terminalScalar_map_monomial, smul_eq_mul,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        simp [mul_comm]
  unfold witnessLastModeAlgebraMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  change ‖(monomialBasis 2).coord I (F P)‖ ≤ _
  rw [hcoeff, norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hcard : I.card ≤ 4 := by simpa using Finset.card_le_univ I
  calc
    _ ≤ (2 : ℝ) ^ I.card := pow_le_pow_left₀ (norm_nonneg _) ha _
    _ ≤ 2 ^ (4 : ℕ) := pow_le_pow_right₀ (by norm_num) hcard
    _ = 16 := by norm_num

private theorem witnessEndpoint_signedTerminalMap_mass_le :
    ∃ B : ℝ, 0 < B ∧ ∀ (a : ℂ) (P : Algebra 2), ‖a‖ ≤ 2 →
      witnessLastModeAlgebraMass (ExteriorAlgebra.map
        (a • (-firstBulkDualGeneratorMap 2)) P) ≤ B * witnessLastModeAlgebraMass P := by
  classical
  let F := ExteriorAlgebra.map (-firstBulkDualGeneratorMap 2)
  let A := ∑ I : Finset (Fin 4), witnessLastModeAlgebraMass (F (monomialBasis 2 I))
  have hmass (X : Algebra 2) : 0 ≤ witnessLastModeAlgebraMass X :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => hmass _
  refine ⟨1 + 16 * A, by positivity, ?_⟩
  intro a P ha
  let L := a • (LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2)
  have hL : a • (-firstBulkDualGeneratorMap 2) = (-firstBulkDualGeneratorMap 2).comp L := by
    simp [L, LinearMap.comp_smul]
  rw [hL, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  let W := ExteriorAlgebra.map L P
  have hrepr : F W = ∑ I, (monomialBasis 2).coord I W • F (monomialBasis 2 I) := by
    conv_lhs => rw [← (monomialBasis 2).sum_repr W]
    simp only [map_sum, map_smul, Module.Basis.coord_apply]
  have hdual : witnessLastModeAlgebraMass (F W) ≤ A * witnessLastModeAlgebraMass W := by
    calc
      _ ≤ ∑ K : Finset (Fin 4), ∑ I : Finset (Fin 4),
          ‖(monomialBasis 2).coord I W‖ * ‖(monomialBasis 2).coord K (F (monomialBasis 2 I))‖ := by
        unfold witnessLastModeAlgebraMass
        refine Finset.sum_le_sum fun K _ => ?_
        rw [hrepr, map_sum]
        simp only [map_smul, smul_eq_mul]
        simpa only [norm_mul] using (norm_sum_le Finset.univ fun I : Finset (Fin 4) =>
          (monomialBasis 2).coord I W * (monomialBasis 2).coord K (F (monomialBasis 2 I)))
      _ = ∑ I : Finset (Fin 4), ‖(monomialBasis 2).coord I W‖ *
          witnessLastModeAlgebraMass (F (monomialBasis 2 I)) := by
        rw [Finset.sum_comm]
        simp only [witnessLastModeAlgebraMass, Finset.mul_sum]
      _ ≤ _ := by
        rw [witnessLastModeAlgebraMass, Finset.mul_sum]
        refine Finset.sum_le_sum fun I _ => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun K _ => hmass (F (monomialBasis 2 K))) (Finset.mem_univ I))
          (norm_nonneg _)
  change witnessLastModeAlgebraMass (F W) ≤ _
  calc
    _ ≤ A * witnessLastModeAlgebraMass W := hdual
    _ ≤ A * (16 * witnessLastModeAlgebraMass P) :=
      mul_le_mul_of_nonneg_left (witnessEndpoint_scaledLastModeMass_le a ha P) hA
    _ = (16 * A) * witnessLastModeAlgebraMass P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hmass P)

/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. After the covariance has been
expressed in the retained units, undoing the last rescaling and signed dual
acts only on the two selected modes. It leaves the shared vacuum scalar
and the scalar insertion coefficient unchanged. A fixed four-generator
constant controls the transformed remainder on every finite grid. -/
theorem witnessEndpoint_signedTerminalPencil_of_rescaled :
    ∃ B : ℝ, 0 < B ∧ ∀ {d : ℕ}
      (C : Matrix (Fin d) (Fin d) ℂ) (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2)
      (a v z : ℂ) (_ha : ‖a‖ ≤ 2) (X : ℂ → Algebra d) (U R : Algebra 2),
    (∀ mark, finiteVolumeShellMoment C LinearMap.id ψ (X mark) =
      v • (U * (1 + mark • (z • 1 + R)))) →
    let L := a • (-firstBulkDualGeneratorMap 2)
    let read := ExteriorAlgebra.map L
    (∀ mark, finiteVolumeShellMoment C LinearMap.id (L.comp ψ) (X mark) =
      v • (read U * (1 + mark • (z • 1 + read R)))) ∧
    witnessLastModeAlgebraMass (read R) ≤ B * witnessLastModeAlgebraMass R := by
  obtain ⟨B, hB, hmass⟩ := witnessEndpoint_signedTerminalMap_mass_le
  refine ⟨B, hB, ?_⟩
  intro d C ψ a v z ha X U R hP L read
  refine ⟨fun mark => ?_, hmass a R ha⟩
  have h := LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C L)
    (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod ψ) (X mark))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at h
  change finiteVolumeShellMoment C LinearMap.id (L.comp ψ) (X mark) =
    read (finiteVolumeShellMoment C LinearMap.id ψ (X mark)) at h
  rw [h, hP, map_smul, map_mul, map_add, map_one, map_smul, map_add, map_smul, map_one]

end TiltedIsing.Impl.Transfer
