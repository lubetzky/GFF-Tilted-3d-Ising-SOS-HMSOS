-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointCausalActiveHistory
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import all TiltedIsing.Impl.Transfer.WitnessEndpointShellParity
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Units of the marked quotient from the unmarked active chart -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

private theorem witnessEndpoint_even_isUnit_of_scalar_ne_zero {d : ℕ}
    (Y : Algebra d) (hY : GrassmannEven Y) (hz : grassmannScalarPart d Y ≠ 0) :
    IsUnit Y := by
  let z := grassmannScalarPart d Y
  let N := z⁻¹ • Y - 1
  have hN : GrassmannEven N := by
    rw [grassmannEven_iff_parityMap]
    simp only [N, map_sub, map_smul, map_one, (grassmannEven_iff_parityMap Y).mp hY]
  have hN₀ : grassmannScalarPart d N = 0 := by
    have h1 : grassmannScalarPart d (1 : Algebra d) = 1 := by
      rw [grassmannScalarPart_eq_augmentation]
      exact map_one (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
    change grassmannScalarPart d (z⁻¹ • Y - 1) = 0
    rw [map_sub, map_smul, h1, smul_eq_mul, inv_mul_cancel₀ hz, sub_self]
  have hNunit := (grassmannEven_zeroScalar_isNilpotent N hN hN₀).isUnit_one_add
  have he : 1 + N = z⁻¹ • Y := by
    dsimp only [N]
    rw [add_comm, sub_add_cancel]
  have hscale : z • (1 + N) = Y := by rw [he, smul_smul, mul_inv_cancel₀ hz, one_smul]
  rw [← hscale, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ (Algebra d))).mul hNunit

/-- An unmarked projected chart step with the connected vacuum factored
out supplies the denominators of the actual marked quotient. The bare
vacuum multiplies just the first incoming normalized partition. The
unit proof uses the full physical moment and the same active projector
as the endpoint recursion (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_causalHistory_units_of_activeChartSteps {d : ℕ}
    (S : ℕ → Finset (Fin d)) (g : ℕ → Fin d → ℂ) (t : ℕ → ℂ)
    (A : ℕ → Algebra d) (Z₀ : Algebra d) (Y : ℕ → Algebra d)
    (bareLog : ℂ) (vac : ℕ → ℂ) (J : ℕ)
    (hS : ∀ j < J, S (j + 1) ⊆ S j) (hg : ∀ j < J, ∀ i, i ∉ S j → g j i = 0)
    (hZ₀ : GrassmannEven Z₀) (hA : ∀ j < J, GrassmannEven (A j) ∧ IsNilpotent (A j))
    (hY : ∀ j ≤ J, grassmannScalarPart d (Y j) = 1) :
    let p j := finiteVolumeActiveModeProjection (S j)
    let E j := ExteriorAlgebra.map (p j)
    let C j := Matrix.diagonal (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f A Z₀
    let F j := finiteVolumeShellMoment (C j) LinearMap.id (f j)
    let G j := finiteVolumeShellMoment (C j) LinearMap.id (t j • p (j + 1))
    let z (j : ℕ) := if j = 0 then Complex.exp bareLog else (1 : ℂ)
    E 0 Z₀ = z 0 • E 0 (Y 0) →
    (∀ j < J, G j (E j (Y j * IsNilpotent.exp (A j))) =
      Complex.exp (vac j) • E (j + 1) (Y (j + 1))) →
    (∀ j ≤ J, GrassmannEven (Z j) ∧ E j (Z j) = z j • E j (Y j)) ∧
    ∀ j < J, IsUnit (F j (Z j * IsNilpotent.exp (A j))) := by
  intro p E C f Z F G z hstart hstep
  have hmoment (j : ℕ) (hj : j < J) (hproj : E j (Z j) = z j • E j (Y j)) :
      E (j + 1) (F j (Z j * IsNilpotent.exp (A j))) =
        (z j * Complex.exp (vac j)) • E (j + 1) (Y (j + 1)) := by
    rw [show E (j + 1) (F j (Z j * IsNilpotent.exp (A j))) =
      G j (E j (Z j * IsNilpotent.exp (A j))) from
        projectedShellMoment_eq_of_subset _ _ (hS j hj) _ (hg j hj) _ _]
    rw [map_mul, hproj, smul_mul_assoc, ← map_mul]
    change (G j) (z j • E j (Y j * IsNilpotent.exp (A j))) = _
    have hsmul (b : ℂ) (W : Algebra d) : G j (b • W) = b • G j W := by
      simp only [G, finiteVolumeShellMoment, map_smul]
    rw [hsmul, hstep j hj, smul_smul]
  have hscalar (j : ℕ) (hj : j < J) (hproj : E j (Z j) = z j • E j (Y j)) :
      grassmannScalarPart d (F j (Z j * IsNilpotent.exp (A j))) =
        z j * Complex.exp (vac j) := by
    have h := congrArg (grassmannScalarPart d) (hmoment j hj hproj)
    change grassmannScalarPart d (E (j + 1) _) = grassmannScalarPart d (_ • E (j + 1) _) at h
    simpa only [map_smul, grassmannScalarPart_exteriorMap, E, hY _ (Nat.succ_le_of_lt hj),
      smul_eq_mul, mul_one] using h
  have heven (j : ℕ) (hj : j < J) (hZ : GrassmannEven (Z j)) :
      GrassmannEven (F j (Z j * IsNilpotent.exp (A j))) := by
    have he : GrassmannEven (IsNilpotent.exp (A j)) := by
      rw [grassmannEven_iff_parityMap, IsNilpotent.map_exp (hA j hj).2,
        (grassmannEven_iff_parityMap _).mp (hA j hj).1]
    exact endpoint_shellParity_fixed _ _ _ _ (hZ.mul he)
  have hz (j : ℕ) : z j ≠ 0 := by
    dsimp only [z]
    split
    · exact Complex.exp_ne_zero _
    · exact one_ne_zero
  have hprefix (j : ℕ) (hj : j ≤ J) : GrassmannEven (Z j) ∧ E j (Z j) = z j • E j (Y j) := by
    induction j with
    | zero => exact ⟨hZ₀, hstart⟩
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      obtain ⟨hZj, hproj⟩ := ih hj'.le
      let W := F j (Z j * IsNilpotent.exp (A j))
      change GrassmannEven ((grassmannScalarPart d W)⁻¹ • W) ∧
        E (j + 1) ((grassmannScalarPart d W)⁻¹ • W) = z (j + 1) • E (j + 1) (Y (j + 1))
      refine ⟨(heven j hj' hZj).smul _, ?_⟩
      rw [map_smul, hscalar j hj' hproj, hmoment j hj' hproj, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero (hz j) (Complex.exp_ne_zero _))]
      simp [z]
  refine ⟨hprefix, ?_⟩
  intro j hj
  obtain ⟨hZj, hproj⟩ := hprefix j hj.le
  exact witnessEndpoint_even_isUnit_of_scalar_ne_zero _ (heven j hj hZj)
    ((hscalar j hj hproj).trans_ne (mul_ne_zero (hz j) (Complex.exp_ne_zero _)))

end TiltedIsing.Impl.Transfer
