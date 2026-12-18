-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedMoment
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.Transfer.WitnessEndpointShellParity
import all TiltedIsing.Impl.Transfer.WitnessEndpointConnectedShell
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalConnected
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import Mathlib.RingTheory.PowerSeries.Log

/-! # Exponential of the actual terminal Gaussian moment -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach PowerSeries.WithPiTopology

private theorem exists_nilpotent_exp_eq_one_add {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : A) (ha : IsNilpotent a) :
    ∃ v : A, IsNilpotent v ∧ IsNilpotent.exp v = 1 + a := by
  let : UniformSpace ℚ := ⊥
  let : UniformSpace A := ⊥
  let : ContinuousSMul ℚ A := DiscreteTopology.instContinuousSMul ℚ A
  let e := PowerSeries.aeval (R := ℚ) ha.isTopologicallyNilpotent
  have heX : e PowerSeries.X = a := by simp [e, PowerSeries.coe_aeval]
  let v := e (PowerSeries.log ℚ)
  have hv : IsNilpotent v := by
    obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr (PowerSeries.constantCoeff_log (A := ℚ))
    change IsNilpotent (e (PowerSeries.log ℚ))
    rw [hg, map_mul, heX]
    obtain ⟨k, hk⟩ := ha
    exact ⟨k, by rw [mul_pow, hk, zero_mul]⟩
  have he : e.comp (PowerSeries.substAlgHom (PowerSeries.HasSubst.log (A := ℚ))) =
      PowerSeries.aeval (R := ℚ) hv.isTopologicallyNilpotent := by
    rw [PowerSeries.substAlgHom_eq_aeval]
    exact PowerSeries.comp_aeval PowerSeries.HasSubst.log.hasEval (PowerSeries.continuous_aeval _)
  obtain ⟨k, hk⟩ := hv
  have hev : PowerSeries.aeval (R := ℚ) (IsNilpotent.isTopologicallyNilpotent ⟨k, hk⟩)
      (PowerSeries.exp ℚ) = IsNilpotent.exp v := by
    rw [PowerSeries.aeval_eq_sum, IsNilpotent.exp_eq_sum hk, tsum_eq_sum (s := Finset.range k)]
    · simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div]
    · intro i hi
      rw [pow_eq_zero_of_le (Nat.le_of_not_gt fun h => hi (Finset.mem_range.mpr h)) hk, smul_zero]
  refine ⟨v, ⟨k, hk⟩, ?_⟩
  rw [← hev, ← he]
  change e (PowerSeries.substAlgHom PowerSeries.HasSubst.log (PowerSeries.exp ℚ)) = 1 + a
  rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_exp_log, map_add, map_one, heX]

set_option backward.isDefEq.respectTransparency false in
private theorem terminalConnected_exp {n : ℕ} (Z : Algebra n) (hZ : GrassmannEven Z)
    (hz : grassmannScalarPart n Z ≠ 0) :
    let s := grassmannScalarPart n Z
    let V := finiteVolumeConnectedInteraction (s⁻¹ • Z)
    IsNilpotent V ∧ Z = s • NormedSpace.exp V := by
  intro s V
  let Z' : Algebra.even n := ⟨Z, hZ⟩
  let x := referenceUV_normalizedIncrement Z'
  obtain ⟨v, hnil, hExp⟩ := exists_nilpotent_exp_eq_one_add x
    ⟨_, referenceUV_normalizedIncrement_pow_eq_zero Z' hz⟩
  let incl := (Algebra.even n).val
  have hnil' := hnil.map incl
  have hnorm : IsNilpotent.exp (incl v) = s⁻¹ • Z := by
    rw [← IsNilpotent.map_exp hnil incl, hExp, map_add, map_one]
    change 1 + (s⁻¹ • Z - 1) = _
    abel
  have hV : V = incl v := by
    change finiteVolumeConnectedInteraction (s⁻¹ • Z) = _
    rw [← hnorm, finiteVolumeConnectedInteraction_nilpotentExp _ hnil']
  refine ⟨hV ▸ hnil', ?_⟩
  rw [hV, endpoint_exp_eq_nilpotent_exp _ hnil', hnorm, smul_smul, mul_inv_cancel₀ hz, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The same discarded-mode moment used for the marked response fixes the
scalar and connected action of the unmarked terminal polynomial. A bounded
rescaled covariance and small rescaled interaction control the connected
action uniformly (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessEndpoint_terminalExponential_of_rescaledChart
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {d m : ℕ}, m ≤ b → ∀ (e : Fin (m + 2) ↪ Fin d)
        (v : Fin d → ℂ) (c : ℂ) (g : Fin m → ℂ) (Y : Algebra d),
        (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
        (∀ i, ‖g i‖ ≤ B) →
        (∀ i, c ^ 2 * g i = v (e (Fin.castAdd 2 i))) →
        IsNilpotent Y → GrassmannEven Y →
        let read := ExteriorAlgebra.map ((diracScalarGeneratorMap c id id).comp
          (lastModeGridRestriction e))
        ‖read Y‖ < η →
        let Z := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
          (c • lastModeGridRestriction (e ∘ Fin.natAdd m)) (IsNilpotent.exp Y)
        let s := grassmannScalarPart 2 Z
        let V := finiteVolumeConnectedInteraction (s⁻¹ • Z)
        s ≠ 0 ∧ IsNilpotent V ∧ Z = s • NormedSpace.exp V ∧ ‖V‖ ≤ C * ‖read Y‖ := by
  obtain ⟨η, C, hη, hC, h⟩ := lastMode_terminalSelectedConnected_le b B hB
  refine ⟨η, C, hη, hC, ?_⟩
  intro d m hm e v c g Y hv hg hscale hnil hEven read hsmall Z s V
  have hread : read (IsNilpotent.exp Y) = NormedSpace.exp (read Y) := by
    rw [IsNilpotent.map_exp hnil]
    exact (endpoint_exp_eq_nilpotent_exp _ (hnil.map read)).symm
  have heq := lastMode_terminalSelectedMoment_rescale e v hv c g hscale (IsNilpotent.exp Y)
  change Z = _ at heq
  rw [hread] at heq
  have hconnected := h m hm g hg (read Y) hsmall
  rw [← heq] at hconnected
  have hzEven : GrassmannEven Z := by
    apply endpoint_shellParity_fixed
    rw [grassmannEven_iff_parityMap, IsNilpotent.map_exp hnil,
      (grassmannEven_iff_parityMap Y).mp hEven]
  obtain ⟨hV, hexp⟩ := terminalConnected_exp Z hzEven hconnected.1
  exact ⟨hconnected.1, hV, hexp, hconnected.2⟩

end TiltedIsing.Impl.Transfer
