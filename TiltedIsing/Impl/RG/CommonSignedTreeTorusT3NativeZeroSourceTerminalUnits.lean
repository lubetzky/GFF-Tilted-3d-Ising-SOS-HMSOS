-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import Mathlib.Tactic

/-! # Field units of the native terminal quotient chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped ENNReal

noncomputable section

/-- Changing the unit of a generator multiplies a row of degree `n+2`
by the corresponding power. Paying that factor out of the degree radius
preserves both the chart norm bound and color balance. -/
theorem physicalT3_nativeChart_read_fieldScale
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ ρ ρ' : ℝ) (c : ℂ)
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hc : ‖c‖ * ρ' ≤ ρ)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U) :
    ∃ V : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T),
      WitnessGridChartBalanced V ∧ ‖V‖ ≤ ‖U‖ ∧
      G.read D κ ρ' j V =
        ExteriorAlgebra.map (diracScalarGeneratorMap c id id) (G.read D κ ρ j U) := by
  classical
  let Γ := torusFirstStepModePeriodLattice T
  let s := infraredScale D.shell j
  let t := c * (ρ' : ℂ) / (ρ : ℂ)
  have ht : ‖t‖ ≤ 1 := by
    dsimp only [t]
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hρ'.le]
    exact (div_le_one hρ).mpr hc
  let v (i : FiniteVolumeJetIndex Γ) := t ^ (i.1 + 2) * U i
  have hv (i : FiniteVolumeJetIndex Γ) : ‖v i‖ ≤ ‖U i‖ := by
    rw [show v i = _ from rfl, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  have hsU : Summable (fun i => ‖U i‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp U.property
  have hsv : Summable (fun i => ‖v i‖) :=
    hsU.of_nonneg_of_le (fun _ => norm_nonneg _) hv
  let V : FiniteVolumeJetChart Γ :=
    ⟨v, memℓp_gen (by simpa only [ENNReal.toReal_one, Real.rpow_one] using hsv)⟩
  refine ⟨V, fun n a ha x => ?_, lp.norm_mono (by norm_num) hv, ?_⟩
  · change t ^ (n + 2) * U ⟨n, a, x⟩ = 0
    rw [hU n a ha x, mul_zero]
  let R := finiteVolumeJetChartDecode Γ κ ρ s U
  let R' := finiteVolumeJetChartDecode Γ κ ρ' s V
  have hw (i : FiniteVolumeJetIndex Γ) :
      (finiteVolumeJetChartWeight Γ κ ρ s i : ℂ) =
        ((ρ : ℂ) / (ρ' : ℂ)) ^ (i.1 + 2) *
          (finiteVolumeJetChartWeight Γ κ ρ' s i : ℂ) := by
    unfold finiteVolumeJetChartWeight
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, div_pow]
    have hpow : (ρ' : ℂ) ^ (i.1 + 2) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ'.ne')
    field_simp
  have hDecode (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → (ℤ × ℤ) ⧸ Γ) :
      R' n a x = c ^ (n+2) * R n a x := by
    let i : FiniteVolumeJetIndex Γ := ⟨n, a, x⟩
    change t ^ (n+2) * U i / (finiteVolumeJetChartWeight Γ κ ρ' s i : ℂ) =
      c ^ (n+2) * (U i / (finiteVolumeJetChartWeight Γ κ ρ s i : ℂ))
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    have hρc' : (ρ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ'.ne'
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hw' := Complex.ofReal_ne_zero.mpr (finiteVolumeJetChartWeight_pos Γ κ ρ' s hρ' hs i).ne'
    rw [hw i]
    dsimp only [t, i]
    rw [div_pow, div_pow, mul_pow]
    field_simp
  have hSymbol (n : ℕ) (a : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ) :
      finiteVolumeJetRowSymbol Γ R' n a q =
        c ^ (n+2) * finiteVolumeJetRowSymbol Γ R n a q := by
    unfold finiteVolumeJetRowSymbol
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp_rw [hDecode, mul_assoc, tsum_mul_left]
    exact mul_assoc _ _ _
  unfold CoefficientRgSampledPhysicalGrid.read finiteVolumeBBFGridChartPolynomial
    finiteVolumeJetRowPolynomial
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [hSymbol, map_smul, ExteriorAlgebra.map_apply_ιMulti]
    simp only [diracScalarGeneratorMap, gaussianGeneratorMap_id, Function.comp_def,
      LinearMap.smul_apply, LinearMap.id_apply, AlternatingMap.map_smul_univ,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]
    congr 1
    ring
  · rw [map_zero]

/-- The normalized regular chart at the stopping index supplies the
incoming terminal chart. The inverse change here re-encodes coefficients
in the units before kinetic field division. The terminal contraction
then uses the original single field division. -/
theorem physicalT3_nativeTerminalChart_of_regularPrepared
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (J : ℕ) (hJ : 0 < J)
    (κ ρ : ℝ) (hρ : 2 ≤ ρ) (hz : ‖KernelChart.z (u J).1‖ ≤ 1 / 4)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U) :
    let D := physicalNativeShellChart A
    let proj := ExteriorAlgebra.map (G.projection D J)
    proj (physicalT3NativeRegularPrepared G A u UV J) = proj (G.read D κ ρ J U) →
    let Y := physicalT3RegularMoment G A u UV J
    let μ := grassmannScalarPart G.modes Y
    let K := Matrix.diagonal fun i => -KernelChart.z (u J).1 *
      linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i)
    ∃ V : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T),
      WitnessGridChartBalanced V ∧ ‖V‖ ≤ ‖U‖ ∧
      proj (finiteVolumeConnectedInteraction (μ⁻¹ • Y) + bilinearForm G.modes K) =
        proj (G.read D κ (ρ / 2) J V) := by
  intro D proj hRead Y μ K
  let z := KernelChart.z (u J).1
  let ζ : ℂ := 1 + z
  let c := ζ ^ (1 / 2 : ℂ)
  let t := ζ ^ (-(1 / 2 : ℂ))
  have hζ : ζ ≠ 0 := norm_pos_iff.mp (by
    change 0 < ‖1 + z‖
    linarith [norm_one_add_ge (x := z)])
  have hct : c * t = 1 := by
    dsimp only [c, t]
    rw [Complex.cpow_neg, mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hζ))]
  have hcsq : c ^ 2 = ζ := by
    change (ζ ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = ζ
    rw [← Complex.cpow_mul_nat, show (1 / 2 : ℂ) * ((2 : ℕ) : ℂ) = 1 by norm_num,
      Complex.cpow_one]
  have hc : ‖c‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) z
    have hn := congrArg norm hcsq
    rw [norm_pow] at hn
    change ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ at h
    rw [norm_one] at h
    change ‖z‖ ≤ 1 / 4 at hz
    change ‖c‖ ^ 2 = ‖1 + z‖ at hn
    nlinarith [norm_nonneg c]
  obtain ⟨V, hBal, hNorm, hV⟩ := physicalT3_nativeChart_read_fieldScale G D J κ ρ (ρ / 2) c
    (by linarith) (by linarith)
    ((mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ ρ / 2)).trans_eq (by ring)) U hU
  refine ⟨V, hBal, hNorm, ?_⟩
  let X := finiteVolumeConnectedInteraction (μ⁻¹ • Y) + bilinearForm G.modes K
  let F (d : ℂ) := diracScalarGeneratorMap (n := G.modes) d id id
  have hReg : physicalT3NativeRegularPrepared G A u UV J = ExteriorAlgebra.map (F t) X := by
    unfold physicalT3NativeRegularPrepared
    rw [ite_eq_right hJ.ne']
  have hComm (d : ℂ) : (F d).comp (G.projection D J) = (G.projection D J).comp (F d) := by
    simp only [F, diracScalarGeneratorMap, gaussianGeneratorMap_id, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]
  have hRound : (F c).comp (F t) = LinearMap.id := by
    have htc : t * c = 1 := (mul_comm t c).trans hct
    simp only [F, diracScalarGeneratorMap, gaussianGeneratorMap_id, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.id_comp, smul_smul, htc, one_smul]
  have h := congrArg (ExteriorAlgebra.map (F c)) hRead
  rw [hReg] at h
  change ExteriorAlgebra.map (F c) (proj (ExteriorAlgebra.map (F t) X)) =
    ExteriorAlgebra.map (F c) (proj (G.read D κ ρ J U)) at h
  have hComp : (F c).comp ((G.projection D J).comp (F t)) = G.projection D J := by
    rw [← LinearMap.comp_assoc (F t) (G.projection D J) (F c), hComm c,
      LinearMap.comp_assoc (F t) (F c) (G.projection D J), hRound, LinearMap.comp_id]
  simp only [proj, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    hComp, hComm c] at h
  change proj X = proj (G.read D κ (ρ / 2) J V)
  change G.read D κ (ρ / 2) J V = ExteriorAlgebra.map (F c) (G.read D κ ρ J U) at hV
  simpa only [hV, proj, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] using h

end

end TiltedIsing.Impl.RG.Packet3
