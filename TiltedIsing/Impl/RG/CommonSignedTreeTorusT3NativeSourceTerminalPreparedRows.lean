-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalMixedD2
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalMomentUnits
import all TiltedIsing.Impl.RG.DiracParityFullQuartic

/-! # Prepared terminal mixed rows in the moment units of D2 -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

private theorem terminalUndoField_evenPower (z : ℂ) (k : ℕ) :
    (((1 + z) ^ (-(1 / 2 : ℂ)))⁻¹) ^ (2 * k) = (1 + z) ^ k := by
  have h : ((1 + z) ^ (-(1 / 2 : ℂ))) ^ 2 = (1 + z)⁻¹ := by
    rw [← Complex.cpow_mul_nat, show -(1/2 : ℂ) * ((2 : ℕ) : ℂ) = -1 by norm_num,
      Complex.cpow_neg_one]
  rw [inv_pow, pow_mul, h, inv_pow, inv_inv]

/-- A balanced site-word expansion in prepared units gives the D2 expansion
in moment units. The shell-zero preparation already uses those units. Undoing the field division costs
one power of the same ratio per field pair. The degree cap makes the cost
uniform over the active projections. -/
theorem physicalT3_nativeTerminalMixedRowsD2_of_preparedRows
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (J b' : ℕ) (r C : ℝ) (hC : 0 ≤ C)
    (hz : ‖KernelChart.z (u J).1‖ ≤ 1 / 4)
    (hRows : ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
      ∀ {m : ℕ} (I : Fin (m + 2) ↪ Fin G.modes), m ≤ b' →
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (I i)) ≠ 0) →
      ∃ (R : Fin (m + 2) → Type) (_ : ∀ k, Fintype (R k)) (K : ∀ k, R k → ℂ)
        (w : ∀ k, R k → Fin (2 * (k.val + 1)) → JetLeg ×
          (HexCoord ⧸ torusFirstStepModePeriodLattice T)),
        let Γ := torusFirstStepModePeriodLattice T
        let D := physicalNativeShellChart A
        let s := infraredScale D.shell J
        let ψ k i j := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
          (finiteVolumeBBFGridField Γ G.grid) (w k i j).1.1 (w k i j).1.2 (w k i j).2
        let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
        (∀ k i, InfraredBalancedLabels (fun j => (w k i j).1.1)) ∧
        project (physicalT3NativeRegularPrepared G A u (UV X) J -
          physicalT3NativeRegularPrepared G A u (UV 0) J) =
          project (∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (ψ k i)) ∧
        ∀ k, (∑ i, s ^ jetWordOrder (fun j => (w k i j).1) * ‖K k i‖) ≤
          C * s ^ (1 / 2 - (k.val + 1 : ℝ))) :
    PhysicalT3NativeTerminalMixedRowsD2 G A u UV J b' r ((5 / 4 : ℝ) ^ (b' + 2) * C) := by
  classical
  unfold PhysicalT3NativeTerminalMixedRowsD2
  intro scale X hX Γ D U fin m I hm hSupport
  let s := scale J
  obtain ⟨R, hR, K, w, hBal, hRead, hMass⟩ := hRows X hX I hm hSupport
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos (by norm_num : (0 : ℝ) < 2) J)
  by_cases hJ : J = 0
  · refine ⟨R, hR, K, w, hBal, ?_, ?_⟩
    · simpa only [fin, U, physicalT3NativeRegularPrepared, hJ, ite_true] using hRead
    · intro k
      have hscale : 1 ≤ (5 / 4 : ℝ) ^ (b' + 2) := one_le_pow₀ (by norm_num)
      refine (hMass k).trans ?_
      simpa only [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hscale
          (show 0 ≤ C * s ^ (1 / 2 - (k.val + 1 : ℝ)) by positivity)
  let z := KernelChart.z (u J).1
  let a := (((1 + z) ^ (-(1 / 2 : ℂ)))⁻¹)
  let P := finiteVolumeActiveModeProjection (Finset.univ.image I)
  let field := diracScalarGeneratorMap (n := G.modes) a id id
  let ψ k (i : R k) j := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
    (finiteVolumeBBFGridField Γ G.grid) (w k i j).1.1 (w k i j).1.2 (w k i j).2
  have hzNorm : ‖1 + z‖ ≤ 5 / 4 := by
    calc
      ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 5 / 4 := by rw [norm_one]; linarith
  have hz₀ : 1 + z ≠ 0 := by
    intro h
    have hn : ‖z‖ = 1 := by rw [show z = -1 by linear_combination h, norm_neg, norm_one]
    linarith
  have hP : P.comp (G.projection D J) = P := by
    unfold P CoefficientRgSampledPhysicalGrid.projection
    apply finiteVolumeActiveModeProjection_comp
    intro i hi
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSupport l⟩
  have hComm : P.comp (field.comp (G.projection D J)) = field.comp P := by
    simp only [field, diracScalarGeneratorMap, gaussianGeneratorMap_id, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.id_comp, hP]
  have hUndo := physicalT3_nativeTerminalMomentDifference_eq_of_regularPrepared
    G A u (UV 0) (UV X) J hJ hz₀ I hSupport
  change ExteriorAlgebra.map P (ExteriorAlgebra.map (field.comp (G.projection D J))
    (physicalT3NativeRegularPrepared G A u (UV X) J -
      physicalT3NativeRegularPrepared G A u (UV 0) J)) = ExteriorAlgebra.map P fin at hUndo
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hComm,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hRead] at hUndo
  let coeff k (i : R k) := (1 + z) ^ (k.val + 1) * K k i
  refine ⟨R, hR, coeff, w, hBal, ?_, ?_⟩
  · rw [← hUndo, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      show field.comp P = P.comp field by
        simp only [field, diracScalarGeneratorMap, gaussianGeneratorMap_id,
          LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_id],
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
    congr 1
    simp only [map_sum, map_smul, ExteriorAlgebra.map_apply_ιMulti]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    have hW := (ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1))
      (M := GeneratorSpace G.modes)).toMultilinearMap.map_smul_univ (fun _ => a) (ψ k i)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hW
    change K k i • ExteriorAlgebra.ιMulti ℂ _ (field ∘ ψ k i) =
      coeff k i • ExteriorAlgebra.ιMulti ℂ _ (ψ k i)
    have hField : field ∘ ψ k i = fun l => a • ψ k i l := by
      ext l j
      simp only [Function.comp_apply, field, diracScalarGeneratorMap, gaussianGeneratorMap_id,
        LinearMap.smul_apply, LinearMap.id_apply]
    rw [hField, show ExteriorAlgebra.ιMulti ℂ _ (fun l => a • ψ k i l) =
      a ^ (2 * (k.val + 1)) • ExteriorAlgebra.ιMulti ℂ _ (ψ k i) from hW,
      smul_smul, terminalUndoField_evenPower z]
    simp only [coeff, mul_comm]
  · intro k
    have hc : ‖1 + z‖ ^ (k.val + 1) ≤ (5 / 4 : ℝ) ^ (b' + 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) hzNorm _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    calc
      _ ≤ ∑ i : R k, (5 / 4 : ℝ) ^ (b' + 2) *
          (s ^ jetWordOrder (fun j => (w k i j).1) * ‖K k i‖) := by
        apply Finset.sum_le_sum
        intro i _
        rw [show coeff k i = (1 + z) ^ (k.val + 1) * K k i from rfl, norm_mul, norm_pow]
        rw [← mul_assoc, mul_comm (s ^ _), mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (5 / 4 : ℝ) ^ (b' + 2) * C * s ^ (1 / 2 - (k.val + 1 : ℝ)) := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hMass k) (by positivity)

end TiltedIsing.Impl.RG.Packet3
