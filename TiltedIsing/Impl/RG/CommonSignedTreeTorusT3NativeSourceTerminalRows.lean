-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalRowMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalBounds
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalMarkedReadout
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout

/-! # Terminal Fourier readout of fixed-source native position rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- Summing the native mixed position rows of Lemma 5.36 [`lem:finite-size-source-kernels`] over all
fermion positions gives a half-power small increment in the active
terminal variables. The derivative weights are moved onto the signed
coefficients before the norm, and the common kinetic subtraction cancels. -/
theorem physicalT3_nativeTerminalPrepared_sub_le_of_fixedSourceRows
    (b : ℕ) (H lo I : ℝ) (hlo : 0 < lo) :
    ∃ B ≥ (0 : ℝ), ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (J : ℕ) (UV₀ UV₁ : Algebra G.modes) {m : ℕ} (E : Fin (m + 2) ↪ Fin G.modes),
      m ≤ b → rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
      ‖KernelChart.z (u J).1‖ ≤ 1 / 4 →
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (E i)) ≠ 0) →
      let s := infraredScale (physicalNativeShellChart A).shell J
      lo ≤ (T.scale : ℝ) * s →
      ∀ C : ℝ, 0 ≤ C →
      ∀ (R : Fin (m + 2) → Type) [∀ k, Fintype (R k)] (K : ∀ k, R k → ℂ)
        (w : ∀ k, R k → Fin (2 * (k.val + 1)) →
          JetLeg × (HexCoord ⧸ torusFirstStepModePeriodLattice T)),
      let Γ := torusFirstStepModePeriodLattice T
      let D := physicalNativeShellChart A
      let Y UV := physicalT3RegularMoment G A u UV J
      let U UV := finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes (Y UV))⁻¹ • Y UV)
      let ψ k i j := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
        (finiteVolumeBBFGridField Γ G.grid) (w k i j).1.1 (w k i j).1.2 (w k i j).2
      let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image E))
      (∀ k i, InfraredBalancedLabels (fun j => (w k i j).1.1)) →
      project (U UV₁ - U UV₀) =
        project (∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (ψ k i)) →
      (∀ k, (∑ i, s ^ jetWordOrder (fun j => (w k i j).1) * ‖K k i‖) ≤
        C * s ^ (1 / 2 - (k.val + 1 : ℝ))) →
      ‖physicalT3NativeTerminalPrepared G A u J UV₁ E -
        physicalT3NativeTerminalPrepared G A u J UV₀ E‖ ≤ B * C * s ^ (1 / 2 : ℝ) := by
  let L := 2 * ((b + 2 : ℕ) : ℝ) * max 1 (2 * I) ^ 2
  obtain ⟨B, hB, hbound⟩ := hmsosSampledTerminal_readout_le_of_fixedSourceRows (b + 2) H lo L hlo
    (by dsimp only [L]; positivity)
  refine ⟨B, hB, ?_⟩
  intro T G A u J UV₀ UV₁ m E hm hShape hInv hz hSupport s hLo C hC R _ K w Γ D Y U ψ
    project hbal hRead hMass
  let field k (i : R k) (j : Fin (2 * (k.val + 1))) :=
    physicalT3NativeTerminalRowField G A J (u J).1 E (w k i j).1 (w k i j).2
  let a k (i : R k) := (s : ℂ) ^ jetWordOrder (fun j => (w k i j).1) * K k i
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have he : physicalT3NativeTerminalPrepared G A u J UV₁ E -
      physicalT3NativeTerminalPrepared G A u J UV₀ E =
      ∑ k, ∑ i, a k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (field k i) := by
    let z := KernelChart.z (u J).1
    let Q := bilinearForm G.modes (Matrix.diagonal fun i =>
      -z * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i))
    let P := (diracScalarGeneratorMap (Real.sqrt (T.scale : ℝ) : ℂ) id id).comp
      ((lastModeGridRestriction E).comp (diracScalarGeneratorMap ((1 + z)^(-(1/2 : ℂ))) id id))
    have hP : P.comp (finiteVolumeActiveModeProjection (Finset.univ.image E)) = P := by
      have hscale : P =
          ((Real.sqrt (T.scale : ℝ) : ℂ) * (1 + z)^(-(1/2 : ℂ))) • lastModeGridRestriction E := by
        simp only [P, diracScalarGeneratorMap, gaussianGeneratorMap_id, LinearMap.smul_comp,
          LinearMap.comp_smul, LinearMap.comp_id, LinearMap.id_comp, smul_smul, mul_comm]
      rw [hscale, LinearMap.smul_comp, gridRestriction_comp_active E _
        (fun i => Finset.mem_image_of_mem E (Finset.mem_univ i))]
    have h := congrArg (ExteriorAlgebra.map P) hRead
    change (ExteriorAlgebra.map P) (project _) = (ExteriorAlgebra.map P) (project _) at h
    simp only [project, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hP] at h
    change ExteriorAlgebra.map P (U UV₁ + Q) - ExteriorAlgebra.map P (U UV₀ + Q) = _
    rw [← map_sub, add_sub_add_right_eq_sub, h]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      physicalT3_nativeTerminalSiteWord_eq_normalized G A J (u J).1 E
        (w k i) (hbal k i) (K k i)
  rw [he]
  have hd : m + 2 ≤ b + 2 := Nat.add_le_add_right hm 2
  exact hbound T s C hShape hLo hC _ hd R a field
    (fun k i j => physicalT3_nativeTerminalRowField_mass_le_of_support G A J (u J).1 E
      hd hInv hz hSupport (w k i j).1 (w k i j).2)
    (by simpa only [a, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le] using hMass)

end TiltedIsing.Impl.RG.Packet3
