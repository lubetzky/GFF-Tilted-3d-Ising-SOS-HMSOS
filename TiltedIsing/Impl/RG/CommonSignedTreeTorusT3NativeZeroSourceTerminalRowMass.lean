-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalConnected
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalBounds
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalGridWords
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalReadout
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import Mathlib.Tactic

/-! # Anchored rows in the native terminal fields -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

/-- The normalized derivative field at the true native stop. The two
colour factors share the Fourier volume weight. The ratio is the native
terminal ratio and the restriction is the ordered active embedding. -/
@[expose] def physicalT3NativeTerminalRowField
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (J : ℕ) (h : Hist J)
    {d : ℕ} (E : Fin d ↪ Fin G.modes) (α : JetLeg)
    (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) : GeneratorSpace d :=
  let Γ := torusFirstStepModePeriodLattice T
  let D := physicalNativeShellChart A
  let s := infraredScale D.shell J
  let u : ℂ := Real.sqrt (rgTorusVolume T)
  let γ := if α.1.val % 2 = 0 then u else u⁻¹
  let ψ := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
    (finiteVolumeBBFGridField Γ G.grid) α.1 α.2 x
  let scale := (Real.sqrt (T.scale : ℝ) : ℂ) * (1 + KernelChart.z h)^(-(1/2 : ℂ))
  scale • lastModeGridRestriction E ((γ * ((s : ℂ) ^ α.2.order)⁻¹) • ψ)

/-- The field substitution has the required square-root volume scaling
on all terminal legs, including the two retained indices. -/
theorem physicalT3_nativeTerminalRowField_mass_le_of_support
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (J : ℕ) (h : Hist J) {d b : ℕ}
    (E : Fin d ↪ Fin G.modes) (hd : d ≤ b) {I : ℝ}
    (hInv : ‖A.A.symm.toContinuousLinearMap‖ ≤ I) (hz : ‖KernelChart.z h‖ ≤ 1 / 4)
    (hSupport : ∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (E i)) ≠ 0)
    (α : JetLeg) (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    ∑ j, ‖physicalT3NativeTerminalRowField G A J h E α x j‖ ≤
      (2 * b * max 1 (2 * I) ^ 2) * Real.sqrt ((T.scale : ℝ) / rgTorusVolume T) := by
  let D := physicalNativeShellChart A
  let Γ := torusFirstStepModePeriodLattice T
  let s := infraredScale D.shell J
  let L := max 1 (2 * I)
  let z := KernelChart.z h
  let a := (1 + z)^(-(1/2 : ℂ))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hL : 1 ≤ L := le_max_left _ _
  have hjet (i : Fin d) (j : Fin 2) :
      |jetMomentumCoordinate (physicalT3NativeMomentum G A (E i)) j| ≤ L * s := by
    let q := physicalT3NativeMomentum G A (E i)
    have hq : ‖q‖ ≤ 2 * ‖A.A.symm.toContinuousLinearMap‖ * s := by
      exact le_of_not_gt (fun hgt => hSupport i ((lastMode_adaptedCutoff_bounds D J q).2.2 hgt))
    have hc : |jetMomentumCoordinate q j| ≤ ‖q‖ := by
      by_cases hj : j = 0
      · simpa only [jetMomentumCoordinate, hj, ite_true] using
          (show |q.1| ≤ ‖q‖ from le_max_left _ _)
      · simpa only [jetMomentumCoordinate, hj, ite_false] using
          (show |q.2| ≤ ‖q‖ from le_max_right _ _)
    exact hc.trans (hq.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hInv (by norm_num)).trans (le_max_right _ _)) hs.le))
  have hz₀ : ‖z‖ ≤ 1 / 4 := hz
  have hz₁ : (3 / 4 : ℝ) ≤ ‖1 + z‖ := by linarith [norm_one_add_ge (x := z)]
  have hzpos : 0 < ‖1 + z‖ := by linarith
  have ha₂ : a ^ 2 = (1 + z)⁻¹ := by
    dsimp only [a]
    rw [← Complex.cpow_mul_nat, show -(1/2 : ℂ) * ((2 : ℕ) : ℂ) = -1 by norm_num,
      Complex.cpow_neg_one]
  have ha : ‖a‖ ≤ 2 := by
    have hsq := congrArg norm ha₂
    rw [norm_pow, norm_inv] at hsq
    have hb : ‖1 + z‖⁻¹ ≤ (3 / 4 : ℝ)⁻¹ :=
      (inv_le_inv₀ hzpos (by norm_num)).2 hz₁
    nlinarith [norm_nonneg a]
  let u : ℂ := Real.sqrt (rgTorusVolume T)
  let γ := if α.1.val % 2 = 0 then u else u⁻¹
  let ψ := finiteVolumeBBFSiteField Γ (G.flavorTwist D) (finiteVolumeBBFGridField Γ G.grid) α.1 α.2 x
  let w := lastModeGridRestriction E ((γ * ((s : ℂ) ^ α.2.order)⁻¹) • ψ)
  have hw := hmsosSampledTerminal_balancedGridField_mass Γ G.grid E (G.flavorTwist D) α x hs
    (zero_le_one.trans hL) hjet
  rw [witnessLastMode_card_modeQuotient T] at hw
  change (∑ j, ‖w j‖) ≤ (d : ℝ) * L ^ α.2.order * (Real.sqrt (rgTorusVolume T : ℝ))⁻¹ at hw
  have hLpow : L ^ α.2.order ≤ L ^ 2 := pow_le_pow_right₀ hL α.2.property
  change (∑ j, ‖(((Real.sqrt (T.scale : ℝ) : ℂ) * a) • w) j‖) ≤ _
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Finset.mul_sum]
  calc
    _ ≤ (Real.sqrt (T.scale : ℝ) * 2) *
        ((b : ℝ) * L ^ 2 * (Real.sqrt (rgTorusVolume T : ℝ))⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _))
        (hw.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (Nat.cast_le.mpr hd) hLpow (by positivity) (Nat.cast_nonneg _))
          (by positivity)))
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.sqrt_div (Nat.cast_nonneg _)]; dsimp only [L]; ring

/-- The terminal field map sends a balanced native site word to the
corresponding rescaled word, with exactly its derivative weights moved
onto the signed coefficient. -/
theorem physicalT3_nativeTerminalSiteWord_eq_normalized
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (J : ℕ) (h : Hist J)
    {d f : ℕ} (E : Fin d ↪ Fin G.modes)
    (w : Fin f → JetLeg × (HexCoord ⧸ torusFirstStepModePeriodLattice T))
    (hbal : InfraredBalancedLabels (fun i => (w i).1.1)) (K : ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let ψ i := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
      (finiteVolumeBBFGridField Γ G.grid) (w i).1.1 (w i).1.2 (w i).2
    let P := (diracScalarGeneratorMap (Real.sqrt (T.scale : ℝ) : ℂ) id id).comp
      ((lastModeGridRestriction E).comp
        (diracScalarGeneratorMap ((1 + KernelChart.z h)^(-(1/2 : ℂ))) id id))
    ExteriorAlgebra.map P (K • ExteriorAlgebra.ιMulti ℂ f ψ) =
      ((infraredScale D.shell J : ℂ) ^ jetWordOrder (fun i => (w i).1) * K) •
        ExteriorAlgebra.ιMulti ℂ f (fun i => physicalT3NativeTerminalRowField G A J h E (w i).1 (w i).2) := by
  intro Γ D ψ P
  let s := infraredScale D.shell J
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hV : 0 < (rgTorusVolume T : ℝ) := Nat.cast_pos.mpr (rgPeriodBasisVolume_pos T.basis)
  have hu : (Real.sqrt (rgTorusVolume T) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hV).ne'
  rw [map_smul, ExteriorAlgebra.map_apply_ιMulti]
  have he (i : Fin f) :
      physicalT3NativeTerminalRowField G A J h E (w i).1 (w i).2 =
        ((if (w i).1.1.val % 2 = 0 then (Real.sqrt (rgTorusVolume T) : ℂ)
          else (Real.sqrt (rgTorusVolume T) : ℂ)⁻¹) * ((s : ℂ) ^ (w i).1.2.order)⁻¹) •
          P (ψ i) := by
    simp only [physicalT3NativeTerminalRowField, P, ψ, Γ, D, s, LinearMap.comp_apply,
      diracScalarGeneratorMap, gaussianGeneratorMap_id, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, smul_smul] <;> congr 1 <;> ring
  rw [show (fun i => physicalT3NativeTerminalRowField G A J h E (w i).1 (w i).2) = _ from funext he]
  exact hmsosSampledTerminal_balancedJetWord_eq_normalized s hs _ hu (fun i => (w i).1)
    hbal (P ∘ ψ) K

/-- A position-space certificate for the actual prepared terminal input
gives a uniform bound in the native active algebra. The certificate uses
the full incoming interaction, including the last kinetic subtraction.
Each degree has its anchored engineering mass before Fourier readout. -/
theorem physicalT3_nativeTerminalPrepared_le_of_anchoredRows
    (b : ℕ) (H lo hi I : ℝ) (hlo : 0 < lo) :
    ∃ B ≥ (0 : ℝ), ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (J : ℕ) (UV : Algebra G.modes) {m : ℕ} (E : Fin (m + 2) ↪ Fin G.modes),
      m ≤ b → rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
      ‖KernelChart.z (u J).1‖ ≤ 1 / 4 →
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (E i)) ≠ 0) →
      let s := infraredScale (physicalNativeShellChart A).shell J
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
      ∀ δ C : ℝ, 0 ≤ δ → 0 ≤ C →
      ∀ (R : Fin (m + 2) → Type) [∀ k, Fintype (R k)]
        (K : ∀ k, R k → ℂ)
        (w : ∀ k, R k → Fin (2 * (k.val + 1)) →
          JetLeg × (HexCoord ⧸ torusFirstStepModePeriodLattice T)),
      let Γ := torusFirstStepModePeriodLattice T
      let D := physicalNativeShellChart A
      let Y := physicalT3RegularMoment G A u UV J
      let z := KernelChart.z (u J).1
      let Q := Matrix.diagonal fun i =>
        -z * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i)
      let ψ k i j := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
        (finiteVolumeBBFGridField Γ G.grid) (w k i j).1.1 (w k i j).1.2 (w k i j).2
      let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image E))
      (∀ k i, InfraredBalancedLabels (fun j => (w k i j).1.1)) →
      project (finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y) +
        bilinearForm G.modes Q) =
          project (∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (ψ k i)) →
      (∀ k, (∑ i, s ^ jetWordOrder (fun j => (w k i j).1) * ‖K k i‖) ≤
        (rgTorusVolume T : ℝ) * (C * δ) * s ^ (1 - (k.val : ℝ))) →
      ‖physicalT3NativeTerminalPrepared G A u J UV E‖ ≤ B * (C * δ) := by
  let L := 2 * ((b + 2 : ℕ) : ℝ) * max 1 (2 * I) ^ 2
  obtain ⟨B, hB, hbound⟩ := lastMode_terminalReadout_le_of_anchoredRows (b+2) H lo hi L hlo
    (by dsimp only [L]; positivity)
  refine ⟨B, hB, ?_⟩
  intro T G A u J UV m E hm hShape hInv hz hSupport s hLo hHi δ C hδ hC R _
    K w Γ D Y z Q ψ project hbal hRead hMass
  let field k (i : R k) (j : Fin (2 * (k.val + 1))) :=
    physicalT3NativeTerminalRowField G A J (u J).1 E (w k i j).1 (w k i j).2
  let a k (i : R k) := (s : ℂ) ^ jetWordOrder (fun j => (w k i j).1) * K k i
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have he : physicalT3NativeTerminalPrepared G A u J UV E =
      ∑ k, ∑ i, a k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (field k i) := by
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
    change ExteriorAlgebra.map P (_ + _) = _
    rw [h]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      physicalT3_nativeTerminalSiteWord_eq_normalized G A J (u J).1 E
        (w k i) (hbal k i) (K k i)
  rw [he]
  have hd : m + 2 ≤ b + 2 := Nat.add_le_add_right hm 2
  exact hbound T s δ C hShape hLo hHi hδ hC _ hd R a field
    (fun k i j => physicalT3_nativeTerminalRowField_mass_le_of_support G A J (u J).1 E
      hd hInv hz hSupport (w k i j).1 (w k i j).2)
    (by simpa only [a, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le] using hMass)

end

end TiltedIsing.Impl.RG.Packet3
