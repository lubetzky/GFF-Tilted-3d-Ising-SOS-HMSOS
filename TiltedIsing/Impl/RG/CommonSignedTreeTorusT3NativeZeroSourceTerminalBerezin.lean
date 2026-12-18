-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalConnected
public import TiltedIsing.Impl.Transfer.LastModeMovingPartialBerezin
import all TiltedIsing.Impl.RG.TorusFirstStepSingularTwistPartial
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceAction
import TiltedIsing.Impl.RG.DiracParityBerezinChange
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import Mathlib.Tactic

/-! # Signed Berezin integration on the native terminal array -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Weak51 Grassmann
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeTerminalBerezinRing (d : ℕ) : IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

private theorem terminalSplit_eq_restriction (m k : ℕ) :
    firstStepJointGeneratorSplit m k =
      (lastModeGridRestriction (Fin.castAdd k : Fin m → Fin (m+k))).prod
        (lastModeGridRestriction (Fin.natAdd m : Fin k → Fin (m+k))) := by
  classical
  let l := (Fin.castAdd k : Fin m → Fin (m+k))
  let r := (Fin.natAdd m : Fin k → Fin (m+k))
  let F := firstStepJointGeneratorSplit m k
  let G := (lastModeGridRestriction l).prod (lastModeGridRestriction r)
  have hsep (i : Fin m) (j : Fin k) : l i ≠ r j := by
    intro h
    have h' := congrArg Fin.val h
    change i.val = m + j.val at h'
    omega
  have hleft : F.comp (gaussianGeneratorMap l l) = LinearMap.inl ℂ _ _ := by
    rw [← splitFastLinear_eq]
    exact firstStepJointGeneratorSplit_comp_fast m k
  have hright : F.comp (gaussianGeneratorMap r r) = LinearMap.inr ℂ _ _ := by
    rw [← splitSlowLinear_eq]
    exact firstStepJointGeneratorSplit_comp_slow m k
  have hl (i : Fin m) : F (blackVector (l i)) = (blackVector i, 0) ∧
      F (whiteVector (l i)) = (whiteVector i, 0) := by
    constructor
    · simpa only [LinearMap.comp_apply, gaussianGeneratorMap_black, LinearMap.inl_apply]
        using LinearMap.congr_fun hleft (blackVector i)
    · simpa only [LinearMap.comp_apply, gaussianGeneratorMap_white, LinearMap.inl_apply]
        using LinearMap.congr_fun hleft (whiteVector i)
  have hr (i : Fin k) : F (blackVector (r i)) = (0, blackVector i) ∧
      F (whiteVector (r i)) = (0, whiteVector i) := by
    constructor
    · simpa only [LinearMap.comp_apply, gaussianGeneratorMap_black, LinearMap.inr_apply]
        using LinearMap.congr_fun hright (blackVector i)
    · simpa only [LinearMap.comp_apply, gaussianGeneratorMap_white, LinearMap.inr_apply]
        using LinearMap.congr_fun hright (whiteVector i)
  change F = G
  apply (Pi.basisFun ℂ (Fin (2 * (m+k)))).ext
  intro j
  obtain ⟨i | i, rfl⟩ := (colorSumEquiv (m+k)).surjective j
  · rw [Pi.basisFun_apply, colorSumEquiv_inl]
    refine Fin.addCases (m := m) (n := k) (motive := fun i => F (blackVector i) = G (blackVector i))
      (fun i => (hl i).1.trans ?_) (fun i => (hr i).1.trans ?_) i
    · simp [G, lastModeGridRestriction, l, r, (Fin.castAdd_injective m k).eq_iff,
        fun j => (hsep i j).symm]
    · simp [G, lastModeGridRestriction, l, r, (Fin.natAdd_injective k m).eq_iff,
        fun j => hsep j i]
  · rw [Pi.basisFun_apply, colorSumEquiv_inr]
    refine Fin.addCases (m := m) (n := k) (motive := fun i => F (whiteVector i) = G (whiteVector i))
      (fun i => (hl i).2.trans ?_) (fun i => (hr i).2.trans ?_) i
    · simp [G, lastModeGridRestriction, l, r, (Fin.castAdd_injective m k).eq_iff,
        fun j => (hsep i j).symm]
    · simp [G, lastModeGridRestriction, l, r, (Fin.natAdd_injective k m).eq_iff,
        fun j => hsep j i]

/-- The unnormalized Berezin readout on the actual ordered terminal array
uses a determinant only on its discarded block. The two retained
eigenvalues are coefficients of a polynomial factor. -/
theorem physicalT3_nativeTerminalBerezin_of_activeMoment
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes)
    {m : ℕ} (E : Fin (m + 2) ↪ Fin G.modes)
    (hE : E ∘ Fin.natAdd m = selected) (hEven : GrassmannEven UV) :
    let μ := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J)
    let g i := physicalT3TerminalCovariance G A J (u J).1 selected i i
    let L : Fin m → Fin (m+2) := Fin.castAdd 2
    let R : Fin 2 → Fin (m+2) := Fin.natAdd m
    let cov (i : Fin m) := g (E (L i)) / (T.scale : ℂ)
    let bare w := (T.scale : ℂ) *
      (physicalT3TerminalDenominator G A J (u J).1 (selected w) / (1 + KernelChart.z (u J).1))
    μ ≠ 0 → (∀ i, i ∉ Set.range (E ∘ L) → g i = 0) → (∀ i, cov i ≠ 0) →
    let kinetic (i : Fin (m + 2)) := Fin.addCases (fun j => (cov j)⁻¹) bare i
    μ * berezin (m+2) (NormedSpace.exp (physicalT3NativeTerminalPrepared G A u J UV E) *
        bilinearExp (m+2) (Matrix.diagonal kinetic)) =
      (∏ i : Fin m, (cov i)⁻¹) * berezin 2 (physicalT3NativeStoppedPolynomial G A u J selected UV) := by
  intro μ g L R cov bare hμ hg hcov kinetic
  classical
  let X := NormedSpace.exp (physicalT3NativeTerminalPrepared G A u J UV E)
  let K := Matrix.diagonal (kinetic ∘ L)
  have hkinL : kinetic ∘ L = fun i => (cov i)⁻¹ := by
    funext i
    simp [Function.comp_apply, kinetic, L]
  have hkinR : kinetic ∘ R = bare := by
    funext i
    simp [Function.comp_apply, kinetic, R]
  have hK : K⁻¹.transpose = Matrix.diagonal cov := by
    have hunit : IsUnit (fun i => (cov i)⁻¹) :=
      Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (inv_ne_zero (hcov i))
    dsimp only [K]
    rw [hkinL, Matrix.inv_diagonal, Matrix.diagonal_transpose]
    congr 1
    funext i
    calc
      _ = ((hunit.unit⁻¹ : (Fin m → ℂ)ˣ) : Fin m → ℂ) i :=
        congrFun (Ring.inverse_unit hunit.unit) i
      _ = (↑((hunit.apply i).unit⁻¹) : ℂ) := hunit.val_inv_apply i
      _ = cov i := by simp
  have hdiag (i : Fin m) : kinetic (L i) ≠ 0 := by
    change (kinetic ∘ L) i ≠ 0
    rw [hkinL]
    exact inv_ne_zero (hcov i)
  have hInt := lastMode_partialBerezin_diagonal (m := m) (k := 2) kinetic hdiag X
  dsimp only at hInt
  change firstStepFastBerezinPartial m 2 _ =
    K.det • (finiteVolumeShellMoment K⁻¹.transpose _ _ X * bilinearExp 2 (Matrix.diagonal (kinetic ∘ R)))
      at hInt
  rw [hK, hkinR, terminalSplit_eq_restriction] at hInt
  change firstStepFastBerezinPartial m 2 _ = K.det •
    (finiteVolumeShellMoment (Matrix.diagonal cov) (lastModeGridRestriction L)
      (lastModeGridRestriction R) X * bilinearExp 2 (Matrix.diagonal bare)) at hInt
  have hMoment := physicalT3_nativeStoppedInteraction_eq_activeMoment G A u J selected UV E hE hg hEven hμ
  change physicalT3NativeStoppedInteraction G A u J selected UV =
    μ • finiteVolumeShellMoment (Matrix.diagonal cov) (lastModeGridRestriction L)
      (lastModeGridRestriction R) X at hMoment
  have hdet : K.det = ∏ i : Fin m, (cov i)⁻¹ := by
    dsimp only [K]
    rw [Matrix.det_diagonal, hkinL]
  have hBare :
      IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) = bilinearExp 2 (Matrix.diagonal bare) :=
    (Dimers.bipartiteBilinearExp_eq_nilpotent_exp _).symm
  rw [physicalT3NativeStoppedPolynomial_eq_interaction_mul_bare, hMoment, hBare,
    firstStepFastBerezin_fubini (m := m) (k := 2), hInt, smul_mul_assoc, ← hdet]
  simp only [map_smul, smul_eq_mul]
  ring

/-- The determinant of the scalar change on the four retained generators is
(t^4). This gives the exact complex retained Jacobian with the native
cumulative normalization. -/
theorem physicalT3_nativeRetainedBerezin_rescale_of_square
    {N Z t : ℂ} (hN : N ≠ 0) (hZ : Z ≠ 0) (ht : t^2 = N / Z) (X : Algebra 2) :
    (Z / N)^2 * berezin 2 (ExteriorAlgebra.map (diracScalarGeneratorMap t id id) X) = berezin 2 X := by
  rw [diracScalarGeneratorMap, gaussianGeneratorMap_id, diracBerezin_map_linear, LinearMap.det_toMatrix,
    LinearMap.det_smul, LinearMap.det_id,
    show Module.finrank ℂ (GeneratorSpace 2) = 2 * 2 by
      simpa only [GeneratorSpace, Fintype.card_fin] using
        (Module.finrank_fintype_fun_eq_card (R := ℂ) (η := Fin (2*2))), mul_one, pow_mul, ht,
    ← mul_assoc, ← mul_pow]
  have h : Z / N * (N / Z) = 1 := by field_simp
  rw [h, one_pow, one_mul]

end

end TiltedIsing.Impl.RG.Packet3
