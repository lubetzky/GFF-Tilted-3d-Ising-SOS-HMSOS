-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSectionReceiver
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalLiftMass

/-! # Weighted section receiver with the physical lifts and inverses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical FirstSourceGaussianBanach

private theorem uvPrincipalSectionLift_diagonal_of_ne_zero
    {n m : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V)
    (p : Fin 2 → ℝ × ℝ) (c : Fin 2) (A : Fin n → V → ℂ)
    (i : Fin n) (j : Fin m) (s : ℝ)
    (h : vacuumPlanarSpatial_sectionLiftWeights V ix p c A i j ≠ 0) :
    (s : ℂ) ^ (ix j).1.2.order = 1 := by
  by_contra hn
  apply h
  unfold vacuumPlanarSpatial_sectionLiftWeights
  refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun x _ => ?_
  dsimp only
  split
  · rename_i he
    exfalso
    apply hn
    rw [he, Equiv.apply_symm_apply]
    rfl
  · rfl

/-- Bind the physical exterior lifts and the zero-shell section inverse to the
ordered receiver. Each colour uses its own emitter location and field units. -/
theorem uvFieldSection_physicalReceiver_weightedRow_le_of_rate
    {ι : Type*} {Kc : FirstStepFamilyConstants} (K : FirstStepFamilyData ι Kc) (y : ι)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {b κ Ci Cg : ℝ} (H : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ P.s0.val Ci Cg)
    (hb : 0 ≤ b) (hExt : b ≤ Kc.externalExponent) (hrate : 2*b ≤ κ * Real.sqrt P.s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖P.y‖ < 1)
    {n d m : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V)
    (x : Fin n → Pt) (locB locW : Fin d → Fin n) (gB gW : Fin d → ℂ)
    (hgB : ∀ i, ‖gB i‖ = 1) (hgW : ∀ i, ‖gW i‖ = 1) (cScale : ℂ) :
    let B₀ : Matrix (Fin d) (Fin n) ℂ := fun i j => if j = locB i then gB i else 0
    let W₀ : Matrix (Fin d) (Fin n) ℂ := fun i j => if j = locW i then gW i else 0
    let B : Matrix (Fin n) (Fin m) ℂ := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
      (fun u v => cScale * K.externalKernel y (x u - v.val))
    let W : Matrix (Fin n) (Fin m) ℂ := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
      (fun u v => cScale⁻¹ * K.externalKernel y (v.val - x u))
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let R := firstStepGaussianLinearGeneratorMap
      ((1 + C * J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      ((1 + J.transpose * C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let receive p u := ((R.comp (firstStepGaussianLinearGeneratorMap B W)).comp
      (firstStepGaussianLinearGeneratorMap B₀ W₀))
      (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix u)
    ∀ p : Fin d × Fin 2,
      ∑ z : JetLeg × V, ‖receive p z‖ * P.s0.val ^ z.1.2.order *
        firstIntegrationSpatialWeight b
          (x ((if p.2 = 0 then locW else locB) p.1) - z.2.val) ≤
        (Fintype.card JetLeg * (max ‖cScale‖ ‖cScale⁻¹‖ * Kc.externalMass)) *
          (1 - 6 * Fintype.card JetLeg * Ci * ‖P.y‖)⁻¹ := by
  intro B₀ W₀ B W C J R receive p
  let diag (j : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix j).1.2.order
  have hd (j) : diag j ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr P.s0.property.ne')
  let N := (1 - 6 * Fintype.card JetLeg * Ci * ‖P.y‖)⁻¹
  have hN : 0 ≤ N := inv_nonneg.mpr (sub_pos.mpr hsmall).le
  let M := Fintype.card JetLeg * (max ‖cScale‖ ‖cScale⁻¹‖ * Kc.externalMass)
  have hprod (loc : Fin d → Fin n) (g : Fin d → ℂ) (L : Matrix (Fin n) (Fin m) ℂ)
      (i : Fin d) (j : Fin m) :
      ((Matrix.of fun i j => if j = loc i then g i else 0) * L) i j = g i * L (loc i) j := by
    simp [Matrix.mul_apply, ite_mul]
  have hBprod i j : (B₀ * B) i j = gB i * B (locB i) j := hprod locB gB B i j
  have hWprod i j : (W₀ * W) i j = gW i * W (locW i) j := hprod locW gW W i j
  have hBdiag i j (h : (B₀ * B) i j ≠ 0) : diag j = 1 := by
    rw [hBprod i j] at h
    exact uvPrincipalSectionLift_diagonal_of_ne_zero ix _ 0 _ _ _ _
      (fun he => h (by dsimp only [B]; rw [he, mul_zero]))
  have hWdiag i j (h : (W₀ * W) i j ≠ 0) : diag j = 1 := by
    rw [hWprod i j] at h
    exact uvPrincipalSectionLift_diagonal_of_ne_zero ix _ 1 _ _ _ _
      (fun he => h (by dsimp only [W]; rw [he, mul_zero]))
  have hBrow i : ∑ j, firstIntegrationSpatialWeight b (x (locB i) - (ix j).2.val) *
      ‖(B₀ * B) i j‖ ≤ M := by
    simp_rw [hBprod, norm_mul, hgB, one_mul]
    exact (uvPrincipalSectionLift_weightedRow_le_of_externalRate K y ix O.shell.p 0 x
      cScale false hExt (locB i)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
        Kc.externalMass_pos.le) (Nat.cast_nonneg _))
  have hWrow i : ∑ j, firstIntegrationSpatialWeight b (x (locW i) - (ix j).2.val) *
      ‖(W₀ * W) i j‖ ≤ M := by
    simp_rw [hWprod, norm_mul, hgW, one_mul]
    exact (uvPrincipalSectionLift_weightedRow_le_of_externalRate K y ix O.shell.p 1 x
      cScale⁻¹ true hExt (locW i)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
        Kc.externalMass_pos.le) (Nat.cast_nonneg _))
  have hInv (black : Bool) (i : Fin m) :
      ∑ j, firstIntegrationSpatialWeight b ((ix i).2.val - (ix j).2.val) *
        ‖(Matrix.diagonal (fun j => (diag j)⁻¹) *
          (1 - physicalT3NeumannInsertion C J black) * Matrix.diagonal diag)⁻¹ i j‖ ≤ N := by
    rw [uvSection_neumannDenominator_diagonal_conj diag hd C J black]
    exact uvPrincipalSection_normalizedInverse_weightedRow_le_of_rate P O H hb hrate hsmall ix black i
  have hAB : 1 - physicalT3NeumannInsertion C J true = 1 + C * J.transpose := by
    simp [physicalT3NeumannInsertion]
  have hAW : 1 - physicalT3NeumannInsertion C J false = (1 + J.transpose * C).transpose := by
    simp [physicalT3NeumannInsertion]
  let z (i : Fin d) := x ((if p.2 = 0 then locW else locB) i)
  let E₀ : Matrix (Fin d) (Fin n) ℂ := if p.2 = 0 then 0 else B₀
  let F₀ : Matrix (Fin d) (Fin n) ℂ := if p.2 = 0 then W₀ else 0
  have hM : 0 ≤ M := by dsimp [M]; positivity [Kc.externalMass_pos]
  have hRow := uvFieldSection_slottedReceiver_weightedRow_le_of_lift_and_inverse ix E₀ F₀ B W
    (1 + C * J.transpose) (1 + J.transpose * C).transpose z diag hd hb hN
    (by
      intro i j
      by_cases hp : p.2 = 0
      · simp [E₀, hp]
      · simpa only [E₀, ite_eq_right hp] using hBdiag i j)
    (by
      intro i j
      by_cases hp : p.2 = 0
      · simpa only [F₀, ite_eq_left hp] using hWdiag i j
      · simp [F₀, hp])
    (by
      intro i
      by_cases hp : p.2 = 0
      · simpa [E₀, hp] using hM
      · simpa only [E₀, z, ite_eq_right hp] using hBrow i)
    (by
      intro i
      by_cases hp : p.2 = 0
      · simpa only [F₀, z, ite_eq_left hp] using hWrow i
      · simpa [F₀, hp] using hM)
    (fun i => hAB ▸ hInv true i) (fun i => hAW ▸ hInv false i) p
  have hEq (u : JetLeg × V) :
      (((R.comp (firstStepGaussianLinearGeneratorMap B W)).comp
        (firstStepGaussianLinearGeneratorMap E₀ F₀)) (physicalTorusOuterWordVector p))
        (uvResidualSectionSlot ix u) = receive p u := by
    have hf : firstStepGaussianLinearGeneratorMap E₀ F₀ (physicalTorusOuterWordVector p) =
        firstStepGaussianLinearGeneratorMap B₀ W₀ (physicalTorusOuterWordVector p) := by
      by_cases hp : p.2 = 0
      · rw [physicalTorusOuterWordVector, ite_eq_left hp]
        have hF : F₀ = W₀ := ite_eq_left hp
        rw [hF]
        exact (firstStepGaussianLinearGeneratorMap_white E₀ W₀ p.1).trans
          (firstStepGaussianLinearGeneratorMap_white B₀ W₀ p.1).symm
      · rw [physicalTorusOuterWordVector, ite_eq_right hp]
        have hE : E₀ = B₀ := ite_eq_right hp
        rw [hE]
        exact (firstStepGaussianLinearGeneratorMap_black B₀ F₀ p.1).trans
          (firstStepGaussianLinearGeneratorMap_black B₀ W₀ p.1).symm
    simp only [receive, LinearMap.comp_apply, hf]
  change (∑ j, firstIntegrationSpatialWeight b (z p.1 - (ix j).2.val) *
    (‖((R.comp (firstStepGaussianLinearGeneratorMap B W)).comp
      (firstStepGaussianLinearGeneratorMap E₀ F₀)) (physicalTorusOuterWordVector p)
      (uvResidualSectionSlot ix (ix j))‖ * ‖diag j‖)) ≤ M * N at hRow
  simp only [hEq, diag, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos P.s0.property] at hRow
  rw [← ix.sum_comp]
  simpa only [mul_comm (firstIntegrationSpatialWeight b _) _, z] using hRow

end TiltedIsing.Impl.RG.Packet3
