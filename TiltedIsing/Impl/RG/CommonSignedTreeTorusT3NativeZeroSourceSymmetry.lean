-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceAction
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalTranslation
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalColour
import all TiltedIsing.Impl.Transfer.LastModeMovingTerminalCoefficients
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusGrid
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import Mathlib.Tactic

/-! # Colour and translation symmetry on the native stopped interaction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

/-- A Fourier gauge on the black modes and its reciprocal on the
corresponding white modes. -/
@[expose] def physicalT3ModeGauge {d : ℕ} (a : Fin d → ℂ) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
  firstStepGaussianLinearGeneratorMap (fun i j => if i = j then a i else 0)
    (fun i j => if i = j then (a i)⁻¹ else 0)

@[simp] theorem physicalT3ModeGauge_black {d : ℕ} (a : Fin d → ℂ) (i : Fin d) :
    physicalT3ModeGauge a (blackVector i) = a i • blackVector i := by
  simp [physicalT3ModeGauge, ite_smul]

@[simp] theorem physicalT3ModeGauge_white {d : ℕ} (a : Fin d → ℂ) (i : Fin d) :
    physicalT3ModeGauge a (whiteVector i) = (a i)⁻¹ • whiteVector i := by
  simp [physicalT3ModeGauge, ite_smul]

private theorem nativeGeneratorMap_ext {d : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {f g : GeneratorSpace d →ₗ[ℂ] V}
    (hb : ∀ i, f (blackVector i) = g (blackVector i))
    (hw : ∀ i, f (whiteVector i) = g (whiteVector i)) : f = g := by
  apply (Pi.basisFun ℂ (Fin (2 * d))).ext
  intro j
  obtain ⟨i | i, rfl⟩ := (colorSumEquiv d).surjective j
  · rw [Pi.basisFun_apply, colorSumEquiv_inl]
    exact hb i
  · rw [Pi.basisFun_apply, colorSumEquiv_inr]
    exact hw i

private theorem nativeGauge_comp_projection {d : ℕ} (a : Fin d → ℂ)
    (active : Finset (Fin d)) :
    (physicalT3ModeGauge a).comp (finiteVolumeActiveModeProjection active) =
      (finiteVolumeActiveModeProjection active).comp (physicalT3ModeGauge a) := by
  apply nativeGeneratorMap_ext <;>
    intro i <;> by_cases hi : i ∈ active <;> simp [hi]

private theorem nativeGauge_comp_scalar {d : ℕ} (a : Fin d → ℂ) (t : ℂ) :
    (physicalT3ModeGauge a).comp (diracScalarGeneratorMap t id id) =
      (diracScalarGeneratorMap t id id).comp (physicalT3ModeGauge a) := by
  apply nativeGeneratorMap_ext <;> intro i <;>
    simp [diracScalarGeneratorMap, smul_smul]

private theorem nativeGauge_map_of_comp {n d : ℕ} (a : Fin n → ℂ) (b : Fin d → ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (hP : (physicalT3ModeGauge b).comp P = P.comp (physicalT3ModeGauge a))
    {X : Algebra n} (hX : ExteriorAlgebra.map (physicalT3ModeGauge a) X = X) :
    ExteriorAlgebra.map (physicalT3ModeGauge b) (ExteriorAlgebra.map P X) =
      ExteriorAlgebra.map P X := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hP, ← ExteriorAlgebra.map_comp_map,
    AlgHom.comp_apply, hX]

private theorem nativeGauge_diagonalExp {d : ℕ} (a g : Fin d → ℂ)
    (ha : ∀ i, a i ≠ 0) :
    ExteriorAlgebra.map (physicalT3ModeGauge a) (bilinearExp d (Matrix.diagonal g)) =
      bilinearExp d (Matrix.diagonal g) := by
  have hnil : IsNilpotent (bilinearForm d (Matrix.diagonal g)) :=
    ⟨_, bilinearForm_pow_eq_zero _⟩
  rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, IsNilpotent.map_exp hnil]
  congr 1
  classical
  have he : bilinearForm d (Matrix.diagonal g) = ∑ i, g i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hg : ExteriorAlgebra.map (physicalT3ModeGauge a) (pair (n := d) i i) = pair i i := by
    change ExteriorAlgebra.map (physicalT3ModeGauge a)
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) = _
    rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
      physicalT3ModeGauge_black, physicalT3ModeGauge_white, map_smul, map_smul,
      smul_mul_smul_comm, mul_inv_cancel₀ (ha i), one_smul]
    rfl
  rw [map_smul, hg]

private theorem nativeGauge_shellMoment {n d : ℕ}
    (a : Fin n → ℂ) (b : Fin d → ℂ) (g : Fin n → ℂ)
    (ha : ∀ i, a i ≠ 0) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (hP : (physicalT3ModeGauge b).comp P = P.comp (physicalT3ModeGauge a))
    {X : Algebra n} (hX : ExteriorAlgebra.map (physicalT3ModeGauge a) X = X) :
    ExteriorAlgebra.map (physicalT3ModeGauge b)
      (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id P X) =
        finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id P X := by
  classical
  let B i j := if i = j then a i else 0
  let W i j := if i = j then (a i)⁻¹ else 0
  have hcov : (Matrix.of fun i j => ∑ k, ∑ l, B i k * Matrix.diagonal g k l * W j l) =
      Matrix.diagonal g := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [B, W, Matrix.of_apply, Matrix.diagonal_apply_eq, ite_mul, zero_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [mul_comm (a i) (g i), mul_assoc, mul_inv_cancel₀ (ha i), mul_one]
    · simp [B, W, Matrix.diagonal_apply, mul_ite, ite_mul, h]
  have hsplit : ((physicalT3ModeGauge a).prodMap (physicalT3ModeGauge b)).comp
      ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prod P) =
        ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prod P).comp (physicalT3ModeGauge a) := by
    apply LinearMap.ext
    intro v
    exact Prod.ext rfl (LinearMap.congr_fun hP v)
  have h := externalCovarianceFunctional_colourLinear_naturality (Matrix.diagonal g) B W
    (physicalT3ModeGauge b) (ExteriorAlgebra.map (LinearMap.id.prod P) X)
  change externalCovarianceFunctional (Matrix.diagonal g)
      (ExteriorAlgebra.map ((physicalT3ModeGauge a).prodMap (physicalT3ModeGauge b))
        (ExteriorAlgebra.map (LinearMap.id.prod P) X)) = _ at h
  rw [hcov, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hsplit,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hX] at h
  exact h.symm

/-- Diagonal native regular contractions preserve every Fourier gauge
fixing the incoming polynomial. This includes the field rescalings
and kinetic subtractions at all depths. -/
theorem physicalT3_regularMoment_map_gauge_of_uvGauge
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (a : Fin G.modes → ℂ) (ha : ∀ i, a i ≠ 0)
    (hUV : ExteriorAlgebra.map (physicalT3ModeGauge a) UV = UV) (j : ℕ) :
    ExteriorAlgebra.map (physicalT3ModeGauge a) (physicalT3RegularMoment G A u UV j) =
      physicalT3RegularMoment G A u UV j := by
  induction j with
  | zero => exact hUV
  | succ j ih =>
    cases j with
    | zero =>
      rw [physicalT3RegularMoment, physicalTorusFirstShellMoment]
      unfold physicalTorusGridMatrix
      exact nativeGauge_shellMoment a a _ ha _ (nativeGauge_comp_projection a _) hUV
    | succ j =>
      rw [physicalT3RegularMoment]
      unfold physicalTorusGridMatrix
      apply nativeGauge_shellMoment a a _ ha _ (nativeGauge_comp_projection a _)
      apply nativeGauge_map_of_comp a a _ (nativeGauge_comp_scalar a _)
      rw [map_mul, ih, nativeGauge_diagonalExp a _ ha]

private theorem nativeGauge_comp_selected {d : ℕ} (a : Fin d → ℂ)
    (selected : Fin 2 → Fin d) (hSelected : Function.Injective selected) :
    let label (i : Fin d) : Fin 2 := if i = selected 0 then 0 else 1
    let keep := (gaussianGeneratorMap label label).comp
      (finiteVolumeActiveModeProjection (Finset.univ.image selected))
    (physicalT3ModeGauge (a ∘ selected)).comp keep = keep.comp (physicalT3ModeGauge a) := by
  classical
  intro label keep
  have hlabel (w : Fin 2) : label (selected w) = w := by
    fin_cases w
    · simp [label]
    · have h : selected 1 ≠ selected 0 := fun he => (by decide : (1 : Fin 2) ≠ 0) (hSelected he)
      simp [label, h]
  apply nativeGeneratorMap_ext <;> intro i <;>
    by_cases hi : i ∈ Finset.univ.image selected
  all_goals first
    | obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
      simp [keep, hi, hlabel]
    | simp [keep, hi]

/-- The terminal contraction preserves the gauge induced on the same
ordered selected pair. No mode is exchanged in passing to the readout. -/
theorem physicalT3_nativeStoppedInteraction_map_gauge_of_uvGauge
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (hSelected : Function.Injective selected)
    (UV : Algebra G.modes) (a : Fin G.modes → ℂ) (ha : ∀ i, a i ≠ 0)
    (hUV : ExteriorAlgebra.map (physicalT3ModeGauge a) UV = UV) :
    let Q := physicalT3NativeStoppedInteraction G A u J selected UV
    ExteriorAlgebra.map (physicalT3ModeGauge (a ∘ selected)) Q = Q := by
  intro Q
  unfold Q physicalT3NativeStoppedInteraction
  apply nativeGauge_map_of_comp _ _ _ (nativeGauge_comp_scalar _ _)
  unfold physicalT3TerminalCovariance
  apply nativeGauge_shellMoment a _ _ ha _ (nativeGauge_comp_selected a selected hSelected)
  apply nativeGauge_map_of_comp a a _ (nativeGauge_comp_scalar a _)
  rw [map_mul, physicalT3_regularMoment_map_gauge_of_uvGauge G A u UV a ha hUV,
    nativeGauge_diagonalExp a _ ha]

private theorem nativeSelectedPair_coordinate_eq_zero_of_gauge (Q : Algebra 2)
    (a : Fin 2 → ℂ) (b w : Fin 2) (ha : a w ≠ 0) (hne : a b ≠ a w)
    (hQ : ExteriorAlgebra.map (physicalT3ModeGauge a) Q = Q) :
    (monomialBasis 2).coord
      {colorSumEquiv 2 (Sum.inl b), colorSumEquiv 2 (Sum.inr w)} Q = 0 := by
  classical
  let legs := ({colorSumEquiv 2 (Sum.inl b), colorSumEquiv 2 (Sum.inr w)} : Finset (Fin 4))
  let c := Sum.elim a (fun i => (a i)⁻¹) ∘ (colorSumEquiv 2).symm
  have hc : physicalT3ModeGauge a = gaussianDiagonalScale c := by
    have hscale (j : Fin 4) :
        gaussianDiagonalScale c ((Pi.basisFun ℂ (Fin 4)) j) =
          c j • (Pi.basisFun ℂ (Fin 4)) j := by
      funext i
      by_cases hi : i = j <;> simp [gaussianDiagonalScale, Pi.basisFun_apply, hi]
    apply (Pi.basisFun ℂ (Fin 4)).ext
    intro j
    rw [hscale]
    obtain ⟨i | i, rfl⟩ := (colorSumEquiv 2).surjective j
    · rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change physicalT3ModeGauge a (blackVector i) =
        c (colorSumEquiv 2 (Sum.inl i)) • blackVector i
      simp [c]
    · rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change physicalT3ModeGauge a (whiteVector i) =
        c (colorSumEquiv 2 (Sum.inr i)) • whiteVector i
      simp [c]
  have hprod : ∏ j ∈ legs, c j = a b * (a w)⁻¹ := by
    have hn : colorSumEquiv 2 (Sum.inl b) ≠ colorSumEquiv 2 (Sum.inr w) :=
      fun he => Sum.inl_ne_inr ((colorSumEquiv 2).injective he)
    simp [legs, Finset.prod_insert, hn, c]
  rw [hc] at hQ
  have h := congrArg ((monomialBasis 2).coord legs) hQ
  rw [initialEndpoint_diagonal_coordinate, hprod] at h
  have hp : a b * (a w)⁻¹ ≠ 1 := by
    rw [← div_eq_mul_inv]
    exact fun he => hne ((div_eq_one_iff_eq ha).mp he)
  have hz : (a b * (a w)⁻¹ - 1) * (monomialBasis 2).coord legs Q = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hp)

/-- Colour charge and translations force the four-field shape on the
actual native interaction before the selected kinetic factor. Distinct
selected characters exclude the two mixed-momentum quadratic terms. -/
theorem physicalT3_nativeStoppedInteraction_shape_of_uvSymmetries
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes)
    (hSelected : Function.Injective selected)
    (hChar : (G.grid (selected 0)).2 ≠ (G.grid (selected 1)).2)
    (hColour : ExteriorAlgebra.map (lastModeColourScale G.modes 2) UV = UV)
    (hTranslation : ∀ x : (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T,
      ExteriorAlgebra.map (lastMode_gridTranslation _ G.grid x) UV = UV) :
    let Q := physicalT3NativeStoppedInteraction G A u J selected UV
    Q = grassmannScalarPart 2 Q • 1 + (monomialBasis 2).coord {0, 2} Q • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Q • pair 1 1 -
        (monomialBasis 2).coord Finset.univ Q • (pair 0 0 * pair 1 1) := by
  intro Q
  obtain ⟨x, hx⟩ : ∃ x : (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T,
      (G.grid (selected 0)).2 x ≠ (G.grid (selected 1)).2 x := by
    by_contra! he
    exact hChar (DFunLike.ext _ _ he)
  let a (i : Fin G.modes) := (G.grid i).2 x
  have ha (i : Fin G.modes) : a i ≠ 0 := ((G.grid i).2.val_isUnit x).ne_zero
  have hG := physicalT3_nativeStoppedInteraction_map_gauge_of_uvGauge G A u J selected
    hSelected UV a ha (hTranslation x)
  have hC := physicalT3_nativeStoppedInteraction_map_gauge_of_uvGauge G A u J selected
    hSelected UV (fun _ => 2) (fun _ => by norm_num) hColour
  apply lastMode_selectedPolynomial_shape Q
  · exact hC
  · exact nativeSelectedPair_coordinate_eq_zero_of_gauge Q (a ∘ selected) 0 1
      (ha (selected 1)) hx hG
  · exact nativeSelectedPair_coordinate_eq_zero_of_gauge Q (a ∘ selected) 1 0
      (ha (selected 0)) hx.symm hG

end

end TiltedIsing.Impl.RG.Packet3
