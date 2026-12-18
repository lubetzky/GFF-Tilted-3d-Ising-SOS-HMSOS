-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledGaussianPrefix
public import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledGaussianStart
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation

/-! # Transport of the sourced sampled shell in the selected frame -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach TensorProduct

/-- The actual shell multiplier at a selected momentum vanishes
on the unit plateau. The first step uses the bare annulus and each
successor uses the neighboring cutoffs in the half-scale chart. This
holds at a zero of the dispersion as well (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledCausalShell_eq_zero_of_plateau
    (D : AdaptedInfraredCutoffData) (z Z : ℕ → ℝ) (reference : Bool)
    (j : ℕ) (ω : Fin 2) (q : ℝ × ℝ)
    (hj : adaptedInfraredCutoff D j q = 1)
    (hj' : adaptedInfraredCutoff D (j + 1) q = 1) :
    criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) reference)
        z Z reference j ω q = 0 := by
  cases j with
  | zero =>
    simp [criticalCausalShells, criticalMatchingShell_halfCutoff, adaptedInfraredShellCutoff,
      hj, hj']
  | succ j =>
    rw [criticalCausalShells, criticalAbsorbedShell_halfCutoff]
    simp [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, adaptedInfraredShellCutoff,
      hj, hj']

/-- In the selected-mode split the actual sampled diagonal shell is
the pullback of its discarded block. The two selected entries are
zero on the common plateau. The proof uses the actual shell symbol
and works at either Fermi zero (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledShellCovariance_eq_discarded_of_plateau {d n : ℕ}
    (D : AdaptedInfraredCutoffData) (z Z : ℕ → ℝ) (reference : Bool) (j : ℕ)
    (b : Fin n ↪ Fin d) (a : Fin 2 → Fin d) (q : Fin 2 → ℝ × ℝ)
    (eigenvalue : Fin d → ℂ)
    (hcover : ∀ i, i ∉ Set.range b → i ∈ Set.range a)
    (heigenvalue : ∀ ω, eigenvalue (a ω) =
      criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) reference)
        z Z reference j ω (q ω))
    (hj : ∀ ω, adaptedInfraredCutoff D j (q ω) = 1)
    (hj' : ∀ ω, adaptedInfraredCutoff D (j + 1) (q ω) = 1) :
    let B (i : Fin d) (v : Fin n) : ℂ := if b v = i then 1 else 0
    let C := Matrix.diagonal (eigenvalue ∘ b)
    Matrix.diagonal eigenvalue =
      (Matrix.of fun i l => ∑ v, ∑ w, B i v * C v w * B l w) := by
  classical
  intro B C
  have hz (i : Fin d) (hi : i ∉ Set.range b) : eigenvalue i = 0 := by
    obtain ⟨ω, rfl⟩ := hcover i hi
    rw [heigenvalue, hmsosSampledCausalShell_eq_zero_of_plateau D z Z reference j ω _
      (hj ω) (hj' ω)]
  have hnot (i : Fin d) (hi : i ∉ Set.range b) (v : Fin n) : b v ≠ i :=
    fun h => hi ⟨v, h⟩
  ext i l
  by_cases hi : i ∈ Set.range b
  · obtain ⟨v, rfl⟩ := hi
    by_cases hl : l ∈ Set.range b
    · obtain ⟨w, rfl⟩ := hl
      simp [B, C, Matrix.diagonal_apply, Function.comp_apply, b.injective.eq_iff,
        ite_mul, mul_ite, eq_comm]
      split_ifs with hv
      · rw [hv]
      · rfl
    · simp [B, hnot l hl]
  · simp [B, hnot i hi, Matrix.diagonal_apply, hz i hi]

private noncomputable def sampledShellTensor {M : Type*} [AddCommGroup M] [Module ℂ M]
    (m : ℕ) : (Algebra m ⊗[ℂ] ExteriorAlgebra ℂ M) ≃ₗ[ℂ]
      ExteriorAlgebra ℂ (GeneratorSpace m × M) :=
  (GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace m))
    (fun i : ℕ => ⋀[ℂ]^i M)).trans
      (ExteriorAlgebra.prodEquivTensor ℂ (GeneratorSpace m) M).symm.toLinearEquiv

private theorem sampledShellTensor_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    {m : ℕ} (U : Algebra m) (V : ExteriorAlgebra ℂ M) :
    sampledShellTensor m (U ⊗ₜ[ℂ] V) =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) M) U *
      ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) M) V :=
  ExteriorAlgebra.prodEquivTensor_symm_tmul ℂ (GeneratorSpace m) M U V

private noncomputable def sampledShellExternal {M : Type*} [AddCommGroup M] [Module ℂ M]
    {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) :
    ExteriorAlgebra ℂ (GeneratorSpace m × M) →ₗ[ℂ] ExteriorAlgebra ℂ M :=
  (TensorProduct.lid ℂ (ExteriorAlgebra ℂ M)).toLinearMap.comp
    ((TensorProduct.map (gaussianCovarianceFunctional C) LinearMap.id).comp
      (sampledShellTensor m).symm.toLinearMap)

private theorem sampledShellExternal_separated {M : Type*} [AddCommGroup M] [Module ℂ M]
    {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (U : Algebra m) (V : ExteriorAlgebra ℂ M) :
    sampledShellExternal C
        (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) M) U *
         ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) M) V) =
      gaussianCovarianceFunctional C U • V := by
  rw [← sampledShellTensor_apply]
  simp [sampledShellExternal]

private theorem sampledShellExternal_map {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (f : M →ₗ[ℂ] N)
    (U : ExteriorAlgebra ℂ (GeneratorSpace m × M)) :
    ExteriorAlgebra.map f (sampledShellExternal C U) =
      sampledShellExternal C (ExteriorAlgebra.map (LinearMap.id.prodMap f) U) := by
  let e := sampledShellTensor (M := M) m
  let L := (ExteriorAlgebra.map f).toLinearMap.comp ((sampledShellExternal C).comp e.toLinearMap)
  let R := (sampledShellExternal C).comp
    ((ExteriorAlgebra.map (LinearMap.id.prodMap f)).toLinearMap.comp e.toLinearMap)
  have hl : (LinearMap.id.prodMap f).comp (LinearMap.inl ℂ (GeneratorSpace m) M) =
      LinearMap.inl ℂ (GeneratorSpace m) N := by ext v <;> simp
  have hr : (LinearMap.id.prodMap f).comp (LinearMap.inr ℂ (GeneratorSpace m) M) =
      (LinearMap.inr ℂ (GeneratorSpace m) N).comp f := by ext v <;> simp
  have he : L = R := by
    apply TensorProduct.ext'
    intro X Y
    simp only [L, R, e, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply,
      sampledShellTensor_apply, sampledShellExternal_separated, map_smul, map_mul,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hl, hr]
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, sampledShellExternal_separated]
  simpa only [L, R, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    AlgHom.toLinearMap_apply] using LinearMap.congr_fun he (e.symm U)

private theorem sampledShellExternal_mul {M : Type*} [AddCommGroup M] [Module ℂ M]
    {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (U : ExteriorAlgebra ℂ (GeneratorSpace m × M)) (V : ExteriorAlgebra ℂ M) :
    sampledShellExternal C
        (U * ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) M) V) =
      sampledShellExternal C U * V := by
  let e := sampledShellTensor (M := M) m
  let L := (sampledShellExternal C).comp
    ((LinearMap.mulRight ℂ (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) M) V)).comp
      e.toLinearMap)
  let R := (LinearMap.mulRight ℂ V).comp ((sampledShellExternal C).comp e.toLinearMap)
  have he : L = R := by
    apply TensorProduct.ext'
    intro X Y
    simp only [L, R, e, LinearMap.comp_apply, LinearEquiv.coe_coe, sampledShellTensor_apply,
      LinearMap.mulRight_apply, mul_assoc, ← map_mul, sampledShellExternal_separated, smul_mul_assoc]
  simpa only [L, R, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.mulRight_apply] using LinearMap.congr_fun he (e.symm U)

private theorem sampledShell_split_moment {d m k : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin d → Fin m → ℂ)
    (q : GeneratorSpace d →ₗ[ℂ] GeneratorSpace k)
    (s : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (f : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m)
    (t : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)
    (hs : ((firstStepGaussianLinearGeneratorMap B W).prod q).comp s =
      (f.prodMap t).comp ((firstStepGaussianLinearGeneratorMap B W).prod q))
    (U : Algebra d) :
    let p := firstStepGaussianLinearGeneratorMap B W
    let frame := ExteriorAlgebra.map (p.prod q)
    let C' : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
    frame (finiteVolumeShellMoment C' LinearMap.id s U) =
      hmsosSampledGaussianLift
        ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map (LinearMap.id.prod f)).toLinearMap)
        (ExteriorAlgebra.map t).toLinearMap (frame U) := by
  intro p frame C'
  let R := GeneratorSpace m × GeneratorSpace k
  let K : R →ₗ[ℂ] GeneratorSpace m × R :=
    (LinearMap.fst ℂ (GeneratorSpace m) (GeneratorSpace k)).prod (f.prodMap t)
  let L := (externalCovarianceFunctional (d := m) C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod f)).toLinearMap
  let I := LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace k)
  let J := LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k)
  let E := sampledShellExternal (M := R) C
  have hK : K.comp (p.prod q) = (p.prodMap (p.prod q)).comp (LinearMap.id.prod s) := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (LinearMap.congr_fun hs x).symm
  have hI : K.comp I = (LinearMap.id.prodMap I).comp (LinearMap.id.prod f) := by
    apply LinearMap.ext
    intro x
    change (x, f x, t 0) = (x, f x, 0)
    rw [map_zero]
  have hJ : K.comp J = (LinearMap.inr ℂ (GeneratorSpace m) R).comp (J.comp t) := by
    apply LinearMap.ext
    intro x
    change (0, f 0, t x) = (0, 0, t x)
    rw [map_zero]
  have he : E.comp (ExteriorAlgebra.map K).toLinearMap =
      hmsosSampledGaussianLift L (ExteriorAlgebra.map t).toLinearMap := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span m k)
    rintro _ ⟨a, b, c, u, v, e, _, _, rfl⟩
    change E (ExteriorAlgebra.map K (ExteriorAlgebra.map I (gaussianColourWord u v) *
      ExteriorAlgebra.map J (ExteriorAlgebra.ιMulti ℂ c e))) = _
    rw [map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hI,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hJ,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_apply]
    rw [show E = sampledShellExternal C from rfl, sampledShellExternal_mul, ← sampledShellExternal_map]
    change ExteriorAlgebra.map I (L (gaussianColourWord u v)) *
      ExteriorAlgebra.map J (ExteriorAlgebra.map t (ExteriorAlgebra.ιMulti ℂ c e)) = _
    rw [gaussianExternalWord, sampledGaussianLift_separated]
    rfl
  change frame (externalCovarianceFunctional C' (ExteriorAlgebra.map (LinearMap.id.prod s) U)) = _
  have hnat := externalCovarianceFunctional_colourLinear_naturality (d := d) C B W
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (ExteriorAlgebra.map (LinearMap.id.prod s) U)
  rw [ExteriorAlgebra.map_id, AlgHom.id_apply] at hnat
  rw [← hnat]
  change ExteriorAlgebra.map (p.prod q)
    (sampledShellExternal C (ExteriorAlgebra.map (p.prodMap LinearMap.id)
      (ExteriorAlgebra.map (LinearMap.id.prod s) U))) = _
  rw [sampledShellExternal_map, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have hp : (LinearMap.id.prodMap (p.prod q)).comp (p.prodMap LinearMap.id) = p.prodMap (p.prod q) := by
    ext x <;> rfl
  rw [hp, ← hK, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact LinearMap.congr_fun he (frame U)

private theorem sampledShellForm_commute {m k : ℕ}
    (K : Matrix (Fin m) (Fin m) ℂ) (V : Algebra k) :
    Commute
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace k)) (bilinearForm m K))
      (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k)) V) := by
  induction V using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | ι v =>
    let a : ⋀[ℂ]^2 (GeneratorSpace m) := ⟨_, bilinearForm_mem_exteriorPower K⟩
    let b : ⋀[ℂ]^1 (GeneratorSpace k) := ⟨ExteriorAlgebra.ι ℂ v, by
      simpa only [pow_one] using LinearMap.mem_range_self (ExteriorAlgebra.ι ℂ) v⟩
    simpa [a, b, Commute, SemiconjBy] using ExteriorAlgebra.map_inl_inr_anticomm ℂ 2 1 a b
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

private theorem sampledShellExp_commute {m k : ℕ}
    (K : Matrix (Fin m) (Fin m) ℂ) (V : Algebra k) :
    Commute
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace k)) (bilinearExp m K))
      (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k)) V) := by
  rw [bilinearExp, finiteExp, map_sum]
  exact Commute.sum_left _ _ _ fun j _ => by
    rw [map_smul, map_pow]
    exact ((sampledShellForm_commute K V).pow_left j).smul_left _

private theorem sampledShellLift_mul_blocks {m k : ℕ}
    (L : Algebra m →ₗ[ℂ] Algebra m) (R : Algebra k →ₗ[ℂ] Algebra k)
    (K : Matrix (Fin m) (Fin m) ℂ) (K' : Matrix (Fin k) (Fin k) ℂ)
    (U : GaussianExternalAlgebra m k) :
    let I := ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace k))
    let J := ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k))
    hmsosSampledGaussianLift L R (U * (I (bilinearExp m K) * J (bilinearExp k K'))) =
      hmsosSampledGaussianLift
        (L.comp (LinearMap.mulRight ℂ (bilinearExp m K)))
        (R.comp (LinearMap.mulRight ℂ (bilinearExp k K'))) U := by
  intro I J
  let A := (hmsosSampledGaussianLift L R).comp
    (LinearMap.mulRight ℂ (I (bilinearExp m K) * J (bilinearExp k K')))
  let B := hmsosSampledGaussianLift
    (L.comp (LinearMap.mulRight ℂ (bilinearExp m K)))
    (R.comp (LinearMap.mulRight ℂ (bilinearExp k K')))
  have h : A = B := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span m k)
    rintro _ ⟨a, b, c, u, v, e, _, _, rfl⟩
    let X := gaussianColourWord u v
    let Y := ExteriorAlgebra.ιMulti ℂ c e
    change hmsosSampledGaussianLift L R
      ((I X * J Y) * (I (bilinearExp m K) * J (bilinearExp k K'))) = B (I X * J Y)
    rw [(sampledShellExp_commute K Y).symm.mul_mul_mul_comm, ← map_mul I, ← map_mul J]
    simp only [B, I, J, sampledGaussianLift_separated, LinearMap.comp_apply, LinearMap.mulRight_apply]
  exact LinearMap.congr_fun h U

/-- Local frame data on the same finite sampled prefix. The covariance is
the pullback from discarded modes, the surviving fields split into the
two blocks, and the kinetic correction has its two diagonal blocks in
the very same frame. All equations precede any exterior insertion or
source (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure HmsosCanonicalSampledShellFrameInputs {d n : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix d n) (S : HmsosCanonicalSampledSplitGaussian n)
    (frame : GeneratorSpace d →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace 2)) : Prop where
  steps :
    ∃ (B W : Fin d → Fin n → ℂ) (q : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2),
      frame = (firstStepGaussianLinearGeneratorMap B W).prod q ∧
      ∀ j < G.J,
        ∃ (C : Matrix (Fin n) (Fin n) ℂ)
          (f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n) (k : Fin 2 → ℂ)
          (K : Matrix (Fin n) (Fin n) ℂ),
          Matrix.diagonal (G.shells.eigenvalue j) =
            (Matrix.of fun i l => ∑ a, ∑ b, B i a * C a b * W l b) ∧
          frame.comp (G.shells.fieldScale j • finiteVolumeActiveModeProjection (G.shells.active (j + 1))) =
            (f.prodMap (G.shells.fieldScale j • LinearMap.id)).comp frame ∧
          ExteriorAlgebra.map frame (bilinearForm d (G.shells.kinetic j)) =
            ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace 2))
              (bilinearForm n K) +
            ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace 2))
              (bilinearForm 2 (Matrix.diagonal k)) ∧
          S.discardedStep j = (externalCovarianceFunctional C).comp
            ((ExteriorAlgebra.map (LinearMap.id.prod f)).toLinearMap.comp
              (LinearMap.mulRight ℂ (bilinearExp n K))) ∧
          S.selectedStep j = hmsosSampledSelectedMap (G.shells.fieldScale j) k

set_option backward.isDefEq.respectTransparency false in
/-- The sampled shell on an arbitrary polynomial is the coefficientwise
discarded integration and the selected kinetic and field substitution.
The selected covariance is zero, and the two selected variables
remain external even at a singular twist (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledShellTransport_of_frame {d n : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix d n) (S : HmsosCanonicalSampledSplitGaussian n)
    (frame : GeneratorSpace d →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace 2))
    (H : HmsosCanonicalSampledShellFrameInputs G S frame)
    (j : ℕ) (hj : j < G.J) (U : Algebra d) :
    ExteriorAlgebra.map frame
      (G.shells.expectation j (U * NormedSpace.exp (bilinearForm d (G.shells.kinetic j)))) =
      hmsosSampledGaussianLift (S.discardedStep j) (S.selectedStep j)
        (ExteriorAlgebra.map frame U) := by
  obtain ⟨B, W, q, rfl, h⟩ := H.steps
  obtain ⟨C, f, k, K, hC, hf, hK, hL, hR⟩ := h j hj
  let frame := (firstStepGaussianLinearGeneratorMap B W).prod q
  let K' := Matrix.diagonal k
  let I := ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace 2))
  let J := ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace 2))
  let A := bilinearForm d (G.shells.kinetic j)
  have ha : IsNilpotent A := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hleft : IsNilpotent (I (bilinearForm n K)) :=
    (show IsNilpotent (bilinearForm n K) from ⟨_, bilinearForm_pow_eq_zero _⟩).map I
  have hright : IsNilpotent (J (bilinearForm 2 K')) :=
    (show IsNilpotent (bilinearForm 2 K') from ⟨_, bilinearForm_pow_eq_zero _⟩).map J
  change ExteriorAlgebra.map frame A = I (bilinearForm n K) + J (bilinearForm 2 K') at hK
  have hexp : ExteriorAlgebra.map frame (NormedSpace.exp A) =
      I (bilinearExp n K) * J (bilinearExp 2 K') := by
    rw [finiteVolume_exp_eq_nilpotent_exp A ha, IsNilpotent.map_exp ha, hK,
      IsNilpotent.exp_add_of_commute (sampledShellForm_commute K _) hleft hright,
      stoppedBilinearExp_eq_exp, IsNilpotent.map_exp (show IsNilpotent (bilinearForm n K) from
        ⟨_, bilinearForm_pow_eq_zero _⟩), stoppedBilinearExp_eq_exp,
      IsNilpotent.map_exp (show IsNilpotent (bilinearForm 2 K') from ⟨_, bilinearForm_pow_eq_zero _⟩)]
  change ExteriorAlgebra.map frame (finiteVolumeShellMoment (Matrix.diagonal (G.shells.eigenvalue j))
    LinearMap.id (G.shells.fieldScale j • finiteVolumeActiveModeProjection (G.shells.active (j + 1)))
    (U * NormedSpace.exp A)) = _
  rw [hC, sampledShell_split_moment C B W q _ f _ hf, map_mul, hexp,
    sampledShellLift_mul_blocks, hL, hR, hmsosSampledSelectedMap, LinearMap.comp_assoc]

/-- The generator map underlying the numbered split used in
`HmsosCanonicalSampledGaussianHistoryInputs`. The dimension equality
only changes the indexing type. -/
@[expose] noncomputable def hmsosSampledGaussianFrame {d n : ℕ} (h : d = n + 2)
    (e : GeneratorSpace (n + 2) ≃ₗ[ℂ] GeneratorSpace (n + 2)) :
    GeneratorSpace d →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace 2) := by
  subst d
  exact (firstStepJointGeneratorSplit n 2).comp e.toLinearMap

private theorem hmsosSampledGaussianFrame_apply {d n : ℕ} (h : d = n + 2)
    (e : GeneratorSpace (n + 2) ≃ₗ[ℂ] GeneratorSpace (n + 2)) (U : Algebra d) :
    ExteriorAlgebra.map (hmsosSampledGaussianFrame h e) U =
      ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2)
        (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h) U)) := by
  subst d
  rw [hmsosSampledGaussianFrame, ← ExteriorAlgebra.map_comp_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Supply the `shellTransport` field of the existing sampled Gaussian
prefix from the local covariance, field substitution and quadratic
blocks of its numbered frame (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledShellTransport_of_numberedFrame {d n : ℕ}
    (h : d = n + 2) (e : GeneratorSpace (n + 2) ≃ₗ[ℂ] GeneratorSpace (n + 2))
    (G : HmsosCanonicalSampledSourcePrefix d n) (S : HmsosCanonicalSampledSplitGaussian n)
    (H : HmsosCanonicalSampledShellFrameInputs G S (hmsosSampledGaussianFrame h e)) :
    ∀ j < G.J,
      let split (U : Algebra d) :=
        ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2)
          (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h) U))
      ∀ U, split (G.shells.expectation j
          (U * NormedSpace.exp (bilinearForm d (G.shells.kinetic j)))) =
        hmsosSampledGaussianLift (S.discardedStep j) (S.selectedStep j) (split U) := by
  intro j hj split U
  simpa only [hmsosSampledGaussianFrame_apply, split] using
    hmsosCanonicalSampledShellTransport_of_frame G S _ H j hj U

end TiltedIsing.Impl.Transfer
