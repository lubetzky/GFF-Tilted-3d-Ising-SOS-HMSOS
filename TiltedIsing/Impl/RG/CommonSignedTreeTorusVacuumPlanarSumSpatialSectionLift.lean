-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOrder
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointCoordinates
import TiltedIsing.Impl.RG.DiracParityFlavorExchange
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import Mathlib.Tactic

/-! # Factor the projected outer lift through the original zero jets -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

private theorem vacuumPlanarSpatial_windowGeneratorMap_color {d : ℕ}
    (sites : ℕ ≃ Pt) (c : Fin 2) (i : Fin d) :
    initialEndpoint_windowGeneratorMap sites d
      (if c = 0 then blackVector i else whiteVector i) =
      Finsupp.single (Fin.castLE (by decide : 2 ≤ 4) c, firstTreeWindowSite sites d i) 1 := by
  fin_cases c
  · change initialEndpoint_windowGeneratorMap sites d (blackVector i) =
      Finsupp.single (0,firstTreeWindowSite sites d i) 1
    have h : blackVector i = (Pi.basisFun ℂ (Fin (2*d))) (i.castLE (by omega)) := by
      rw [Pi.basisFun_apply]
      rfl
    rw [h, initialEndpoint_windowGeneratorMap, Module.Basis.constr_basis]
    simp [firstTreeWindowOutput, firstTreeWindowSite, i.isLt]
  · change initialEndpoint_windowGeneratorMap sites d (whiteVector i) =
      Finsupp.single (1,firstTreeWindowSite sites d i) 1
    have h : whiteVector i = (Pi.basisFun ℂ (Fin (2*d))) ⟨d+i.val, by omega⟩ := by
      rw [Pi.basisFun_apply]
      rfl
    rw [h, initialEndpoint_windowGeneratorMap, Module.Basis.constr_basis]
    simp [firstTreeWindowOutput, firstTreeWindowSite, show ¬d+i.val < d by omega]

/-- Actual coefficients of an undifferentiated exterior leg after the
reflected Fermi substitution. Each flavour enters once at its own phase. -/
@[expose] noncomputable def vacuumPlanarSpatial_sectionLiftWeights {n m : ℕ}
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (p : Fin 2 → ℝ × ℝ)
    (c : Fin 2) (A : Fin n → V → ℂ) (i : Fin n) (j : Fin m) : ℂ :=
  ∑ f : Fin 2, ∑ x : V, let a := vacuumPlanarSpatial_flavorColor (f,c)
    if j = ix.symm ((a,JetMultiIndex.zero),x) then
      A i x * vacuumPlanarSpatial_jetPhase p a x.val else 0

/-- The projected outer lift is colour preserving on the actual section.
The only nonzero rows in its coefficient matrices are at the zero jets. -/
theorem vacuumPlanarSpatial_sectionLift_eq_generatorMap {n d m : ℕ}
    (sites : ℕ ≃ Pt) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (p : Fin 2 → ℝ × ℝ)
    (hV : ∀ x : V, sites.symm (-x.val) < d)
    (B W : Fin n → V → ℂ) (B₀ W₀ : Fin n → Fin d → ℂ)
    (hB : ∀ u (x : V), B₀ u ⟨sites.symm (-x.val),hV x⟩ = B u x)
    (hW : ∀ u (x : V), W₀ u ⟨sites.symm (-x.val),hV x⟩ = W u x) :
    ((vacuumPlanarSpatial_outerSubstitution V p (vacuumPlanarSpatial_jetGenerator ix)).comp
      (initialEndpoint_windowGeneratorMap sites d)).comp (firstStepGaussianLinearGeneratorMap B₀ W₀) =
      firstStepGaussianLinearGeneratorMap (vacuumPlanarSpatial_sectionLiftWeights V ix p 0 B)
        (vacuumPlanarSpatial_sectionLiftWeights V ix p 1 W) := by
  classical
  let j (x : V) : Fin d := ⟨sites.symm (-x.val),hV x⟩
  have hj : Function.Injective j := fun x y h => Subtype.ext
    (neg_injective (sites.symm.injective (congrArg Fin.val h)))
  let out := vacuumPlanarSpatial_outerSubstitution V p (vacuumPlanarSpatial_jetGenerator ix)
  let proj := out.comp (initialEndpoint_windowGeneratorMap sites d)
  have hp (c : Fin 2) (x : V) :
      proj (if c = 0 then blackVector (j x) else whiteVector (j x)) =
      ∑ f : Fin 2, let a := vacuumPlanarSpatial_flavorColor (f,c)
        vacuumPlanarSpatial_jetPhase p a x.val •
          (if c = 0 then blackVector (ix.symm ((a,JetMultiIndex.zero),x))
          else whiteVector (ix.symm ((a,JetMultiIndex.zero),x))) := by
    rw [LinearMap.comp_apply, vacuumPlanarSpatial_windowGeneratorMap_color]
    have hSite : firstTreeWindowSite sites d (j x) = -x.val := sites.apply_symm_apply _
    rw [hSite]
    change out (Finsupp.single (vacuumPlanarSpatial_originalOccurrence V (c,x)) 1) = _
    rw [vacuumPlanarSpatial_outerSubstitution_retained]
    apply Finset.sum_congr rfl
    intro f _
    have hc : (vacuumPlanarSpatial_flavorColor (f,c)).val % 2 = 0 ↔ c = 0 := by
      fin_cases f <;> fin_cases c <;> decide
    simp only [vacuumPlanarSpatial_jetGenerator, hc]
  have hz (c : Fin 2) (k : Fin d) (hk : k ∉ Set.range j) :
      proj (if c = 0 then blackVector k else whiteVector k) = 0 := by
    rw [LinearMap.comp_apply, vacuumPlanarSpatial_windowGeneratorMap_color]
    have hn : (Fin.castLE (by decide : 2 ≤ 4) c, firstTreeWindowSite sites d k) ∉
        Set.range (vacuumPlanarSpatial_originalOccurrence V) := by
      rintro ⟨⟨f,x⟩,h⟩
      apply hk
      refine ⟨x,Fin.ext ?_⟩
      have hh : -x.val = sites k.val := congrArg Prod.snd h
      exact sites.symm_apply_eq.mpr hh
    unfold out vacuumPlanarSpatial_outerSubstitution
    let b : Module.Basis FieldOccurrence ℂ (FieldOccurrence →₀ ℂ) := Finsupp.basisSingleOne
    change b.constr ℂ _ (b _) = _
    rw [Module.Basis.constr_basis, dite_eq_right hn]
  have hSum (c : Fin 2) (A : Fin n → V → ℂ) (A₀ : Fin n → Fin d → ℂ)
      (hA : ∀ u x, A₀ u (j x) = A u x) (u : Fin n) :
      proj (∑ k, A₀ u k • (if c = 0 then blackVector k else whiteVector k)) =
      ∑ k, vacuumPlanarSpatial_sectionLiftWeights V ix p c A u k •
        (if c = 0 then blackVector k else whiteVector k) := by
    simp only [map_sum, map_smul]
    have hOutside (k : Fin d) (_ : k ∈ Finset.univ) (hk : k ∉ Finset.univ.image j) :
        A₀ u k • proj (if c = 0 then blackVector k else whiteVector k) = 0 := by
      rw [hz c k (fun ⟨x,hx⟩ => hk (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩)), smul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image j)) hOutside,
      Finset.sum_image hj.injOn]
    simp_rw [hA, hp, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    unfold vacuumPlanarSpatial_sectionLiftWeights
    simp_rw [Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply diracGenerator_linear_ext
  · intro i
    simp only [LinearMap.comp_apply, firstStepGaussianLinearGeneratorMap_black]
    exact hSum 0 B B₀ hB i
  · intro i
    simp only [LinearMap.comp_apply, firstStepGaussianLinearGeneratorMap_white]
    exact hSum 1 W W₀ hW i

/-- The pulled-back covariance uses only the same-flavour zero-jet
entries of the absorbed spatial matrix. -/
theorem vacuumPlanarSpatial_sectionLift_covariance {n m : ℕ}
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (p : Fin 2 → ℝ × ℝ)
    (B W : Fin n → V → ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (k : Fin 2 → V → V → ℂ)
    (hK : ∀ (f g : Fin 2) (x y : V),
      K (ix.symm ((jetBlackLabel f,JetMultiIndex.zero),x))
        (ix.symm ((jetWhiteLabel g,JetMultiIndex.zero),y)) = if f = g then k f x y else 0)
    (u v : Fin n) :
    (∑ i, ∑ j, vacuumPlanarSpatial_sectionLiftWeights V ix p 0 B u i * K i j *
      vacuumPlanarSpatial_sectionLiftWeights V ix p 1 W v j) =
      ∑ f : Fin 2, ∑ x : V, ∑ y : V,
        (B u x * vacuumPlanarSpatial_jetPhase p (jetBlackLabel f) x.val) * k f x y *
        (W v y * vacuumPlanarSpatial_jetPhase p (jetWhiteLabel f) y.val) := by
  classical
  have hb (f : Fin 2) : vacuumPlanarSpatial_flavorColor (f,0) = jetBlackLabel f := by
    fin_cases f <;> rfl
  have hw (f : Fin 2) : vacuumPlanarSpatial_flavorColor (f,1) = jetWhiteLabel f := by
    fin_cases f <;> rfl
  let b (f : Fin 2) (x : V) := ix.symm ((jetBlackLabel f,JetMultiIndex.zero),x)
  let w (f : Fin 2) (x : V) := ix.symm ((jetWhiteLabel f,JetMultiIndex.zero),x)
  let l (f : Fin 2) (x : V) := B u x * vacuumPlanarSpatial_jetPhase p (jetBlackLabel f) x.val
  let r (f : Fin 2) (x : V) := W v x * vacuumPlanarSpatial_jetPhase p (jetWhiteLabel f) x.val
  have hsum₁ (i : Fin m) :
      (∑ j, K i j * vacuumPlanarSpatial_sectionLiftWeights V ix p 1 W v j) =
        ∑ f : Fin 2, ∑ y : V, K i (w f y) * r f y := by
    simp only [vacuumPlanarSpatial_sectionLiftWeights, hw, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp [w, r, mul_ite]
  have hsum₂ (j : Fin m) :
      (∑ i, vacuumPlanarSpatial_sectionLiftWeights V ix p 0 B u i * K i j) =
        ∑ f : Fin 2, ∑ x : V, l f x * K (b f x) j := by
    simp only [vacuumPlanarSpatial_sectionLiftWeights, hb, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [b, l, ite_mul]
  let L (i : Fin m) := vacuumPlanarSpatial_sectionLiftWeights V ix p 0 B u i
  let R (j : Fin m) := vacuumPlanarSpatial_sectionLiftWeights V ix p 1 W v j
  calc
    _ = ∑ i, L i * (∑ j, K i j * R j) := by simp only [L, R, Finset.mul_sum, mul_assoc]
    _ = ∑ i, L i * (∑ f : Fin 2, ∑ y : V, K i (w f y) * r f y) := by
      simp only [R, hsum₁]
    _ = ∑ f : Fin 2, ∑ y : V, (∑ i, L i * K i (w f y)) * r f y := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_comm
    _ = ∑ f : Fin 2, ∑ y : V, (∑ g : Fin 2, ∑ x : V, l g x * K (b g x) (w f y)) * r f y := by
      simp only [L, hsum₂]
    _ = ∑ f : Fin 2, ∑ y : V, ∑ x : V, l f x * k f x y * r f y := by
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro y _
      simp only [Finset.sum_mul, b, w, hK]
      rw [Finset.sum_eq_single f]
      · simp only [ite_true]
      · intro g _ hg
        simp [hg]
      · simp
    _ = _ := Finset.sum_congr rfl fun f _ => Finset.sum_comm

/-- At the physical exterior weights the two scale factors cancel and
the two zero-jet phases are the reflected Fourier phases. -/
theorem vacuumPlanarSpatial_sectionLift_covariance_physical {I : Type*} {n m : ℕ}
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData I C) (z : I)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (p : Fin 2 → ℝ × ℝ) (s : Fin n → Pt)
    (K : Matrix (Fin m) (Fin m) ℂ) (k : Fin 2 → V → V → ℂ)
    (hK : ∀ (f g : Fin 2) (x y : V),
      K (ix.symm ((jetBlackLabel f,JetMultiIndex.zero),x))
        (ix.symm ((jetWhiteLabel g,JetMultiIndex.zero),y)) = if f = g then k f x y else 0)
    (u v : Fin n) :
    let B (i : Fin n) (x : V) := (Real.sqrt C.scale : ℂ) * D.externalKernel z (s i - x.val)
    let W (i : Fin n) (y : V) := (Real.sqrt C.scale : ℂ)⁻¹ * D.externalKernel z (y.val - s i)
    let e (f : Fin 2) (x : Pt) :=
      Complex.exp (Complex.I * (momentumPairing (p f) (rgIntegerDisplacement x) : ℂ))
    (∑ i, ∑ j, vacuumPlanarSpatial_sectionLiftWeights V ix p 0 B u i * K i j *
      vacuumPlanarSpatial_sectionLiftWeights V ix p 1 W v j) =
      ∑ f : Fin 2, ∑ x : V, ∑ y : V,
        D.externalKernel z (s u - x.val) * e f x.val * k f x y *
          (D.externalKernel z (y.val - s v) * e f (-y.val)) := by
  intro B W e
  rw [vacuumPlanarSpatial_sectionLift_covariance V ix p B W K k hK u v]
  have hb (f : Fin 2) (x : Pt) : vacuumPlanarSpatial_jetPhase p (jetBlackLabel f) x = e f x := by
    fin_cases f <;> rfl
  have hw (f : Fin 2) (x : Pt) : vacuumPlanarSpatial_jetPhase p (jetWhiteLabel f) x = e f (-x) := by
    unfold vacuumPlanarSpatial_jetPhase e
    congr 2
    fin_cases f <;>
      simp [jetWhiteLabel, infraredLabelFlavor, infraredSignedMomentum, sourceMomentumDot,
        momentumPairing, rgIntegerDisplacement] <;> ring
  have hs : (Real.sqrt C.scale : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr C.scale_pos).ne'
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [hb, hw]
  unfold B W
  calc
    _ = ((Real.sqrt C.scale : ℂ) * (Real.sqrt C.scale : ℂ)⁻¹) *
        (D.externalKernel z (s u - x.val) * e f x.val * k f x y *
          (D.externalKernel z (y.val-s v) * e f (-y.val))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hs, one_mul]

end TiltedIsing.Impl.RG.Packet3

