-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPhysicalWaves
public import TiltedIsing.Impl.RG.FirstStepFamilyData
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # Actual first-step external waves on the principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Matrix Lozenge
open scoped InnerProductSpace

local notation "Pt" => ℤ × ℤ

/-- Lower the spatial exponent of an actual first-step external kernel
without changing its weighted mass bound. -/
theorem uvPrincipalFamilyExternalKernel_mass_of_exponent
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (member : ι) {a : ℝ} (ha : a ≤ C.externalExponent) :
    Summable (fun x : Pt => firstIntegrationSpatialWeight a x *
      ‖K.externalKernel member x‖) ∧
      (∑' x : Pt, firstIntegrationSpatialWeight a x *
        ‖K.externalKernel member x‖) ≤ C.externalMass := by
  let f (x : Pt) := firstIntegrationSpatialWeight a x * ‖K.externalKernel member x‖
  let g (x : Pt) := firstIntegrationSpatialWeight C.externalExponent x *
    ‖K.externalKernel member x‖
  have hg := K.external_summable member
  have hnonneg (x : Pt) : 0 ≤ f x := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hle (x : Pt) : f x ≤ g x := by
    dsimp [f, g]
    exact mul_le_mul_of_nonneg_right (firstIntegrationSpatialWeight_mono ha x) (norm_nonneg _)
  have hf : Summable f := hg.of_nonneg_of_le hnonneg hle
  refine ⟨?_, ?_⟩
  · simpa only [f] using hf
  · calc
      (∑' x : Pt, firstIntegrationSpatialWeight a x * ‖K.externalKernel member x‖) ≤
          ∑' x : Pt, g x := hf.tsum_le_tsum hle hg
      _ = firstIntegrationExternalWeightedL1 C.externalExponent (K.externalKernel member) := rfl
      _ ≤ C.externalMass := K.external_mass member

/-- The same bound applies to the reflected external kernel. The lattice
weight is even, so this is an exact change of summation variable. -/
theorem uvPrincipalFamilyExternalKernel_neg_mass_of_exponent
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (member : ι) {a : ℝ} (ha : a ≤ C.externalExponent) :
    Summable (fun x : Pt => firstIntegrationSpatialWeight a x *
      ‖K.externalKernel member (-x)‖) ∧
      (∑' x : Pt, firstIntegrationSpatialWeight a x *
        ‖K.externalKernel member (-x)‖) ≤ C.externalMass := by
  obtain ⟨hs, hm⟩ := uvPrincipalFamilyExternalKernel_mass_of_exponent K member ha
  let f (x : Pt) := firstIntegrationSpatialWeight a x * ‖K.externalKernel member x‖
  let g (x : Pt) := firstIntegrationSpatialWeight a x * ‖K.externalKernel member (-x)‖
  have hcomp : Summable (fun x : Pt => f ((Equiv.neg Pt) x)) :=
    hs.comp_injective (Equiv.neg Pt).injective
  have hg : Summable g := by
    apply hcomp.congr
    intro x
    simp only [f, g, Equiv.neg_apply, firstIntegrationSpatialWeight_neg]
  have hsum : (∑' x : Pt, g x) = ∑' x : Pt, f x := by
    calc
      _ = ∑' x : Pt, f ((Equiv.neg Pt) x) := by
        apply tsum_congr
        intro x
        simp only [f, g, Equiv.neg_apply, firstIntegrationSpatialWeight_neg]
      _ = _ := (Equiv.neg Pt).tsum_eq f
  refine ⟨?_, ?_⟩
  · simpa only [g] using hg
  · rw [hsum]
    exact hm

/-- The actual section lifts of a first-step external kernel have finite
jet row masses bounded by the infinite-volume weighted external mass.
The incoming and outgoing waves retain their original orientations. -/
theorem uvPrincipalFamilySectionLift_rowMass_le_of_externalExponent
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (member : ι) {a : ℝ} (ha : a ≤ C.externalExponent)
    {V : Finset Pt} {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (p : Fin 2 → ℝ × ℝ) (s : Fin d → Pt) :
    let B : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix p 0
        (fun i x => (Real.sqrt C.scale : ℂ) * K.externalKernel member (s i - x.val)) i j
    let W : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix p 1
        (fun i x => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (x.val - s i)) i j
    (∀ i, (∑ j, firstIntegrationSpatialWeight a (s i - (ix j).2.val) * ‖B i j‖) ≤
      Fintype.card JetLeg * (Real.sqrt C.scale * C.externalMass)) ∧
    (∀ i, (∑ j, firstIntegrationSpatialWeight a ((ix j).2.val - s i) * ‖W i j‖) ≤
      Fintype.card JetLeg * ((Real.sqrt C.scale)⁻¹ * C.externalMass)) := by
  intro B W
  obtain ⟨hf, hfM⟩ := uvPrincipalFamilyExternalKernel_mass_of_exponent K member ha
  obtain ⟨hg, hgM⟩ := uvPrincipalFamilyExternalKernel_neg_mass_of_exponent K member ha
  have hsqrt : 0 < Real.sqrt C.scale := Real.sqrt_pos.mpr C.scale_pos
  have hsqrtNorm : ‖(Real.sqrt C.scale : ℂ)‖ = Real.sqrt C.scale := by
    rw [Complex.norm_real]
    exact Real.norm_of_nonneg (Real.sqrt_nonneg _)
  have hInvNorm : ‖((Real.sqrt C.scale : ℂ)⁻¹)‖ = (Real.sqrt C.scale)⁻¹ := by
    rw [norm_inv, hsqrtNorm]
  let fB (z : Pt) : ℂ := (Real.sqrt C.scale : ℂ) * K.externalKernel member z
  let fW (z : Pt) : ℂ := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (-z)
  have hfB : Summable (fun z : Pt => firstIntegrationSpatialWeight a z * ‖fB z‖) := by
    have h := hf.mul_left (Real.sqrt C.scale)
    apply h.congr
    intro z
    dsimp [fB]
    rw [norm_mul, hsqrtNorm]
    ring
  have hfW : Summable (fun z : Pt => firstIntegrationSpatialWeight a z * ‖fW z‖) := by
    have h := hg.mul_left ((Real.sqrt C.scale)⁻¹)
    apply h.congr
    intro z
    dsimp [fW]
    rw [norm_mul, hInvNorm]
    ring
  have hfBM : (∑' z : Pt, firstIntegrationSpatialWeight a z * ‖fB z‖) ≤
      Real.sqrt C.scale * C.externalMass := by
    calc
      _ = ∑' z : Pt, Real.sqrt C.scale *
          (firstIntegrationSpatialWeight a z * ‖K.externalKernel member z‖) := by
            apply tsum_congr
            intro z
            dsimp [fB]
            rw [norm_mul, hsqrtNorm]
            ring
      _ = Real.sqrt C.scale *
          (∑' z : Pt, firstIntegrationSpatialWeight a z * ‖K.externalKernel member z‖) := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left hfM (Real.sqrt_nonneg _)
  have hfWM : (∑' z : Pt, firstIntegrationSpatialWeight a z * ‖fW z‖) ≤
      (Real.sqrt C.scale)⁻¹ * C.externalMass := by
    calc
      _ = ∑' z : Pt, (Real.sqrt C.scale)⁻¹ *
          (firstIntegrationSpatialWeight a z * ‖K.externalKernel member (-z)‖) := by
            apply tsum_congr
            intro z
            dsimp [fW]
            rw [norm_mul, hInvNorm]
            ring
      _ = (Real.sqrt C.scale)⁻¹ *
          (∑' z : Pt, firstIntegrationSpatialWeight a z * ‖K.externalKernel member (-z)‖) := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left hgM (inv_nonneg.mpr hsqrt.le)
  have hB (i : Fin d) (x : V) :
      ‖(Real.sqrt C.scale : ℂ) * K.externalKernel member (s i - x.val)‖ ≤
        ‖fB (s i - x.val)‖ := le_of_eq rfl
  have hW (i : Fin d) (x : V) :
      ‖(Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (x.val - s i)‖ ≤
        ‖fW (s i - x.val)‖ := by
    dsimp only [fW]
    rw [show x.val - s i = -(s i - x.val) by abel]
  constructor
  · intro i
    simpa only [B] using
      (uvPrincipalSectionLift_rowMass_le_of_spatialMass ix p 0 s
        (fun i x => (Real.sqrt C.scale : ℂ) * K.externalKernel member (s i - x.val))
        fB (fun i x => hB i x) hfB hfBM i)
  · intro i
    have hrow := uvPrincipalSectionLift_rowMass_le_of_spatialMass ix p 1 s
      (fun i x => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (x.val - s i))
      fW (fun i x => hW i x) hfW hfWM i
    calc
      _ = ∑ j, firstIntegrationSpatialWeight a (s i - (ix j).2.val) *
          ‖vacuumPlanarSpatial_sectionLiftWeights V ix p 1
            (fun i x => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (x.val - s i)) i j‖ := by
        simp only [W]
        apply Finset.sum_congr rfl
        intro j hj
        rw [show (ix j).2.val - s i = -(s i - (ix j).2.val) by abel,
          firstIntegrationSpatialWeight_neg]
      _ ≤ Fintype.card JetLeg * ((Real.sqrt C.scale)⁻¹ * C.externalMass) := hrow

/-- The finite section correction formed from an actual first-step family
has a Gram factorization at every compensator order. Its two endpoint
prices are precisely the weighted masses of the original oriented
external waves. -/
theorem uvPrincipalFamilySectionPower_gram_of_externalExponent
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ P.s0.val Ci Cg)
    (ha0 : 0 ≤ a) (hκ : 2*a ≤ κ*Real.sqrt P.s0.val)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (member : ι) (ha : a ≤ C.externalExponent)
    {V : Finset Pt} {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (p : Fin 2 → ℝ × ℝ) (s : Fin d → Pt) (n : ℕ) :
    let B : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix p 0
        (fun i x => (Real.sqrt C.scale : ℂ) * K.externalKernel member (s i - x.val)) i j
    let W : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix p 1
        (fun i x => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (x.val - s i)) i j
    let C₀ := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    letI := H.normedGroup
    letI := H.innerSpace
    ∃ U : Fin d → H.gramSpace, ∃ Wgram : Fin d → H.gramSpace,
      (∀ i k, (B * (C₀ * (-(J.transpose * C₀)) ^ n) * W.transpose) i k =
        ⟪U i, Wgram k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ Fintype.card JetLeg * (Real.sqrt C.scale * C.externalMass) *
        Real.sqrt (Cg * P.s0.val)) ∧
      (∀ k, ‖Wgram k‖ ≤ Fintype.card JetLeg * ((Real.sqrt C.scale)⁻¹ * C.externalMass) *
        (Real.sqrt (Cg * P.s0.val) *
          (6 * Fintype.card JetLeg * Ci * ‖P.y‖) ^ n)) := by
  intro B W C₀ J
  let D₀ := Matrix.diagonal (fun j => (P.s0.val : ℂ) ^ (ix j).1.2.order)
  have hBD : B * D₀ = B :=
    (uvPrincipalSectionLift_mul_jetScale ix p 0
      (fun i x => (Real.sqrt C.scale : ℂ) * K.externalKernel member (s i - x.val))
      (P.s0.val : ℂ)).1
  have hDW : D₀ * W.transpose = W.transpose :=
    (uvPrincipalSectionLift_mul_jetScale ix p 1
      (fun i x => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (x.val - s i))
      (P.s0.val : ℂ)).2
  obtain ⟨hB, hW⟩ := uvPrincipalFamilySectionLift_rowMass_le_of_externalExponent
    K member ha ix p s
  have hleft (i : Fin d) :
      (∑ j, firstIntegrationSpatialWeight a (s i - (ix j).2.val) *
        ‖(B * D₀) i j‖) ≤ Fintype.card JetLeg * (Real.sqrt C.scale * C.externalMass) := by
    rw [hBD]
    exact hB i
  have hright (k : Fin d) :
      (∑ j, firstIntegrationSpatialWeight a ((ix j).2.val - s k) *
        ‖(D₀ * W.transpose) j k‖) ≤
        Fintype.card JetLeg * ((Real.sqrt C.scale)⁻¹ * C.externalMass) := by
    rw [hDW]
    exact hW k
  have h := uvPrincipalPhysicalSectionPower_gram_of_waveMass P O H ha0 hκ ix s s B W.transpose
    (b := Fintype.card JetLeg * (Real.sqrt C.scale * C.externalMass))
    (w := Fintype.card JetLeg * ((Real.sqrt C.scale)⁻¹ * C.externalMass)) n hleft hright
  simpa only [C₀, J] using h

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
