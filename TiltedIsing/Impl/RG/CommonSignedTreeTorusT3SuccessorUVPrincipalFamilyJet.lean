-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalFamilyWaves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionDiscGram
public import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # Full principal section jets for actual first-step histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Matrix Transfer
open scoped InnerProductSpace

local notation "Pt" => ℤ × ℤ

/-- The complete finite principal section jet has a Gram factorization
for the actual first-step family kernels, with separate endpoint maps
for the two original history sides. The geometric order sum stays inside
the section jet, while the incoming and outgoing waves retain their
physical orientations and their own infinite-volume weighted masses. -/
theorem uvPrincipalFamilySectionJet_gram_of_externalExponent
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ P.s0.val Ci Cg)
    (ha : 0 ≤ a) (hκ : 2*a ≤ κ*Real.sqrt P.s0.val)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (member : ι) (haExternal : a ≤ C.externalExponent)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    {d e : ℕ} (x : Fin d → Pt) (z : Fin e → Pt)
    {R : ℝ} (hR : 0 ≤ R) (ζ : ℂ) (hζ : ‖ζ‖ ≤ R) (n : ℕ) :
    let B : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
        (fun i v => (Real.sqrt C.scale : ℂ) * K.externalKernel member (x i-v.val)) i j
    let W : Matrix (Fin m) (Fin e) ℂ := fun j k =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
        (fun k v => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (v.val-z k)) k j
    let C₀ := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let M := vacuumPlanarSpatial_windowCompensator P V ix
    let q : ℝ := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    let l := Real.sqrt (Cg * P.s0.val)
    let jet : Matrix (Fin m) (Fin m) ℂ :=
      ∑ r ∈ Finset.range (n+1), ζ^r • (-(M.transpose*C₀))^r
    letI := H.normedGroup
    letI := H.innerSpace
    R*q < 1 →
    ∃ U : Fin d → H.gramSpace, ∃ V' : Fin e → H.gramSpace,
      (∀ i k, (B * (C₀ * jet) * W) i k = ⟪U i,V' k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ Fintype.card JetLeg *
        (Real.sqrt C.scale * C.externalMass) * l) ∧
      (∀ k, ‖V' k‖ ≤ Fintype.card JetLeg *
        ((Real.sqrt C.scale)⁻¹ * C.externalMass) *
        (l * (1-R*q)⁻¹)) := by
  classical
  intro B W C₀ M q l jet hsmall
  let f₁ (v : Pt) : ℂ := (Real.sqrt C.scale : ℂ) * K.externalKernel member v
  let f₂ (v : Pt) : ℂ := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (-v)
  obtain ⟨hf₁, hm₁⟩ := uvPrincipalFamilyExternalKernel_mass_of_exponent K member haExternal
  obtain ⟨hf₂', hm₂'⟩ := uvPrincipalFamilyExternalKernel_neg_mass_of_exponent K member haExternal
  have hsqrt : 0 < Real.sqrt C.scale := Real.sqrt_pos.mpr C.scale_pos
  have hsqrtNorm : ‖(Real.sqrt C.scale : ℂ)‖ = Real.sqrt C.scale := by
    rw [Complex.norm_real]
    exact Real.norm_of_nonneg (Real.sqrt_nonneg _)
  have hInvNorm : ‖((Real.sqrt C.scale : ℂ)⁻¹)‖ = (Real.sqrt C.scale)⁻¹ := by
    rw [norm_inv, hsqrtNorm]
  have hf₁' : Summable (fun v : Pt =>
      firstIntegrationSpatialWeight a v * ‖f₁ v‖) := by
    have h := hf₁.mul_left (Real.sqrt C.scale)
    apply h.congr
    intro v
    dsimp [f₁]
    rw [norm_mul, hsqrtNorm]
    ring
  have hf₂ : Summable (fun v : Pt =>
      firstIntegrationSpatialWeight a v * ‖f₂ v‖) := by
    have h := hf₂'.mul_left ((Real.sqrt C.scale)⁻¹)
    apply h.congr
    intro v
    dsimp [f₂]
    rw [norm_mul, hInvNorm]
    ring
  have hm₁' : (∑' v : Pt,
      firstIntegrationSpatialWeight a v * ‖f₁ v‖) ≤
        Real.sqrt C.scale * C.externalMass := by
    calc
      _ = ∑' v : Pt, Real.sqrt C.scale *
          (firstIntegrationSpatialWeight a v * ‖K.externalKernel member v‖) := by
            apply tsum_congr
            intro v
            dsimp [f₁]
            rw [norm_mul, hsqrtNorm]
            ring
      _ = Real.sqrt C.scale *
          (∑' v : Pt, firstIntegrationSpatialWeight a v *
            ‖K.externalKernel member v‖) := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left hm₁ (Real.sqrt_nonneg _)
  have hm₂ : (∑' v : Pt,
      firstIntegrationSpatialWeight a v * ‖f₂ v‖) ≤
        (Real.sqrt C.scale)⁻¹ * C.externalMass := by
    calc
      _ = ∑' v : Pt, (Real.sqrt C.scale)⁻¹ *
          (firstIntegrationSpatialWeight a v * ‖K.externalKernel member (-v)‖) := by
            apply tsum_congr
            intro v
            dsimp [f₂]
            rw [norm_mul, hInvNorm]
            ring
      _ = (Real.sqrt C.scale)⁻¹ *
          (∑' v : Pt, firstIntegrationSpatialWeight a v *
            ‖K.externalKernel member (-v)‖) := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left hm₂' (inv_nonneg.mpr hsqrt.le)
  let b (i : Fin d) (v : V) : ℂ :=
    (Real.sqrt C.scale : ℂ) * K.externalKernel member (x i-v.val)
  let w (k : Fin e) (v : V) : ℂ :=
    (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (v.val-z k)
  let WL : Matrix (Fin e) (Fin m) ℂ :=
    vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1 w
  have hzeroB (i : Fin d) (j : Fin m) (hj : (ix j).1.2.order ≠ 0) : B i j = 0 := by
    dsimp [B]
    unfold vacuumPlanarSpatial_sectionLiftWeights
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun v _ => ?_
    apply ite_eq_right
    intro heq
    apply hj
    rw [heq, ix.apply_symm_apply]
    rfl
  have hzeroW (j : Fin m) (k : Fin e) (hj : (ix j).1.2.order ≠ 0) : W j k = 0 := by
    dsimp [W]
    unfold vacuumPlanarSpatial_sectionLiftWeights
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun v _ => ?_
    apply ite_eq_right
    intro heq
    apply hj
    rw [heq, ix.apply_symm_apply]
    rfl
  have hBD : B * Matrix.diagonal (fun j =>
      (P.s0.val : ℂ) ^ (ix j).1.2.order) = B := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj : (ix j).1.2.order = 0
    · rw [hj, pow_zero, mul_one]
    · rw [hzeroB i j hj, zero_mul]
  have hDW : Matrix.diagonal (fun j =>
      (P.s0.val : ℂ) ^ (ix j).1.2.order) * W = W := by
    ext j k
    rw [Matrix.diagonal_mul]
    by_cases hj : (ix j).1.2.order = 0
    · rw [hj, pow_zero, one_mul]
    · rw [hzeroW j k hj, mul_zero]
  have hB (i : Fin d) :
      (∑ j, firstIntegrationSpatialWeight a (x i-(ix j).2.val) *
        ‖(B * Matrix.diagonal (fun j =>
          (P.s0.val : ℂ) ^ (ix j).1.2.order)) i j‖) ≤
        Fintype.card JetLeg * (Real.sqrt C.scale * C.externalMass) := by
    rw [hBD]
    exact uvPrincipalSectionLift_rowMass_le_of_spatialMass ix O.shell.p 0
      (fun _ : Fin 1 => x i) (fun _ v => b i v) f₁
      (fun _ _ => le_of_eq rfl) hf₁' hm₁' 0
  have hW (k : Fin e) :
      (∑ j, firstIntegrationSpatialWeight a ((ix j).2.val-z k) *
        ‖(Matrix.diagonal (fun j =>
          (P.s0.val : ℂ) ^ (ix j).1.2.order) * W) j k‖) ≤
        Fintype.card JetLeg * ((Real.sqrt C.scale)⁻¹ * C.externalMass) := by
    rw [hDW]
    have hrow := uvPrincipalSectionLift_rowMass_le_of_spatialMass ix O.shell.p 1
      (fun _ : Fin 1 => z k) (fun _ v => w k v) f₂
      (fun _ v => by
        dsimp [w, f₂]
        have hv : v.val-z k = -(z k-v.val) := by abel
        rw [hv]) hf₂ hm₂ 0
    have hweight (j : Fin m) :
        firstIntegrationSpatialWeight a ((ix j).2.val-z k) =
          firstIntegrationSpatialWeight a (z k-(ix j).2.val) := by
      rw [show (ix j).2.val-z k = -(z k-(ix j).2.val) by abel,
        firstIntegrationSpatialWeight_neg]
    calc
      _ = ∑ j, firstIntegrationSpatialWeight a (z k-(ix j).2.val) *
          ‖vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
            (fun _ v => w k v) 0 j‖ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hweight]
        rfl
      _ ≤ Fintype.card JetLeg * ((Real.sqrt C.scale)⁻¹ * C.externalMass) := hrow
  exact uvPrincipalPhysicalSectionJet_gram_of_waveMass P O H ha hκ ix x z B W
    hR ζ hζ n hsmall hB hW

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
