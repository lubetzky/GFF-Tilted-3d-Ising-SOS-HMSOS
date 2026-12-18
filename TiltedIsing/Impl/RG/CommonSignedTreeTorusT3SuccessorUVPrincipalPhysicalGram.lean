-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPhysicalInsertion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionWeightedGram
import Mathlib.Tactic

/-! # Gram vectors of the physical principal correction coefficient -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Matrix Transfer
open scoped Classical InnerProductSpace

/-- The physical section insertion, with all jet scales included, gives
a Gram representation of each correction coefficient. Only the two
external wave masses enter as additional factors. -/
theorem uvPrincipalPhysicalSectionPower_gram_of_waveMass
    {I K : Type*} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P.s0.val Ci Cg)
    (ha : 0 ≤ a) (h : 2*a ≤ κ*Real.sqrt P.s0.val)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (x : I → Pt) (z : K → Pt) (B : Matrix I (Fin m) ℂ) (W : Matrix (Fin m) K ℂ)
    {b w : ℝ} (n : ℕ) :
    let d (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
    let D := Matrix.diagonal d
    let y i := (ix i).2.val
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let q : ℝ := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    let l := Real.sqrt (Cg * P.s0.val)
    letI := H.normedGroup
    letI := H.innerSpace
    (∀ i, ∑ j, firstIntegrationSpatialWeight a (x i-y j) * ‖(B * D) i j‖ ≤ b) →
    (∀ k, ∑ j, firstIntegrationSpatialWeight a (y j-z k) * ‖(D * W) j k‖ ≤ w) →
    ∃ U : I → H.gramSpace, ∃ V : K → H.gramSpace,
      (∀ i k, (B * (C * (-(J.transpose * C))^n) * W) i k = ⟪U i,V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ b*l) ∧ (∀ k, ‖V k‖ ≤ w*(l*q^n)) := by
  intro d D y C J q l hB hW
  letI normedGroup : NormedAddCommGroup H.gramSpace := H.normedGroup
  letI innerSpace : InnerProductSpace ℂ H.gramSpace := H.innerSpace
  let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
  let Cr : Matrix (Fin m) (Fin m) ℂ :=
    fun i j => jetKernelOneStepJetPairing P.s0.val g.value ((ix i).1,y i) ((ix j).1,y j)
  let Nr := -((D * J * D).transpose * Cr)
  have hd (i : Fin m) : d i ≠ 0 := by
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr P.s0.property.ne')
  have hm := uvPrincipalSectionPower_eq_rescaled d hd B C J.transpose W n
  have hCr : Matrix.diagonal (fun i => (d i)⁻¹) * C * Matrix.diagonal (fun i => (d i)⁻¹) = Cr :=
    (uvPrincipalSectionMatrices_eq_rescaled P O ix).1
  have hJr : D * J.transpose * D = (D * J * D).transpose :=
    (uvPrincipalSectionMatrices_eq_rescaled P O ix).2
  change B * (C * (-(J.transpose * C))^n) * W =
    (B * D) * ((Matrix.diagonal (fun i => (d i)⁻¹) * C * Matrix.diagonal (fun i => (d i)⁻¹)) *
      (-( (D * J.transpose * D) *
        (Matrix.diagonal (fun i => (d i)⁻¹) * C * Matrix.diagonal (fun i => (d i)⁻¹))))^n) *
        (D * W) at hm
  rw [hCr, hJr] at hm
  rw [hm]
  obtain ⟨hgram, hu, hv⟩ := jetKernelOneStep_concrete_gram P.s0.val Cg P.s0.property
    g.value H.left H.right H.gram H.left_bound H.right_bound
  let f (i : Fin m) := ((ix i).1,y i)
  let u i := jetKernelOneStepRescaledVector P.s0.val (fun p : JetLeg × Pt => p.1.2.order) H.left (f i)
  let v i := jetKernelOneStepRescaledVector P.s0.val (fun p : JetLeg × Pt => p.1.2.order) H.right (f i)
  have hN : ∀ j, ∑ i, firstIntegrationSpatialWeight a (y i-y j) * ‖Nr i j‖ ≤ q :=
    (uvPrincipalSectionInsertion_weightedMass_of_control P O H ha h ix).2
  have hq : 0 ≤ q := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) H.line_pos.le) (norm_nonneg _)
  exact uvPrincipalSectionPower_weightedGram_of_factorMass x y z (B * D) Cr Nr (D * W) u v
    (fun i j => hgram (f i) (f j)) ha (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hq
    (fun i => hu (f i)) (fun i => hv (f i)) hB hN hW n

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
