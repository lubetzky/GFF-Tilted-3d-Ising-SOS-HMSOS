-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPhysicalInsertion
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionWeightedGram
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionPowerMass
import Mathlib.Tactic

/-! # Uniform Gram vectors of the section correction on a compensator disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Matrix Transfer
open scoped Classical InnerProductSpace

/-- Every finite compensation jet has the same Gram cap on a disc
where the insertion mass times the disc radius is less than one. The
left vector uses the original wave. The geometric sum enters only
the right vector, before the residual determinant is taken. -/
theorem uvPrincipalSectionJet_gram_of_columnMass
    {I J K H : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Matrix I J ℂ) (C N : Matrix J J ℂ) (W : Matrix J K ℂ)
    (u v : J → H) (hC : ∀ i j, C i j = ⟪u i,v j⟫_ℂ)
    {l r b q w R : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hR : 0 ≤ R) (hsmall : R*q < 1)
    (hu : ∀ j, ‖u j‖ ≤ l) (hv : ∀ j, ‖v j‖ ≤ r)
    (hB : ∀ i, ∑ j, ‖B i j‖ ≤ b) (hN : ∀ j, ∑ i, ‖N i j‖ ≤ q)
    (hW : ∀ k, ∑ j, ‖W j k‖ ≤ w) (s : ℂ) (hs : ‖s‖ ≤ R) (n : ℕ) :
    let E : Matrix J J ℂ := ∑ m ∈ Finset.range (n+1), s^m • N^m
    ∃ U : I → H, ∃ V : K → H,
      (∀ i k, (B * (C * E) * W) i k = ⟪U i,V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ b*l) ∧ (∀ k, ‖V k‖ ≤ w*(r*(1-R*q)⁻¹)) := by
  intro E
  have hpow (m : ℕ) (j : J) : ∑ i, ‖(N ^ m) i j‖ ≤ q^m := by
    have hweight (z : ℤ × ℤ) : firstIntegrationSpatialWeight 0 z = 1 := by
      simp [firstIntegrationSpatialWeight]
    simpa only [sectionColMass, hweight, one_mul] using
      sectionColMass_pow_le (a := 0) le_rfl hq (fun _ => 0) N
        (fun k => by simpa only [sectionColMass, hweight, one_mul] using hN k) m j
  have hgeom : Summable (fun m : ℕ => (R*q)^m) :=
    summable_geometric_of_lt_one (mul_nonneg hR hq) hsmall
  have hE (j : J) : ∑ i, ‖E i j‖ ≤ (1-R*q)⁻¹ := by
    calc
      _ ≤ ∑ i, ∑ m ∈ Finset.range (n+1), ‖s‖^m * ‖(N^m) i j‖ := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [E, Matrix.sum_apply, Matrix.smul_apply, norm_smul, norm_pow] using
          norm_sum_le (Finset.range (n+1)) (fun m => s^m • (N^m) i j)
      _ = ∑ m ∈ Finset.range (n+1), ‖s‖^m * ∑ i, ‖(N^m) i j‖ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.range (n+1), (R*q)^m := by
        apply Finset.sum_le_sum
        intro m _
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs _) (hpow m j)
          (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (pow_nonneg hR _)
      _ ≤ _ := by
        rw [← tsum_geometric_of_lt_one (mul_nonneg hR hq) hsmall]
        exact hgeom.sum_le_tsum _ (fun m _ => pow_nonneg (mul_nonneg hR hq) m)
  simpa only [pow_one] using uvPrincipalSectionPower_gram_of_columnMass B C E W u v hC hl hr
    (inv_nonneg.mpr (sub_nonneg.mpr hsmall.le)) hu hv hB hE hW 1

/-- The physical section jet on the closed compensator disc retains
the rescaled cutoff-zero shell Gram factor and the two ordered waves.
Its cap is uniform in the jet order and in the section size. -/
theorem uvPrincipalPhysicalSectionJet_gram_of_waveMass
    {I K : Type*} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P.s0.val Ci Cg)
    (ha : 0 ≤ a) (h : 2*a ≤ κ*Real.sqrt P.s0.val)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (x : I → Pt) (z : K → Pt) (B : Matrix I (Fin m) ℂ) (W : Matrix (Fin m) K ℂ)
    {b w R : ℝ} (hR : 0 ≤ R) (v : ℂ) (hv : ‖v‖ ≤ R) (n : ℕ) :
    let d (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
    let D := Matrix.diagonal d
    let y i := (ix i).2.val
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let q : ℝ := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    let l := Real.sqrt (Cg * P.s0.val)
    let jet : Matrix (Fin m) (Fin m) ℂ :=
      ∑ k ∈ Finset.range (n+1), v^k • (-(J.transpose * C))^k
    letI := H.normedGroup
    letI := H.innerSpace
    R*q < 1 →
    (∀ i, ∑ j, firstIntegrationSpatialWeight a (x i-y j) * ‖(B * D) i j‖ ≤ b) →
    (∀ k, ∑ j, firstIntegrationSpatialWeight a (y j-z k) * ‖(D * W) j k‖ ≤ w) →
    ∃ U : I → H.gramSpace, ∃ V : K → H.gramSpace,
      (∀ i k, (B * (C * jet) * W) i k = ⟪U i,V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ b*l) ∧ (∀ k, ‖V k‖ ≤ w*(l*(1-R*q)⁻¹)) := by
  intro d D y C J q l jet hsmall hB hW
  letI normedGroup : NormedAddCommGroup H.gramSpace := H.normedGroup
  letI innerSpace : InnerProductSpace ℂ H.gramSpace := H.innerSpace
  let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
  let Cr : Matrix (Fin m) (Fin m) ℂ :=
    fun i j => jetKernelOneStepJetPairing P.s0.val g.value ((ix i).1,y i) ((ix j).1,y j)
  let Nr := -((D * J * D).transpose * Cr)
  have hd (i : Fin m) : d i ≠ 0 := by
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr P.s0.property.ne')
  have hCr : Matrix.diagonal (fun i => (d i)⁻¹) * C * Matrix.diagonal (fun i => (d i)⁻¹) = Cr :=
    (uvPrincipalSectionMatrices_eq_rescaled P O ix).1
  have hJr : D * J.transpose * D = (D * J * D).transpose :=
    (uvPrincipalSectionMatrices_eq_rescaled P O ix).2
  let jetR : Matrix (Fin m) (Fin m) ℂ := ∑ k ∈ Finset.range (n+1), v^k • Nr^k
  have hm : B * (C * jet) * W = (B * D) * (Cr * jetR) * (D * W) := by
    simp only [jet, jetR, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    apply Finset.sum_congr rfl
    intro k _
    have he := uvPrincipalSectionPower_eq_rescaled d hd B C J.transpose W k
    dsimp only at he
    rw [hCr, hJr] at he
    rw [he]
  rw [hm]
  obtain ⟨hgram, hu, hv'⟩ := jetKernelOneStep_concrete_gram P.s0.val Cg P.s0.property
    g.value H.left H.right H.gram H.left_bound H.right_bound
  let f (i : Fin m) := ((ix i).1,y i)
  let u i := jetKernelOneStepRescaledVector P.s0.val (fun p : JetLeg × Pt => p.1.2.order) H.left (f i)
  let right i := jetKernelOneStepRescaledVector P.s0.val (fun p : JetLeg × Pt => p.1.2.order) H.right (f i)
  have hN : ∀ j, ∑ i, firstIntegrationSpatialWeight a (y i-y j) * ‖Nr i j‖ ≤ q :=
    (uvPrincipalSectionInsertion_weightedMass_of_control P O H ha h ix).2
  have hq : 0 ≤ q := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) H.line_pos.le) (norm_nonneg _)
  exact uvPrincipalSectionJet_gram_of_columnMass (B * D) Cr Nr (D * W) u right
    (fun i j => hgram (f i) (f j)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hq hR hsmall
    (fun i => hu (f i)) (fun i => hv' (f i))
    (principalUnweightedRowMass_le_of_weighted x y (B * D) ha hB)
    (principalUnweightedColumnMass_le_of_weighted y y Nr ha hN)
    (principalUnweightedColumnMass_le_of_weighted y z (D * W) ha hW) v hv n

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
