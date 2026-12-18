-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPhysicalInsertion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNeumannChains
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalInsertionMass
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # The principal receiving reciprocal in normalized jet coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Matrix Transfer

/-- The reciprocal acts on the normalized test by conjugation with the
same diagonal in both colour orientations. At a zero jet the exterior
diagonal is one, as required at a principal receiving column. -/
theorem uvPrincipalReceivingPower_mulVec_eq_rescaled
    {m : ℕ} (d : Fin m → ℂ) (hd : ∀ i, d i ≠ 0)
    (C J : Matrix (Fin m) (Fin m) ℂ) (black : Bool) (v : Fin m → ℂ)
    (k : ℕ) (i : Fin m) (hi : d i = 1) :
    let D := Matrix.diagonal d
    let D' := Matrix.diagonal (fun l => (d l)⁻¹)
    let K := physicalT3NeumannInsertion C J black
    let K' := physicalT3NeumannInsertion (D' * C * D') (D * J * D) black
    ((K ^ k) *ᵥ v) i = ((K' ^ k) *ᵥ (D' *ᵥ v)) i := by
  intro D D' K K'
  have hDD : D * D' = 1 := by
    simp only [D, D', diagonal_mul_diagonal, mul_inv_cancel₀ (hd _), diagonal_one]
  have hD'D : D' * D = 1 := by
    simp only [D, D', diagonal_mul_diagonal, inv_mul_cancel₀ (hd _), diagonal_one]
  have hK : K' = D' * K * D := by
    cases black <;>
      simp only [K', K, physicalT3NeumannInsertion, Bool.false_eq_true, ite_false, ite_true,
        transpose_mul, D, D', diagonal_transpose, mul_neg, neg_mul, Matrix.mul_assoc] <;>
      rw [← Matrix.mul_assoc (Matrix.diagonal (fun l => (d l)⁻¹)) (Matrix.diagonal d),
        show Matrix.diagonal (fun l => (d l)⁻¹) * Matrix.diagonal d = 1 from hD'D, one_mul]
  have hp (n : ℕ) : K'^n = D' * K^n * D := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, hD'D]
    | succ n ih =>
      rw [pow_succ, ih, hK, pow_succ]
      calc
        _ = D' * (K^n * ((D * D') * (K * D))) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hDD, one_mul]; simp only [Matrix.mul_assoc]
  rw [hp, mulVec_mulVec]
  have he : (D' * K^k * D) * D' = D' * K^k := by
    rw [Matrix.mul_assoc, hDD, mul_one]
  rw [he, ← mulVec_mulVec]
  simp only [D', Matrix.mulVec_diagonal, hi, inv_one, one_mul]

/-- Both physical reciprocal orientations have the same weighted row
reserve after jet normalization. The black orientation uses the other
ordering of the onsite compensator and the shell covariance. -/
theorem uvPrincipalReceivingInsertion_rowMass_of_control
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P.s0.val Ci Cg)
    (ha : 0 ≤ a) (h : 2*a ≤ κ*Real.sqrt P.s0.val)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) (black : Bool) :
    let z i := (ix i).2.val
    let d (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
    let D := Matrix.diagonal d
    let D' := Matrix.diagonal (fun i => (d i)⁻¹)
    let C := D' * vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix * D'
    let J := D * vacuumPlanarSpatial_windowCompensator P V ix * D
    let K := physicalT3NeumannInsertion C J black
    ∀ i, ∑ j, firstIntegrationSpatialWeight a (z i-z j) * ‖K i j‖ ≤
      6 * Fintype.card JetLeg * Ci * ‖P.y‖ := by
  intro z d D D' C J K i
  let c := (Fintype.card JetLeg : ℝ) * (Ci / P.s0.val)
  let q := 6 * P.s0.val * ‖P.y‖
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (div_nonneg H.line_pos.le P.s0.property.le)
  have hq : 0 ≤ q := mul_nonneg (mul_nonneg (by norm_num) P.s0.property.le) (norm_nonneg _)
  obtain ⟨hJr, hJc, hJs⟩ := uvPrincipalWindowCompensator_rescaled_mass P V ix
  obtain ⟨hCr, hCc⟩ := uvPrincipalSectionShell_mass_le_of_control O H ha h ix
  have hCeq : C = fun i j => jetKernelOneStepJetPairing P.s0.val
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
      ((ix i).1, z i) ((ix j).1, z j) := (uvPrincipalSectionMatrices_eq_rescaled P O ix).1
  have hCr' (i : Fin m) :
      (∑ j, firstIntegrationSpatialWeight a (z i-z j) * ‖C i j‖) ≤ c :=
    hCeq.symm ▸ hCr i
  have hCc' (j : Fin m) :
      (∑ i, firstIntegrationSpatialWeight a (z i-z j) * ‖C i j‖) ≤ c :=
    hCeq.symm ▸ hCc j
  have hsym (i j : Fin m) : firstIntegrationSpatialWeight a (z i-z j) =
      firstIntegrationSpatialWeight a (z j-z i) := by
    rw [← neg_sub (z i), firstIntegrationSpatialWeight_neg]
  have hsite (i j : Fin m) (hne : J i j ≠ 0) : z i = z j :=
    congrArg Subtype.val (hJs i j hne)
  have hqc : q*c = 6 * Fintype.card JetLeg * Ci * ‖P.y‖ := by
    dsimp only [q,c]
    field_simp [P.s0.property.ne']
  rw [← hqc]
  cases black
  · have hb := (uvPrincipalInsertion_weightedMass_le_of_onsite z J C hq hc hJr hJc hsite hCr' hCc').2 i
    change (∑ j, firstIntegrationSpatialWeight a (z j-z i) * ‖(-(J.transpose * C)) j i‖) ≤ q*c at hb
    have he (j : Fin m) : K i j = (-(J.transpose * C)) j i := rfl
    simpa only [he, hsym i] using hb
  · have ht (i j : Fin m) (hne : J.transpose i j ≠ 0) : z i = z j :=
      (hsite j i hne).symm
    have hr (i : Fin m) :
        (∑ j, firstIntegrationSpatialWeight a (z i-z j) * ‖C.transpose i j‖) ≤ c := by
      simpa only [Matrix.transpose_apply, hsym i] using hCc' i
    have hl (j : Fin m) :
        (∑ i, firstIntegrationSpatialWeight a (z i-z j) * ‖C.transpose i j‖) ≤ c := by
      simpa only [Matrix.transpose_apply, hsym j] using hCr' j
    have hb := (uvPrincipalInsertion_weightedMass_le_of_onsite z J.transpose C.transpose
      hq hc hJc hJr ht hr hl).2 i
    have he (j : Fin m) : K i j = (-(J.transpose.transpose * C.transpose)) j i := by
      have heq : (-(J.transpose.transpose * C.transpose)).transpose = -(C * J.transpose) := by
        simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose]
      exact congrArg (fun A : Matrix (Fin m) (Fin m) ℂ => A i j) heq.symm
    change (∑ j, firstIntegrationSpatialWeight a (z j-z i) *
      ‖(-(J.transpose.transpose * C.transpose)) j i‖) ≤ q*c at hb
    simpa only [he, hsym i] using hb

/-- A uniform row reserve pays a normalized test at each order, even
when the section contains repeated positions at different jet labels. -/
theorem uvPrincipalReceivingPower_norm_le_of_rowMass
    {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ)
    {q B : ℝ} (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hK : ∀ i, (∑ j, ‖K i j‖) ≤ q) (hv : ∀ i, ‖v i‖ ≤ B)
    (n : ℕ) (i : Fin m) : ‖((K ^ n) *ᵥ v) i‖ ≤ B * q^n := by
  induction n generalizing i with
  | zero => simpa only [pow_zero, Matrix.one_mulVec, mul_one] using hv i
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    calc
      _ ≤ ∑ j, ‖K i j * ((K^n) *ᵥ v) j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖K i j‖ * (B*q^n) := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _)
      _ ≤ q * (B*q^n) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hK i) (mul_nonneg hB (pow_nonneg hq _))
      _ = _ := by rw [pow_succ]; ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

