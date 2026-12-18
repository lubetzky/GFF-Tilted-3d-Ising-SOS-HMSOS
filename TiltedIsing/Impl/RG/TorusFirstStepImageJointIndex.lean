-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedMinor
public import TiltedIsing.Impl.RG.TorusFirstStepImageExternalLines
import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import Mathlib.Tactic

/-! # A common signed index for lifted lines and a marked closing line -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators Classical

/-- The principal determinant has no marked closing line. A nonprincipal
term records the row, column and period of one marked entry. The other
entries stay in the cofactor from the marked Gram identity (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
abbrev TorusFirstStepMinorImageIndex (Γ : AddSubgroup HexCoord) (q : ℕ) :=
  Unit ⊕ ((Fin q × Fin q) × Γ)

/-- The closing discrepancy after choosing positions along the tree.
The principal term uses the difference of the two lifted positions.
A marked line adds its period to that displacement. -/
@[expose] def torusFirstStepMinorClosing {Γ : AddSubgroup HexCoord} {q : ℕ} :
    TorusFirstStepMinorImageIndex Γ q → HexCoord
  | .inl _ => 0
  | .inr p => p.2.val

/-- A path from one lifted endpoint to the other has exactly the stated
closing discrepancy when the return line uses a translated displacement. -/
theorem torusFirstStep_minorClosing_eq_of_path
    {Γ : AddSubgroup HexCoord} {q : ℕ} (i : TorusFirstStepMinorImageIndex Γ q)
    (x z path : HexCoord) (hpath : path = z - x) :
    (x - z + torusFirstStepMinorClosing i) + path = torusFirstStepMinorClosing i := by
  rw [hpath]
  abel

/-- Assemble a principal residual and a family of signed marked entries
into a common sum with quotient and planar closing constraints. -/
theorem torusFirstStep_minorClosing_hasSum_of_markedRows {Γ : AddSubgroup HexCoord} {q : ℕ}
    (principal torus : ℂ) (mark : Fin q → Fin q → Γ → ℂ)
    (weight : Fin q → Fin q → Γ → ℝ) (B : ℝ)
    (hw : ∀ i j γ, 1 ≤ weight i j γ)
    (hzero : ∀ i j, mark i j 0 = 0)
    (hdet : torus = principal + ∑ j, ∑ i, ∑' γ, mark i j γ)
    (hs : ∀ i j, Summable (fun γ => weight i j γ * ‖mark i j γ‖))
    (hb : (∑ j, ∑ i, ∑' γ, weight i j γ * ‖mark i j γ‖) ≤ B) :
    let signed : TorusFirstStepMinorImageIndex Γ q → ℂ :=
      Sum.elim (fun _ => principal) (fun p => mark p.1.1 p.1.2 p.2)
    let mass : TorusFirstStepMinorImageIndex Γ q → ℝ :=
      Sum.elim (fun _ => ‖principal‖) (fun p => weight p.1.1 p.1.2 p.2 * ‖mark p.1.1 p.1.2 p.2‖)
    HasSum (fun i => if (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0
      then signed i else 0) torus ∧
    HasSum (fun i => if torusFirstStepMinorClosing i = 0 then signed i else 0) principal ∧
    Summable mass ∧ (∑' i, mass i) ≤ ‖principal‖ + B := by
  intro signed mass
  let g (p : (Fin q × Fin q) × Γ) := mark p.1.1 p.1.2 p.2
  let m (p : (Fin q × Fin q) × Γ) := weight p.1.1 p.1.2 p.2 * ‖g p‖
  have hm p : 0 ≤ m p := mul_nonneg (zero_le_one.trans (hw p.1.1 p.1.2 p.2)) (norm_nonneg _)
  have hms : Summable m := (summable_prod_of_nonneg hm).2
    ⟨fun p => hs p.1 p.2, Summable.of_finite⟩
  have hg (p : Fin q × Fin q) : Summable (fun z => ‖g (p, z)‖) :=
    (hs p.1 p.2).of_nonneg_of_le (fun _ => norm_nonneg _) fun z =>
      le_mul_of_one_le_left (norm_nonneg _) (hw p.1 p.2 z)
  have hgs : Summable (fun p => ‖g p‖) :=
    (summable_prod_of_nonneg (fun p => norm_nonneg (g p))).2 ⟨hg, Summable.of_finite⟩
  have htg : (∑' p, g p) = ∑ j, ∑ i, ∑' z, mark i j z := by
    rw [hgs.of_norm.tsum_prod' (fun p => (hg p).of_norm), tsum_fintype, Fintype.sum_prod_type,
      Finset.sum_comm]
  have htm : (∑' p, m p) = ∑ j, ∑ i, ∑' z, weight i j z * ‖mark i j z‖ := by
    rw [hms.tsum_prod' (fun p => hs p.1 p.2), tsum_fintype, Fintype.sum_prod_type,
      Finset.sum_comm]
  have hprincipal : HasSum (fun _ : Unit => principal) principal := by
    simpa only [Fintype.sum_unique] using hasSum_fintype (fun _ : Unit => principal)
  have htor : HasSum signed torus := by
    rw [hdet, ← htg]
    exact hprincipal.sum hgs.of_norm.hasSum
  have hpl (i : TorusFirstStepMinorImageIndex Γ q) :
      (if torusFirstStepMinorClosing i = 0 then signed i else 0) =
        Sum.elim (fun _ : Unit => principal) (fun _ => 0) i := by
    rcases i with u | ⟨⟨i,j⟩,γ⟩
    · simp [torusFirstStepMinorClosing, signed]
    · by_cases h : γ = 0
      · subst γ
        simp [torusFirstStepMinorClosing, signed, hzero]
      · have h' : (γ : HexCoord) ≠ 0 := fun hz => h (Subtype.ext hz)
        simp [torusFirstStepMinorClosing, h']
  have hprincipalMass : HasSum (fun _ : Unit => ‖principal‖) ‖principal‖ := by
    simpa only [Fintype.sum_unique] using hasSum_fintype (fun _ : Unit => ‖principal‖)
  have hmass : HasSum mass (‖principal‖ + ∑' p, m p) := hprincipalMass.sum hms.hasSum
  refine ⟨?_, ?_, hmass.summable, hmass.tsum_eq.le.trans ?_⟩
  · convert htor using 1
    funext i
    rcases i with u | ⟨ij,γ⟩
    · simp [torusFirstStepMinorClosing]
    · have hz : (torusFirstStepMinorClosing (.inr (ij, γ)) : HexCoord ⧸ Γ) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 γ.property
      exact ite_eq_left hz
  · simp_rw [hpl]
    have hz : HasSum (fun _ : (Fin q × Fin q) × Γ => (0 : ℂ)) 0 := hasSum_zero
    have hf : HasSum (Sum.elim (fun _ : Unit => principal)
        (fun _ : (Fin q × Fin q) × Γ => 0)) (principal + 0) := hprincipal.sum hz
    rwa [add_zero] at hf
  · rw [htm]
    exact add_le_add_right hb _

/-- Reindex the actual fast-grid residual minor so that quotient closing
recovers its determinant, and planar closing recovers the signed planar
minor. All nonprincipal contributions keep their signed cofactor. The
absolute mass pays the planar determinant plus the weighted marked row
budget, before imposing either closing constraint. -/
theorem torusFirstStep_fastGridMinor_commonImage (D : TorusFirstStepCutoff) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
    ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (q : ℕ)
      (x z : Fin (q + 1) → HexCoord),
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let f := firstIntegrationFastKernel D.cutoff
    let M := Matrix.of (fun i j => f (x j - z i))
    let M' := Matrix.of (fun i j => torusFirstStepFastGridCovariance D.cutoff Γ τ (x j) (z i))
    let weight : TorusFirstStepMinorImageIndex Γ (q + 1) → ℝ
      | .inl _ => 1
      | .inr ⟨(i, j), γ⟩ => firstIntegrationSpatialWeight a (x j - z i + γ.val)
    let signed : TorusFirstStepMinorImageIndex Γ (q + 1) → ℂ
      | .inl _ => M.det
      | .inr ⟨(i, j), γ⟩ => torusFirstStepIntegratedCofactor M M' i j *
          (if γ = 0 then 0 else τ γ.val * f (x j - z i + γ.val))
    let mass := fun i => weight i * ‖signed i‖
    HasSum (fun i => if (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0
      then signed i else 0) M'.det ∧
    HasSum (fun i => if torusFirstStepMinorClosing i = 0 then signed i else 0) M.det ∧
    Summable mass ∧
    (∑' i, mass i) ≤ ‖M.det‖ +
      R ^ (2 * q) * ((q : ℝ) + 1) ^ 2 * firstStepPlanarWeightedNorm a f := by
  classical
  obtain ⟨a, R, ha, hR, hsplit⟩ := torusFirstStep_fastGridMinor_weightedImageSplit D
  refine ⟨a, R, ha, hR, ?_⟩
  intro T y q x z Γ τ f M M' weight signed mass
  obtain ⟨hdet, hmass, hbound⟩ := hsplit T y q x z
  let mark (i j : Fin (q + 1)) (γ : Γ) := torusFirstStepIntegratedCofactor M M' i j *
    (if γ = 0 then 0 else τ γ.val * f (x j - z i + γ.val))
  let w (i j : Fin (q + 1)) (γ : Γ) := firstIntegrationSpatialWeight a (x j - z i + γ.val)
  have H := torusFirstStep_minorClosing_hasSum_of_markedRows M.det M'.det mark w
    (R ^ (2 * q) * ((q : ℝ) + 1) ^ 2 * firstStepPlanarWeightedNorm a f)
    (fun i j γ => Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
    (fun i j => by simp [mark]) hdet hmass hbound
  have hsign : signed = Sum.elim (fun _ => M.det) (fun p => mark p.1.1 p.1.2 p.2) := by
    funext i
    rcases i with u | ⟨⟨i, j⟩, γ⟩ <;> rfl
  have hmass' : mass = Sum.elim (fun _ => ‖M.det‖)
      (fun p => w p.1.1 p.1.2 p.2 * ‖mark p.1.1 p.1.2 p.2‖) := by
    funext i
    rcases i with u | ⟨⟨i, j⟩, γ⟩
    · simp [mass, weight, signed]
    · rfl
  rw [hsign, hmass']
  exact H

/-- One image datum retains the individual lifted contraction and external
lines, and the image of the marked residual entry. The Gaussian Wick
sign, contraction sign, and signed exterior extraction can be multiplied
into a common prefactor. -/
abbrev TorusFirstStepTreeImageIndex (Γ : AddSubgroup HexCoord) (r d q : ℕ) :=
  (Fin r → Γ) × (Fin d → Γ) × TorusFirstStepMinorImageIndex Γ q

/-- On the joint tree and external lift index each ordered external field
keeps the actual Fourier kernel and its colour-dependent phase. Any
exterior-ordering sign belongs to the single common prefactor. -/
theorem torusFirstStep_externalLines_weightedImage_hasSum (D : TorusFirstStepCutoff) :
    ∃ a : ℝ, 0 < a ∧ ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (d : ℕ)
      (label : Fin d → Fin 2) (x z : Fin d → HexCoord) (sign : ℂ),
    let Γ := torusFirstStepModePeriodLattice T
    let R := torusFirstStepModeCoordinates
    let τ := torusFirstStepOrientationCharacter y
    let f i := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
      (2 * D.cutoff.d.1) (label i)
    let pos (i : Fin d) (γ : Γ) := R (x i - z i) + γ.val
    let line (i : Fin d) (γ : Γ) :=
      ((τ (R (x i)))⁻¹ * τ (R (z i))) * (τ⁻¹ γ.val * f i (pos i γ))
    let signed (p : Fin d → Γ) := sign * ∏ i, line i (p i)
    let mass (p : Fin d → Γ) :=
      (∏ i, firstIntegrationSpatialWeight a (pos i (p i))) * ‖signed p‖
    HasSum signed (sign * ∏ i, torusFirstStepActualExternalQuotientValue (T := T) D y
      (label i) (↑(R (x i - z i)) : HexCoord ⧸ Γ)) ∧
    Summable mass ∧ (∑' p, mass p) ≤ ‖sign‖ * ∏ i, firstStepPlanarWeightedNorm a (f i) := by
  obtain ⟨a, ha, hlines⟩ := torusFirstStep_externalPair_weightedImage_hasSum D
  refine ⟨a, ha, ?_⟩
  intro T y d label x z sign Γ R τ f pos line signed mass
  have hl i := hlines T y (label i) (x i) (z i)
  let row (i : Fin d) (γ : Γ) := firstIntegrationSpatialWeight a (pos i γ) * ‖line i γ‖
  have hrow (i : Fin d) (γ : Γ) : 0 ≤ row i γ :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hs (i : Fin d) : Summable (fun γ => ‖line i γ‖) :=
    (hl i).2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun γ =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  have hsign := (jetWick_split_product_hasSum line _ hs (fun i => (hl i).1)).mul_left sign
  have hp := jetKernelOneStep_fintype_product_rows row
    (fun i => firstStepPlanarWeightedNorm a (f i)) hrow
    (fun i => (hl i).2.1) (fun i => (hl i).2.2)
  have hm : mass = fun p => ‖sign‖ * ∏ i, row i (p i) := by
    funext p
    simp only [mass, signed, row, norm_mul, norm_prod, Finset.prod_mul_distrib]
    ring
  refine ⟨hsign, ?_, ?_⟩
  · rw [hm]
    exact hp.1.mul_left _
  · rw [hm, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hp.2 (norm_nonneg _)

end TiltedIsing.Impl.RG
