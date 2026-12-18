-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSpatial
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickHistory

import Mathlib.Tactic

/-! # Relative line and cofactor masses for centered sine matrices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

/-- One normalized covariance on the original complete labels. The
denominator extracts the engineering factors of the two contracted
jet slots, including the gain of each sine displacement. -/
@[expose] noncomputable def sineMarkUnitMatrix {q : ℕ}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (s cΓ R : ℝ)
    (a b : Fin q → Option (Fin 2)) (x y : Fin q → JetLeg × Pt) :
    Matrix (Fin q) (Fin q) ℂ := fun i j =>
  let u := Real.sqrt (cΓ * s) * ((a i).elim 1 (fun _ => R) * s ^ (x i).1.2.order)
  let v := Real.sqrt (cΓ * s) * ((b j).elim 1 (fun _ => R) * s ^ (y j).1.2.order)
  sineWickCovariance g (a i) (b j) (x i) (y j) / ((u * v : ℝ) : ℂ)

/-- The dimensionless centered full covariance retains a Gram
realization. Forest interpolation will be applied to this matrix
only after the two signed displacements on each entry. -/
theorem sineMarkUnitMatrix_gram
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hS : S.HasDisplacementBound R) (hR : 0 < R)
    {q : ℕ} (a b : Fin q → Option (Fin 2)) (x y : Fin q → JetLeg × Pt) :
    letI gramNorm := S.normedGroup
    letI gramInner := S.innerSpace
    ∃ U V : Fin q → S.gramSpace,
      (∀ i, ‖U i‖ ≤ 1) ∧ (∀ j, ‖V j‖ ≤ 1) ∧
      ∀ i j, sineMarkUnitMatrix g.value s cΓ R a b x y i j = ⟪U i, V j⟫_ℂ := by
  letI gramNorm := S.normedGroup
  letI gramInner := S.innerSpace
  let f (a : Option (Fin 2)) (l : JetLeg) :=
    Real.sqrt (cΓ * s) * (a.elim 1 (fun _ => R) * s ^ l.2.order)
  let shift (U : JetLeg × Pt → S.gramSpace) (a : Option (Fin 2)) (x : JetLeg × Pt) :=
    a.elim (U x) (fun e => sineCentral e (fun y => U (x.1, y)) x.2)
  have hf (a : Option (Fin 2)) (l : JetLeg) : 0 < f a l :=
    mul_pos (Real.sqrt_pos.2 (mul_pos S.gram_pos S.scale_pos))
      (mul_pos (by cases a <;> simp [hR]) (pow_pos S.scale_pos _))
  have hshift (U : JetLeg × Pt → S.gramSpace)
      (hU : ∀ z, ‖U z‖ ≤ Real.sqrt (cΓ * s) * s ^ z.1.2.order)
      (hd : ∀ l x y, ‖U (l, x) - U (l, y)‖ ≤ R * ‖jetShellSite x - jetShellSite y‖ * ‖U (l, y)‖)
      (a : Option (Fin 2)) (x : JetLeg × Pt) :
      ‖shift U a x‖ ≤ f a x.1 := by
    cases a with
    | none => simpa only [shift, f, Option.elim_none, one_mul] using hU x
    | some e =>
      exact (norm_sineCentral_le_of_displacement (fun y => U (x.1, y)) e x.2 (hd x.1)).trans
        (by simpa only [f, Option.elim_some, mul_left_comm] using mul_le_mul_of_nonneg_left (hU x) hR.le)
  let scale (U : JetLeg × Pt → S.gramSpace) (a : Option (Fin 2)) (x : JetLeg × Pt) :=
    (((f a x.1)⁻¹ : ℝ) : ℂ) • shift U a x
  have hunit (U : JetLeg × Pt → S.gramSpace)
      (hU : ∀ z, ‖U z‖ ≤ Real.sqrt (cΓ * s) * s ^ z.1.2.order)
      (hd : ∀ l x y, ‖U (l, x) - U (l, y)‖ ≤ R * ‖jetShellSite x - jetShellSite y‖ * ‖U (l, y)‖)
      (a : Option (Fin 2)) (x : JetLeg × Pt) : ‖scale U a x‖ ≤ 1 := by
    dsimp only [scale]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hf _ _).le)]
    exact (mul_le_mul_of_nonneg_left (hshift U hU hd a x) (inv_nonneg.mpr (hf _ _).le)).trans_eq
      (inv_mul_cancel₀ (hf _ _).ne')
  refine ⟨fun i => scale S.left (a i) (x i), fun j => scale S.right (b j) (y j),
    fun i => hunit S.left S.left_bound hS.1 _ _, fun j => hunit S.right S.right_bound hS.2 _ _, ?_⟩
  intro i j
  have he : sineWickCovariance g.value (a i) (b j) (x i) (y j) =
      ⟪shift S.left (a i) (x i), shift S.right (b j) (y j)⟫_ℂ := by
    unfold sineWickCovariance shift
    simp_rw [S.gram]
    exact sineWickPairing_eq_inner (a i) (b j) (fun z => S.left ((x i).1, z))
      (fun z => S.right ((y j).1, z)) (x i).2 (y j).2
  change sineWickCovariance g.value (a i) (b j) (x i) (y j) /
    ((f (a i) (x i).1 * f (b j) (y j).1 : ℝ) : ℂ) =
      ⟪scale S.left (a i) (x i), scale S.right (b j) (y j)⟫_ℂ
  rw [he]
  simp only [scale, inner_smul_left, inner_smul_right]
  rw [Complex.conj_ofReal]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Rescaling the squared Gram constant of the differentiated
covariance removes precisely its relative activity from the
normalized matrix. -/
theorem sineMarkUnitMatrix_relative {q : ℕ}
    (dg : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) {s cΓ : ℝ} (R : ℝ)
    {η : ℝ} (hη : 0 < η)
    (a b : Fin q → Option (Fin 2)) (x y : Fin q → JetLeg × Pt) :
    sineMarkUnitMatrix dg s cΓ R a b x y =
      (η : ℂ) • sineMarkUnitMatrix dg s (η * cΓ) R a b x y := by
  ext i j
  have he : Real.sqrt (η * cΓ * s) = Real.sqrt η * Real.sqrt (cΓ * s) := by
    rw [mul_assoc, Real.sqrt_mul hη.le]
  have hsη : Real.sqrt η * Real.sqrt η = η :=
    Real.mul_self_sqrt hη.le
  have hd (u v : ℝ) :
      Real.sqrt (η * cΓ * s) * u * (Real.sqrt (η * cΓ * s) * v) =
        η * (Real.sqrt (cΓ * s) * u * (Real.sqrt (cΓ * s) * v)) := by
    rw [he]
    calc
      _ = (Real.sqrt η * Real.sqrt η) *
        (Real.sqrt (cΓ * s) * u * (Real.sqrt (cΓ * s) * v)) := by ring
      _ = _ := by rw [hsη]
  have hη' : (η : ℂ) ≠ 0 := mod_cast hη.ne'
  have heval (w z : ℂ) : (η : ℂ) * (w / ((η : ℂ) * z)) = w / z := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      _ = ((η : ℂ) * (η : ℂ)⁻¹) * (w * z⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hη', one_mul]
  simp only [sineMarkUnitMatrix, Matrix.smul_apply, smul_eq_mul, hd, Complex.ofReal_mul, heval]

/-- Integrated positive mass of the actual normalized sine line and
cofactor marks at one complete label and compatible history. The
ordinary and relative marked covariances use the same spatial envelope
pointwise, with the original degree reserve paying the mark choices. -/
theorem wickHistory_sineNormalizedMarks_integral_le {p : Fin 2 → ℝ × ℝ}
    {g dg : JetKernelOneStepPairingData p} {κ s c₁ cΓ R η : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ s (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound R) (hT : T.HasDisplacementBound R)
    (hR : 0 < R) (hη : 0 < η)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (a b : Fin q → Option (Fin 2)) (x y : Fin q → JetLeg × Pt)
    (N : ℕ) (hN : q ≤ N) :
    let C := sineMarkUnitMatrix g.value s cΓ R a b x y
    let C₁ := sineMarkUnitMatrix dg.value s (η * cΓ) R a b x y
    let dC := sineMarkUnitMatrix dg.value s cΓ R a b x y
    let E : Matrix (Fin q) (Fin q) ℂ := fun i j => ((‖C i j‖ + ‖C₁ i j‖ : ℝ) : ℂ)
    (∫⁻ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      ENNReal.ofReal ((4 / 5 : ℝ) ^ N *
        jetWickHistoryAbsoluteMarks h.1.val d.blackVertex d.whiteVertex C dC t h.2.val)) ≤
          ENNReal.ofReal (250 * η * ‖contractionCovarianceProduct E h.2.val‖) := by
  intro C C₁ dC E
  letI baseNorm := S.normedGroup
  letI baseGram := S.innerSpace
  letI directionNorm := T.normedGroup
  letI directionGram := T.innerSpace
  obtain ⟨U, V, hU, hV, hC⟩ := sineMarkUnitMatrix_gram S hS hR a b x y
  obtain ⟨U₁, V₁, hU₁, hV₁, hC₁⟩ := sineMarkUnitMatrix_gram T hT hR a b x y
  have hrel : dC = (η : ℂ) • C₁ := sineMarkUnitMatrix_relative dg.value R hη a b x y
  have hunit i j : ‖C₁ i j‖ ≤ 1 := by
    rw [show C₁ i j = ⟪U₁ i, V₁ j⟫_ℂ from hC₁ i j]
    exact (norm_inner_le_norm _ _).trans (by
      simpa only [one_mul] using mul_le_mul (hU₁ i) (hV₁ j) (norm_nonneg _) zero_le_one)
  have hEnorm i j : ‖E i j‖ = ‖C i j‖ + ‖C₁ i j‖ := by
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))
  have hdnorm i j : ‖dC i j‖ = η * ‖C₁ i j‖ := by
    rw [hrel, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
  exact jetWickHistoryAbsoluteMarks_integral_le h.1.val d.blackVertex d.whiteVertex C dC E h.2.val
    U V η hη.le hC hU hV (fun i j => by rw [hEnorm]; exact le_add_of_nonneg_right (norm_nonneg _))
    (fun i j => by
      rw [hEnorm, hdnorm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hη.le)
    (fun i j => by
      rw [hdnorm]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hunit i j) hη.le) hN

/-- The ordinary and relative unit matrices give a common centered
line envelope with weighted mass twice the ordinary line budget. -/
theorem sineMarkUnitMatrix_commonLine_mass {q : ℕ}
    (g dg : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) {κ s c₁ cΓ η R : ℝ}
    (hs : 0 < s) (hΓ : 0 < cΓ) (hη : 0 < η) (hR : 0 < R)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg) (i j : Fin q) :
    let f := (a i).elim 1 (fun _ => R) * s ^ (l i).2.order
    let f' := (b j).elim 1 (fun _ => R) * s ^ (m j).2.order
    let G (p : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (x : Pt) :=
      ‖sineWickCovariance p (a i) (b j) (l i, x) (m j, 0)‖ * jetKernelOneStepLineWeight κ s x
    Summable (G g) → (∑' x, G g x) ≤ (c₁ / s) * f * f' →
    Summable (G dg) → (∑' x, G dg x) ≤ ((η * c₁) / s) * f * f' →
    let E (x : Pt) :=
      (‖sineMarkUnitMatrix g s cΓ R a b (fun k => (l k, x)) (fun k => (m k, 0)) i j‖ +
        ‖sineMarkUnitMatrix dg s (η * cΓ) R a b (fun k => (l k, x)) (fun k => (m k, 0)) i j‖) *
        jetKernelOneStepLineWeight κ s x
    Summable E ∧ (∑' x, E x) ≤ 2 * (c₁ / cΓ) / s ^ 2 := by
  intro f f' G hG hsum hdG hdsum E
  have hf : 0 < f := mul_pos (by cases a i <;> simp [hR]) (pow_pos hs _)
  have hf' : 0 < f' := mul_pos (by cases b j <;> simp [hR]) (pow_pos hs _)
  have hunit (cΓ' : ℝ) (hΓ' : 0 < cΓ')
      (c₁' : ℝ) (p : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
      (hG : Summable (G p)) (hGsum : (∑' x, G p x) ≤ (c₁' / s) * f * f') :
      let F (x : Pt) :=
        ‖sineMarkUnitMatrix p s cΓ' R a b (fun k => (l k, x)) (fun k => (m k, 0)) i j‖ *
          jetKernelOneStepLineWeight κ s x
      Summable F ∧ (∑' x, F x) ≤ (c₁' / cΓ') / s ^ 2 := by
    intro F
    let c := cΓ' * s * f * f'
    have hc : 0 < c := by dsimp only [c]; positivity
    have hF (x : Pt) : F x = G p x / c := by
      have he : Real.sqrt (cΓ' * s) * f * (Real.sqrt (cΓ' * s) * f') = c := by
        calc
          _ = (Real.sqrt (cΓ' * s) * Real.sqrt (cΓ' * s)) * f * f' := by ring
          _ = _ := by rw [Real.mul_self_sqrt (mul_nonneg hΓ'.le hs.le)]
      change ‖sineWickCovariance p (a i) (b j) (l i, x) (m j, 0) /
        ((Real.sqrt (cΓ' * s) * f * (Real.sqrt (cΓ' * s) * f') : ℝ) : ℂ)‖ *
          jetKernelOneStepLineWeight κ s x = G p x / c
      rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
      unfold G
      simp only [div_eq_mul_inv]
      ring
    refine ⟨(hG.div_const c).congr (fun y => (hF y).symm), ?_⟩
    simp_rw [hF, tsum_div_const]
    refine (div_le_div_of_nonneg_right hGsum hc.le).trans_eq ?_
    dsimp only [c]
    field_simp [hΓ'.ne', hs.ne', hf.ne', hf'.ne']
  obtain ⟨hS, hS'⟩ := hunit cΓ hΓ c₁ g hG hsum
  obtain ⟨hT, hT'⟩ := hunit (η * cΓ) (mul_pos hη hΓ) (η * c₁) dg hdG hdsum
  dsimp only at hS hS' hT hT'
  change _ ∧ (∑' x, E x) ≤ _
  unfold E
  simp only [add_mul]
  refine ⟨hS.add hT, ?_⟩
  rw [hS.tsum_add hT]
  refine (add_le_add hS' hT').trans_eq ?_
  rw [mul_div_mul_left _ _ hη.ne']
  ring

end TiltedIsing.Impl.RG.Packet3
