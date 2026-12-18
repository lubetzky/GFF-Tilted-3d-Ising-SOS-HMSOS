-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMIAssembly
public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import Mathlib.Tactic

/-! # The comparison contract from MI-2 alone

The proof of `lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) at the first
integration splits the weighted finite-size estimate into the absolute bulk
bound (MI-1), the regular difference with the winding rate (MI-2, the
marked-Gram step the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) and the exceptional families charged with the
reserved size exponents (MI-3, the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). This file instantiates the
splits of `torusFirstStep_commonBBFImageIdentification_of_split` for the
actual rows:
* the physical bulk row is split on the joint carrier of output lifts and
  canonical input tuples by the common linear threshold `a · n`
  (`torusFirstStepImagePhysicalBulkRow_eq_regular_add_exceptional`);
* the gauged torus row is split on the source-free tuples by the same threshold
  (`torusFirstStepImageGaugedTorusRow_eq_regular_add_exceptional`);
and discharges MI-1 and MI-3 from the node estimates. The remaining hypothesis
of `torusFirstStep_commonBBFImageIdentification_of_MI2` is MI-2.
-/

public section
open scoped BigOperators Classical ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The value of the physical bulk row on the joint carrier of output lifts and
canonical input tuples: the colour-reversed row with the boundary characters
of the original colours (`torusFirstStepImagePhysicalBulkRow_eq_bulkRow_flip`). -/
@[expose] noncomputable def torusFirstStepImageBulkValue
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (p : (Fin (n + 1) → rgPeriodLattice T.basis) ×
      FirstTreeInputTupleIndex FirstTreeCanonicalInput) : ℂ :=
  let q' := torusFirstStepImageColourFlip q
  let x : Fin (n + 2) → HexCoord :=
    Fin.cons 0 (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q'.2, p.1))
  (∏ j, torusFirstStepImageTwist T y n q.1 j (p.1 j)) *
    torusFirstStepBulkOrderedTuple Q D L M sites (fun j => firstTreePlanarOccurrence (x j, q'.1 j)) p.2

/-- A joint bulk term is exceptional when one of its planar patterns has size
at least the common linear threshold `a · n`. -/
@[expose] def torusFirstStepImageBulkLarge (T : RGTorusShape) (a : ℝ) {n : ℕ}
    (p : (Fin (n + 1) → rgPeriodLattice T.basis) ×
      FirstTreeInputTupleIndex FirstTreeCanonicalInput) : Prop :=
  ∃ j, a * (T.scale : ℝ) ≤ (rgPlanarPatternSize (p.2.2 j).1 : ℝ)

/-- The regular part of the physical bulk row. -/
@[expose] noncomputable def torusFirstStepImageBulkRegular
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (a : ℝ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) : ℂ :=
  ∑' p, if torusFirstStepImageBulkLarge T a p then 0 else
    torusFirstStepImageBulkValue Q D L M sites T y n q p

/-- The exceptional part of the physical bulk row. -/
@[expose] noncomputable def torusFirstStepImageBulkExceptional
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (a : ℝ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) : ℂ :=
  ∑' p, if torusFirstStepImageBulkLarge T a p then
    torusFirstStepImageBulkValue Q D L M sites T y n q p else 0

/-- **The bulk weighted tuple mass.** The reserved size moment of the joint bulk
terms, summed over all ordered rows with the weight `(n + 2)!⁻¹` and over all
degrees, is bounded by the rooted planar budget
(`torusFirstStep_bulkImageTuple_degreeSizeMoment_of_rootedSupport` with unit
support weight; MI-1). -/
theorem torusFirstStepImageBulk_weightedTupleMass_le
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (c : ℝ) :
    (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
      ∑' p, ENNReal.ofReal (Real.exp (c * firstSourceTupleSize p.2) *
        ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖)) ≤
      ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then
        (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput, ENNReal.ofReal
          (1 * Real.exp (c * firstSourceTupleSize i) *
            ‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
              D.profile.toFun D.cutoff.d.val 1 sites i S‖)) else 0 := by
  let Γ := rgPeriodLattice T.basis
  have hdeg := torusFirstStep_bulkImageTuple_degreeSizeMoment_of_rootedSupport Q D L M sites Γ c
    (fun _ _ _ => 1) (fun _ _ _ _ => by simp) (fun _ => 1) (fun _ => zero_le_one)
  dsimp only at hdeg
  refine le_trans (le_of_eq ?_) hdeg
  refine tsum_congr fun n => ?_
  congr 1
  let flip : TorusFirstStepImageRow Γ n ≃ TorusFirstStepImageRow Γ n :=
    { toFun := torusFirstStepImageColourFlip
      invFun := torusFirstStepImageColourFlip
      left_inv := fun q => by simp [torusFirstStepImageColourFlip]
      right_inv := fun q => by simp [torusFirstStepImageColourFlip] }
  symm
  rw [← flip.tsum_eq]
  refine tsum_congr fun q => ?_
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun γ => tsum_congr fun i => ?_
  have hphase : ‖∏ j, torusFirstStepImageTwist T y n q.1 j (γ j)‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => torusFirstStepImageBoundaryCharacter_norm T y _ _
  unfold torusFirstStepImageBulkValue
  dsimp only
  rw [norm_mul, norm_mul, hphase]
  simp only [AddChar.one_apply, Finset.prod_const_one, norm_one, one_mul]
  rfl

private theorem anchoredTreeLength_nonneg_of_mem'
    {S : Finset FieldOccurrence} {root : FieldOccurrence} (hr : root ∈ S) :
    0 ≤ anchoredTreeLength S := by
  obtain ⟨T, _, hT, _⟩ := anchoredTreeLength_attains_minimum S ⟨root, hr⟩
  rw [hT, supportTreeCost]
  apply Finset.sum_nonneg
  intro e _
  induction e using Sym2.inductionOn with
  | hf x y => exact Real.sqrt_nonneg _

/-- **MI-1 glue: the uniform planar rooted budget.** The rooted planar budget
with the size reserve `12 η` is at most four times the finite-window marked
bound of the planar first step (`torusFirstStep_bulkGlobal_sizeMoment_of_windows`
with the spatial weight `e^{a·len}`, which is at least one). -/
theorem torusFirstStepImageBulk_rootedBudget_le_of_windows
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (sites : ℕ ≃ HexCoord) (a η : ℝ) (ha : 0 ≤ a) (δ : ℝ≥0∞)
    (hplanar : ∀ m (root : Fin (2*m)), (∑' i, ENNReal.ofReal (Real.exp (12*η*(firstSourceTupleSize i : ℝ))) *
      firstTreeMarkedPolynomialNorm
        (firstTreeCanonicalSourceSeriesTerm Q L M D.cutoff (fun _ => 1) D.profile.toFun
          D.cutoff.d.val 1 (firstTreeWindowSite sites m) i)
        (firstTreeWindowOutput sites m) a root) ≤ δ) :
    (∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then
        (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput, ENNReal.ofReal
          (1 * Real.exp ((12 * η) * firstSourceTupleSize i) *
            ‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
              D.profile.toFun D.cutoff.d.val 1 sites i S‖)) else 0) ≤ 4 * δ := by
  let reserve (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    ENNReal.ofReal (Real.exp (12*η*(firstSourceTupleSize i : ℝ)))
  let f (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :=
    ENNReal.ofReal (‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
      D.profile.toFun D.cutoff.d.val 1 sites i S‖ * Real.exp (a * anchoredTreeLength S))
  have hw (x : FieldOccurrence) : (∑' i, reserve i * ∑' S : Finset FieldOccurrence,
      if x ∈ S then f i S else 0) ≤ δ :=
    torusFirstStep_bulkGlobal_sizeMoment_of_windows Q L M D.cutoff (fun _ => 1) D.profile.toFun
      D.cutoff.d.val a η 1 sites δ x hplanar
  calc _ ≤ ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then
        (∑' i, reserve i * f i S) else 0 := by
        refine ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun α => ?_
        by_cases hS : (α, (0 : ℤ × ℤ)) ∈ S
        · rw [if_pos hS, if_pos hS]
          refine ENNReal.tsum_le_tsum fun i => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [one_mul, ← mul_assoc]
          exact le_mul_of_one_le_right (by positivity)
            (Real.one_le_exp (mul_nonneg ha (anchoredTreeLength_nonneg_of_mem' hS)))
        · rw [if_neg hS, if_neg hS]
    _ = ∑' α : Fin 4, ∑' i, reserve i * ∑' S : Finset FieldOccurrence,
        if (α, (0 : ℤ × ℤ)) ∈ S then f i S else 0 := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun α => ?_
        calc _ = ∑' S : Finset FieldOccurrence, ∑' i,
              if (α, (0 : ℤ × ℤ)) ∈ S then reserve i * f i S else 0 := by
              refine tsum_congr fun S => ?_
              by_cases hS : (α, (0 : ℤ × ℤ)) ∈ S
              · rw [if_pos hS]
                exact tsum_congr fun i => by rw [if_pos hS]
              · rw [if_neg hS]
                exact (ENNReal.tsum_eq_zero.mpr fun i => by rw [if_neg hS]).symm
          _ = _ := ENNReal.tsum_comm
          _ = _ := by
              refine tsum_congr fun i => ?_
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun S => ?_
              by_cases hS : (α, (0 : ℤ × ℤ)) ∈ S
              · rw [if_pos hS, if_pos hS]
              · rw [if_neg hS, if_neg hS, mul_zero]
    _ ≤ ∑' _ : Fin 4, δ := ENNReal.tsum_le_tsum fun α => hw (α, 0)
    _ = 4 * δ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- A finite weighted tuple mass makes the reserved series of every row
converge. -/
theorem torusFirstStepImageBulkValue_summable
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (c : ℝ) (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (hZ : (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ *
      ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
        ∑' p, ENNReal.ofReal (Real.exp (c * firstSourceTupleSize p.2) *
          ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖)) ≤ δ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    Summable (fun p => Real.exp (c * firstSourceTupleSize p.2) *
      ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖) := by
  have h1 := (ENNReal.le_tsum (f := fun n => ((n + 2).factorial : ℝ≥0∞)⁻¹ *
      ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
        ∑' p, ENNReal.ofReal (Real.exp (c * firstSourceTupleSize p.2) *
          ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖)) n).trans hZ
  have h2 := ENNReal.le_tsum (f := fun q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n =>
    ∑' p, ENNReal.ofReal (Real.exp (c * firstSourceTupleSize p.2) *
          ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖)) q
  have hk : ((n + 2).factorial : ℝ≥0∞) ≠ 0 := by positivity
  have hk' : ((n + 2).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (torusFirstStep_summable_of_ofReal_le (fun _ => by positivity)
    (ENNReal.mul_ne_top hk' hδ) (h2.trans ?_)).1
  calc _ = ((n + 2).factorial : ℝ≥0∞) * (((n + 2).factorial : ℝ≥0∞)⁻¹ *
        ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
          ∑' p, ENNReal.ofReal (Real.exp (c * firstSourceTupleSize p.2) *
            ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hk hk', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 bot_le

/-- **The bulk split.** The physical bulk row is the sum of its regular and
exceptional parts, and the exceptional part pays the reserved size exponent
(`torusFirstStep_bulkImageRow_exceptionalSplit_of_sizeMoment` at the colour
flip). The whole row is bounded by its reserved series. -/
theorem torusFirstStepImagePhysicalBulkRow_eq_regular_add_exceptional
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (a c : ℝ) (hc : 0 ≤ c) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (h : Summable (fun p => Real.exp (c * firstSourceTupleSize p.2) *
      ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖)) :
    let K := initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
      D.profile.toFun D.cutoff.d.val sites
    torusFirstStepImagePhysicalBulkRow T y K n q =
      torusFirstStepImageBulkRegular Q D L M sites T y a n q +
        torusFirstStepImageBulkExceptional Q D L M sites T y a n q ∧
    ‖torusFirstStepImageBulkExceptional Q D L M sites T y a n q‖ ≤
      Real.exp (-c * (a * (T.scale : ℝ))) * ∑' p, Real.exp (c * firstSourceTupleSize p.2) *
        ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖ ∧
    ‖torusFirstStepImagePhysicalBulkRow T y K n q‖ ≤
      ∑' p, Real.exp (c * firstSourceTupleSize p.2) *
        ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖ := by
  intro K
  have hsplit := torusFirstStep_bulkImageRow_exceptionalSplit_of_sizeMoment Q D L M sites
    (rgPeriodLattice T.basis) n (fun _ => torusFirstStepImageTwist T y n q.1)
    (torusFirstStepImageColourFlip q) c (a * (T.scale : ℝ)) hc h
  obtain ⟨heq, hbig, hbound⟩ := hsplit
  have hval : Summable (fun p => ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖) :=
    h.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _)))
  have hsmall : Summable (fun p => ‖if torusFirstStepImageBulkLarge T a p then 0 else
      torusFirstStepImageBulkValue Q D L M sites T y n q p‖) :=
    hval.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
      by_cases hp : torusFirstStepImageBulkLarge T a p
      · rw [if_pos hp, norm_zero]; exact norm_nonneg _
      · rw [if_neg hp]
  have hrow : torusFirstStepImagePhysicalBulkRow T y K n q =
      torusFirstStepImageBulkRegular Q D L M sites T y a n q +
        torusFirstStepImageBulkExceptional Q D L M sites T y a n q := by
    rw [torusFirstStepImagePhysicalBulkRow_eq_bulkRow_flip, heq]
    unfold torusFirstStepImageBulkRegular torusFirstStepImageBulkExceptional
    congr 1 <;> exact tsum_congr fun p => by congr
  have hbig' : Summable (fun p => ‖if torusFirstStepImageBulkLarge T a p then
      torusFirstStepImageBulkValue Q D L M sites T y n q p else 0‖) :=
    hbig.congr fun p => by
      dsimp only
      by_cases hp : torusFirstStepImageBulkLarge T a p
      · have hp' : ∃ j, a * (T.scale : ℝ) ≤ (rgPlanarPatternSize (p.2.2 j).1 : ℝ) := hp
        rw [if_pos hp', if_pos hp]
        rfl
      · have hp' : ¬ ∃ j, a * (T.scale : ℝ) ≤ (rgPlanarPatternSize (p.2.2 j).1 : ℝ) := hp
        rw [if_neg hp', if_neg hp]
  have hexc : ‖torusFirstStepImageBulkExceptional Q D L M sites T y a n q‖ ≤
      ∑' p, ‖if torusFirstStepImageBulkLarge T a p then
        torusFirstStepImageBulkValue Q D L M sites T y n q p else 0‖ :=
    norm_tsum_le_tsum_norm hbig'
  have hbound' : (∑' p, ‖if torusFirstStepImageBulkLarge T a p then
      torusFirstStepImageBulkValue Q D L M sites T y n q p else 0‖) ≤
      Real.exp (-c * (a * (T.scale : ℝ))) * ∑' p, Real.exp (c * firstSourceTupleSize p.2) *
        ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖ := by
    refine le_of_eq_of_le (tsum_congr fun p => ?_) hbound
    dsimp only
    by_cases hp : torusFirstStepImageBulkLarge T a p
    · have hp' : ∃ j, a * (T.scale : ℝ) ≤ (rgPlanarPatternSize (p.2.2 j).1 : ℝ) := hp
      rw [if_pos hp', if_pos hp]
      rfl
    · have hp' : ¬ ∃ j, a * (T.scale : ℝ) ≤ (rgPlanarPatternSize (p.2.2 j).1 : ℝ) := hp
      rw [if_neg hp', if_neg hp]
  refine ⟨hrow, hexc.trans hbound', ?_⟩
  rw [hrow]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_tsum_le_tsum_norm hsmall) hexc).trans ?_
  rw [← hsmall.tsum_add hbig']
  refine (hsmall.add hbig').tsum_le_tsum (fun p => ?_) h
  by_cases hp : torusFirstStepImageBulkLarge T a p
  · rw [if_pos hp, if_pos hp, norm_zero, zero_add]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _)))
  · rw [if_neg hp, if_neg hp, norm_zero, add_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _)))

/-- **MI-1 and the bulk part of MI-3, over all rows and degrees.** With the
row weight `(n + 2)!⁻¹`, the physical bulk rows are bounded by the weighted
tuple mass, and their exceptional parts by `e^{-c a n}` times it. -/
theorem torusFirstStepImageBulk_weightedRowMass_le
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (a c : ℝ) (hc : 0 ≤ c) (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (hZ : (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ *
      ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
        ∑' p, ENNReal.ofReal (Real.exp (c * firstSourceTupleSize p.2) *
          ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖)) ≤ δ) :
    let K := initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
      D.profile.toFun D.cutoff.d.val sites
    (∑' n, ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
      ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹ *
        ‖torusFirstStepImagePhysicalBulkRow T y K n q‖)) ≤ δ ∧
    (∑' n, ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
      ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹ *
        ‖torusFirstStepImageBulkExceptional Q D L M sites T y a n q‖)) ≤
      ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ)))) * δ := by
  intro K
  let mass (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :=
    ∑' p, ENNReal.ofReal (Real.exp (c * firstSourceTupleSize p.2) *
      ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖)
  have hkey (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) (x e : ℝ)
      (he : 0 ≤ e) (hx : x ≤ e * ∑' p, Real.exp (c * firstSourceTupleSize p.2) *
        ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖) :
      ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹ * x) ≤
        ENNReal.ofReal e * (((n + 2).factorial : ℝ≥0∞)⁻¹ * mass n q) := by
    have hsum := torusFirstStepImageBulkValue_summable Q D L M sites T y c δ hδ hZ n q
    have hfac : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
    have hinv : ((n + 2).factorial : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hfac, ENNReal.ofReal_natCast]
    have hm : mass n q = ENNReal.ofReal (∑' p, Real.exp (c * firstSourceTupleSize p.2) *
        ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum).symm
    rw [hinv, hm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hfac.le),
      ← ENNReal.ofReal_mul he]
    apply ENNReal.ofReal_le_ofReal
    calc ((n + 2).factorial : ℝ)⁻¹ * x ≤ ((n + 2).factorial : ℝ)⁻¹ * (e * ∑' p,
          Real.exp (c * firstSourceTupleSize p.2) *
            ‖torusFirstStepImageBulkValue Q D L M sites T y n q p‖) :=
          mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hfac.le)
      _ = _ := by ring
  have htotal : (∑' n, ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
      ((n + 2).factorial : ℝ≥0∞)⁻¹ * mass n q) ≤ δ := by
    refine le_trans (le_of_eq (tsum_congr fun n => ?_)) hZ
    rw [ENNReal.tsum_mul_left]
  have hsplit (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :=
    torusFirstStepImagePhysicalBulkRow_eq_regular_add_exceptional Q D L M sites T y a c hc n q
      (torusFirstStepImageBulkValue_summable Q D L M sites T y c δ hδ hZ n q)
  constructor
  · calc _ ≤ ∑' n, ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
          ENNReal.ofReal 1 * (((n + 2).factorial : ℝ≥0∞)⁻¹ * mass n q) :=
          ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun q =>
            hkey n q _ 1 zero_le_one (by rw [one_mul]; exact (hsplit n q).2.2)
      _ ≤ δ := by simpa only [ENNReal.ofReal_one, one_mul] using htotal
  · calc _ ≤ ∑' n, ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
          ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ)))) *
            (((n + 2).factorial : ℝ≥0∞)⁻¹ * mass n q) :=
          ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun q =>
            hkey n q _ _ (Real.exp_pos _).le (hsplit n q).2.1
      _ = ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ)))) *
          ∑' n, ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
            ((n + 2).factorial : ℝ≥0∞)⁻¹ * mass n q := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun n => ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left htotal bot_le

/-- Per-degree real bound from an extended bound on finite row sums. -/
theorem torusFirstStep_degreeSummable_of_ofReal_le {Row : ℕ → Type*} [∀ n, Fintype (Row n)]
    (g : (n : ℕ) → Row n → ℝ) (hg : ∀ n q, 0 ≤ g n q) {X : ℝ≥0∞} (hX : X ≠ ⊤)
    (h : (∑' n, ∑' q, ENNReal.ofReal (g n q)) ≤ X) :
    Summable (fun n => ∑ q, g n q) ∧ (∑' n, ∑ q, g n q) ≤ X.toReal := by
  refine torusFirstStep_summable_of_ofReal_le (fun n => Finset.sum_nonneg fun q _ => hg n q) hX ?_
  refine le_trans (le_of_eq (tsum_congr fun n => ?_)) h
  rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => hg n q), tsum_fintype]

/-- **The comparison contract from MI-2 alone.** For the actual source-free
torus series and the actual bulk first-step kernel at the same cutoff, the
comparison contract holds with row weight `(n + 2)!⁻¹` as soon as the regular
difference MI-2 (the marked-Gram step of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) is bounded with the
winding rate `e^{c √(N s)}` by a summable `Breg`. The other inputs are exactly
the node estimates:
* the reserved rooted torus mass at zero source with every edge orbit as a
  possible free source (`TorusFirstTreesReservedAt`, here at `ρ = 0`, `c = 1`
  and the two root colours at the origin);
* the finite-window marked bound of the planar first step with the size reserve
  `12 ηP` (the hypothesis of `torusFirstStep_bulkGlobal_sizeMoment_of_windows`);
* the slow-output clauses of the node;
* `N ≤ C n` (`torusFirstStep_systoleParameter_le` with `C` the shape constant).
The exceptional families (patterns of size at least `a n`) are charged with
the size reserves (MI-3, the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) and the winding rate is absorbed by
`torusFirstStep_windingRate_mul_sizeReserve_le`. -/
theorem torusFirstStep_commonBBFImageIdentification_of_MI2
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : Fin 3 → ℂ)
    (a sT ηT aP ηP c N s C : ℝ) (ha : 0 < a) (hsT : 0 ≤ sT) (hηT : 0 < ηT) (haP : 0 ≤ aP)
    (hηP : 0 < ηP) (hc : 0 ≤ c) (hN : 0 ≤ N) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hNn : N ≤ C * (T.scale : ℝ)) (Bt δP : ℝ≥0∞) (hBt : Bt ≠ ⊤) (hδP : δP ≠ ⊤)
    (htorus : ∀ b : Bool, torusFirstTreesFullFootprintRootedMass D y 1 sT ηT 0
      (torusFirstStepImageSiteEquiv T)
      (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y (E := Finset.univ)) (0, b) ≤ Bt)
    (hplanar : ∀ m (root : Fin (2*m)), (∑' i, ENNReal.ofReal
      (Real.exp (12*ηP*(firstSourceTupleSize i : ℝ))) * firstTreeMarkedPolynomialNorm
        (firstTreeCanonicalSourceSeriesTerm Q L M D.cutoff (fun _ => 1) D.profile.toFun
          D.cutoff.d.val 1 (firstTreeWindowSite sites m) i)
        (firstTreeWindowOutput sites m) aP root) ≤ δP)
    (hslow : ∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ hT D.cutoff y 0
      (torusFirstStepImageTorusTerms F β ξ hT D y) scalar V)
    (Breg : ℕ → ℝ) (hBreg : Summable Breg)
    (hMI2 : ∀ n, (∑ q, ((n + 2).factorial : ℝ)⁻¹ * (Real.exp (c * Real.sqrt (N * s)) *
      ‖torusFirstStepImageTorusRegular F β ξ hT D y a n q -
        torusFirstStepImageBulkRegular Q D L M sites T y a n q‖)) ≤ Breg n) :
    let K := initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
      D.profile.toFun D.cutoff.d.val sites
    let p₀ := (rgPeriodLattice_exists_ne_zero T.basis).choose
    let terms := torusFirstStepImageTorusTerms F β ξ hT D y
    let weight : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℝ :=
      fun n _ => ((n + 2).factorial : ℝ)⁻¹
    let rate := Real.exp (c * Real.sqrt (N * s))
    let Bbulk (n : ℕ) := ∑ q, weight n q * ‖torusFirstStepImagePhysicalBulkRow T y K n q‖
    let Bexc (n : ℕ) := ∑ q, weight n q * (rate *
      (‖torusFirstStepImageTorusExceptional F β ξ hT D y a n q‖ +
        ‖torusFirstStepImageBulkExceptional Q D L M sites T y a n q‖))
    let B := (4 * δP).toReal + (∑' n, Breg n) +
      Real.exp (c ^ 2 * (C * s) / (4 * (2 * ηT * a))) * (2 * Bt).toReal +
      Real.exp (c ^ 2 * (C * s) / (4 * (12 * ηP * a))) * (4 * δP).toReal
    TorusFirstStepCommonBBFImageIdentification Q hT D L M sites y terms
      (fun _ => Bool) (fun _ => Unit) (fun _ => Empty)
      (fun _ _ i _ => if i then p₀ else 0)
      (fun n q i => if i then torusFirstStepImageGaugedTorusRow T y terms n q -
        torusFirstStepImagePhysicalBulkRow T y K n q
        else torusFirstStepImagePhysicalBulkRow T y K n q)
      (fun _ _ x => x.elim) (fun _ _ x => x.elim)
      (fun _ _ i => if i then Real.sqrt (N * s) else 0)
      (fun _ x => x.elim) weight c a N s (fun n => Bbulk n + Breg n + Bexc n) (fun _ => 0) B := by
  intro K p₀ terms weight rate Bbulk Bexc B
  have hscale : (0 : ℝ) ≤ (T.scale : ℝ) := by positivity
  -- torus side
  have htm (b : Bool) : torusFirstTreesFullFootprintRootedMass D y 1 sT ηT 0
      (torusFirstStepImageSiteEquiv T) (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y
        (E := (∅ : Finset (RGTorusEdgeOrbit T)))) (0, b) ≤ Bt :=
    (torusFirstTrees_fullFootprintRootedMass_sourceFree_le F β ξ hT D y 1 sT ηT _ (0, b)).trans
      (htorus b)
  have hA (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
      torusFirstStepImageGaugedTorusRow T y terms n q =
        torusFirstStepImageTorusRegular F β ξ hT D y a n q +
          torusFirstStepImageTorusExceptional F β ξ hT D y a n q :=
    torusFirstStepImageGaugedTorusRow_eq_regular_add_exceptional β ξ hT D y a n q
      (torusFirstStepImageTupleCoefficient_summable_of_rootedMass F β ξ hT D y sT ηT hsT hηT.le n q
        (ne_top_of_le_ne_top hBt (htm (q.1 0))))
  have hTE : (∑' n, ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
      ENNReal.ofReal (weight n q * ‖torusFirstStepImageTorusExceptional F β ξ hT D y a n q‖)) ≤
      ENNReal.ofReal (Real.exp (-(2 * ηT * a * (T.scale : ℝ)))) * (2 * Bt) := by
    refine (torusFirstStepImageTorusExceptional_weightedMass_le F β ξ hT D y a sT ηT hsT
      hηT.le).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    calc _ ≤ ∑ _b : Bool, Bt := Finset.sum_le_sum fun b _ => htm b
      _ = 2 * Bt := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; norm_num
  -- bulk side
  have hZ := (torusFirstStepImageBulk_weightedTupleMass_le Q D L M sites T y (12 * ηP)).trans
    (torusFirstStepImageBulk_rootedBudget_le_of_windows Q L M D sites aP ηP haP δP hplanar)
  have hδ4 : 4 * δP ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hδP
  have hc12 : (0 : ℝ) ≤ 12 * ηP := by positivity
  obtain ⟨hPT, hPE⟩ := torusFirstStepImageBulk_weightedRowMass_le Q D L M sites T y a (12 * ηP)
    hc12 (4 * δP) hδ4 hZ
  have hP (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :=
    (torusFirstStepImagePhysicalBulkRow_eq_regular_add_exceptional Q D L M sites T y a (12 * ηP)
      hc12 n q (torusFirstStepImageBulkValue_summable Q D L M sites T y (12 * ηP) (4 * δP) hδ4
        hZ n q)).1
  -- real sums
  obtain ⟨hsBulk, hBulk⟩ := torusFirstStep_degreeSummable_of_ofReal_le
    (fun n q => weight n q * ‖torusFirstStepImagePhysicalBulkRow T y K n q‖)
    (fun n q => mul_nonneg (by positivity) (norm_nonneg _)) hδ4 hPT
  have hET : ENNReal.ofReal (Real.exp (-(2 * ηT * a * (T.scale : ℝ)))) * (2 * Bt) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) hBt)
  have hEP : ENNReal.ofReal (Real.exp (-(12 * ηP) * (a * (T.scale : ℝ)))) * (4 * δP) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hδ4
  obtain ⟨hsTE, hTEr⟩ := torusFirstStep_degreeSummable_of_ofReal_le
    (fun n q => weight n q * ‖torusFirstStepImageTorusExceptional F β ξ hT D y a n q‖)
    (fun n q => mul_nonneg (by positivity) (norm_nonneg _)) hET hTE
  obtain ⟨hsPE, hPEr⟩ := torusFirstStep_degreeSummable_of_ofReal_le
    (fun n q => weight n q * ‖torusFirstStepImageBulkExceptional Q D L M sites T y a n q‖)
    (fun n q => mul_nonneg (by positivity) (norm_nonneg _)) hEP hPE
  have hBexc (n : ℕ) : Bexc n = rate * ((∑ q, weight n q *
      ‖torusFirstStepImageTorusExceptional F β ξ hT D y a n q‖) +
      ∑ q, weight n q * ‖torusFirstStepImageBulkExceptional Q D L M sites T y a n q‖) := by
    simp only [Bexc, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hBexcF : Bexc = fun n => rate * ((∑ q, weight n q *
      ‖torusFirstStepImageTorusExceptional F β ξ hT D y a n q‖) +
      ∑ q, weight n q * ‖torusFirstStepImageBulkExceptional Q D L M sites T y a n q‖) :=
    funext hBexc
  have hsExc : Summable Bexc := by
    rw [hBexcF]
    exact (hsTE.add hsPE).mul_left rate
  -- the winding rate against the reserves
  have hNs : N * s ≤ (C * s) * (T.scale : ℝ) := by nlinarith
  have hrT : rate * Real.exp (-(2 * ηT * a * (T.scale : ℝ))) ≤
      Real.exp (c ^ 2 * (C * s) / (4 * (2 * ηT * a))) :=
    torusFirstStep_windingRate_mul_sizeReserve_le c (2 * ηT * a) (C * s) (N * s) _ hc
      (by positivity) (by positivity) hscale (by positivity) hNs
  have hrP : rate * Real.exp (-(12 * ηP) * (a * (T.scale : ℝ))) ≤
      Real.exp (c ^ 2 * (C * s) / (4 * (12 * ηP * a))) := by
    have h := torusFirstStep_windingRate_mul_sizeReserve_le c (12 * ηP * a) (C * s) (N * s) _ hc
      (by positivity) (by positivity) hscale (by positivity) hNs
    have he : -(12 * ηP) * (a * (T.scale : ℝ)) = -(12 * ηP * a * (T.scale : ℝ)) := by ring
    rwa [he]
  have hExc : (∑' n, Bexc n) ≤ Real.exp (c ^ 2 * (C * s) / (4 * (2 * ηT * a))) * (2 * Bt).toReal +
      Real.exp (c ^ 2 * (C * s) / (4 * (12 * ηP * a))) * (4 * δP).toReal := by
    rw [hBexcF, tsum_mul_left, (hsTE).tsum_add hsPE, mul_add]
    have h1 := mul_le_mul_of_nonneg_left hTEr (Real.exp_pos (c * Real.sqrt (N * s))).le
    have h2 := mul_le_mul_of_nonneg_left hPEr (Real.exp_pos (c * Real.sqrt (N * s))).le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc] at h1 h2
    refine add_le_add (h1.trans ?_) (h2.trans ?_)
    · exact mul_le_mul_of_nonneg_right hrT ENNReal.toReal_nonneg
    · exact mul_le_mul_of_nonneg_right hrP ENNReal.toReal_nonneg
  refine torusFirstStep_commonBBFImageIdentification_of_split Q hT D L M sites y terms weight
    c a N s B
    (torusFirstStepImageTorusRegular F β ξ hT D y a)
    (torusFirstStepImageBulkRegular Q D L M sites T y a)
    (torusFirstStepImageTorusExceptional F β ξ hT D y a)
    (torusFirstStepImageBulkExceptional Q D L M sites T y a)
    Bbulk Breg Bexc hslow (fun n q => by positivity) hA hP (fun n => le_rfl) hMI2
    (fun n => le_rfl) ((hsBulk.add hBreg).add hsExc) ?_
  rw [(hsBulk.add hBreg).tsum_add hsExc, hsBulk.tsum_add hBreg]
  dsimp only [B]
  linarith

/-- The actual finite-window outputs are the physical colours and output
coordinates of the window sites. -/
theorem firstTreeWindowOutput_eq_colourCoordinate (sites : ℕ ≃ HexCoord) (m : ℕ) :
    firstTreeWindowOutput sites m = fun j : Fin (2 * m) =>
      ((if j.val < m then (0 : Fin 4) else 1),
        firstTreeOutputCoordinate (firstTreeWindowSite sites m) j) := by
  funext j
  unfold firstTreeWindowOutput firstTreeOutputCoordinate
  by_cases h : j.val < m
  · simp only [h, dite_true, ite_true]
    congr 1
    rw [Fin.append, Fin.addCases, dif_pos (by simpa using h)]
    rfl
  · simp only [h, dite_false, ite_false]
    congr 1
    rw [Fin.append, Fin.addCases, dif_neg (by simpa using h), eq_rec_constant]
    rfl

/-- **The planar window bound from the planar node bound.** The hypothesis
`hplanar` of `torusFirstStep_commonBBFImageIdentification_of_MI2` follows from
the rooted pattern-series bound of the planar first step
(`torusFirstStep_bulkRooted_sizeMoment_of_rootedBound`) at the actual cutoff,
twist, profile and radius of the first step. -/
theorem torusFirstStep_planarWindowBound_of_rootedBound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (sites : ℕ ≃ HexCoord) (b a η : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η) (hab : 2*a ≤ b) (ha₁ : 2*a ≤ 1)
    (hs : Summable (fun z => firstIntegrationSpatialWeight b z *
      ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*D.cutoff.d.val) 0 z‖))
    (Cg u₀ : ℝ) (W : HexCoord → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D.cutoff Cg u₀ W B)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0)
    (δ : ℝ≥0∞)
    (hroot : ∀ x, firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput => (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      (firstTreeCanonicalNodeActivity Q L M D.cutoff (fun _ => 1) D.profile.toFun D.cutoff.d.val b
        (a+η) 1 W B)
      (firstTreeFastEndpointEdges D.cutoff (2*(a+η))) x ≤ δ) :
    ∀ m (root : Fin (2*m)), (∑' i, ENNReal.ofReal
      (Real.exp (12*η*(firstSourceTupleSize i : ℝ))) * firstTreeMarkedPolynomialNorm
        (firstTreeCanonicalSourceSeriesTerm Q L M D.cutoff (fun _ => 1) D.profile.toFun
          D.cutoff.d.val 1 (firstTreeWindowSite sites m) i)
        (firstTreeWindowOutput sites m) a root) ≤ 2 * (δ * (18 * ENNReal.ofReal (Real.exp (2*a)))) := by
  intro m root
  have hinj : Function.Injective (firstTreeWindowSite sites m) :=
    fun i j h => Fin.ext (sites.injective h)
  have h := torusFirstStep_bulkRooted_sizeMoment_of_rootedBound Q L M D.cutoff (fun _ => 1)
    D.profile.toFun D.cutoff.d.val b a η 1 ha hb hη hab ha₁ zero_le_one hs
    (firstTreeWindowSite sites m) hinj (fun j => if j.val < m then 0 else 1) root Cg u₀ W B hgram
    hdet δ hroot
  rw [firstTreeWindowOutput_eq_colourCoordinate]
  exact h

end TiltedIsing.Impl.RG

/-!
## Statement — `torusFirstStep_commonBBFImageIdentification_of_MI2`

Conditional helper (not a source node). Source: Theorem 5.15 [`thm:torus-first-step`] (convergence "in a local gauge removing the twist"), proved through
the finite-size estimate of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].

Conclusion: `TorusFirstStepCommonBBFImageIdentification` for the actual
source-free torus series `torusFirstStepImageTorusTerms F β ξ hT D y` and the
actual bulk kernel `initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
D.profile.toFun D.cutoff.d.val sites`, with row weight `(n + 2)!⁻¹`, rate
`e^{c √(N s)}` and total
`B = (4 δP).toReal + ∑' Breg + e^{c²Cs/(8 ηT a)} (2 Bt).toReal + e^{c²Cs/(48 ηP a)} (4 δP).toReal`.

Hypotheses, each a named input:
* `htorus` — reserved rooted torus mass at zero source, `F = univ`, `c = 1`
  (the clause of `TorusFirstTreesReservedAt` built in the node from
  `torusFirstTrees_actualSpatialSeriesBounds_indexed_of_externalInputs`);
* `hplanar` — finite-window planar marked bound with reserve `12 ηP`
  (supplied by `torusFirstStep_planarWindowBound_of_rootedBound`);
* `hslow` — the node's slow-output clauses for the same series;
* `hNn : N ≤ C n` — supplied by `torusFirstStep_systoleParameter_le` when `N`
  is at most the first period column length;
* `hMI2` — **MI-2, open**: the regular difference
  `torusFirstStepImageTorusRegular − torusFirstStepImageBulkRegular` with the
  winding rate, summed over rows with weight `(n + 2)!⁻¹`, is at most a
  summable `Breg n`.
-/
