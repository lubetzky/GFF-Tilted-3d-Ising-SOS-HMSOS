-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionLocalizedTest
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding
import Mathlib.Tactic

/-! # Finite tagged UV contractions with internal pairs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

/-- For a four-output datum with one degree-`4+2*r` primitive and `n`
quadratic compensators, the `n` tree pairs leave exactly `r` residual
pairs. The residual slots stay on the original native datum. -/
theorem physicalT3_taggedHigherPrimitive_pairs_and_residual
    {n r : ℕ} (d : JetKernelOneStepColorDatum (n + 1))
    (h4 : d.external = 4) (tag : Fin (n + 1))
    (hdeg : ∀ i, (d.family.words i).length = if i = tag then 4 + 2 * r else 2)
    (hist : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
    d.pairs = n + r ∧ d.pairs - hist.1.val.toList.length = r := by
  have h := d.total_degree
  have hword (i : Fin (n + 1)) :
      d.degree i + 2 = (if i = tag then 2 + 2 * r else 0) + 2 := by
    rw [← d.length i, hdeg]
    split_ifs <;> omega
  simp_rw [hword] at h
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ tag)] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h4] at h
  have htree : hist.1.val.toList.length = n := by
    simpa using wickSpanningTrees_card hist.1.property
  constructor <;> omega

/-- The native higher-degree plane weight keeps the selected tree
pairs and the full residual integral. The denominator includes the
factorial of the original primitive degree. -/
theorem physicalT3_taggedHigherPrimitive_vertexFactor_of_childDegrees
    {n q r : ℕ} {a : GaussianOccurrenceFamily (Fin (n + 1)) (q + q + 4)}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S) (tag : Fin (n + 1))
    (hlen : ∀ i, (a.words i).length = if i = tag then 4 + 2 * r else 2)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
    let C := jetKernelOneStepCovariance g v.2.2.1.val
    let tree := v.2.2.2.1.val
    let h := v.2.2.2.2.val
    physicalT3PlaneVertexFactor g v =
      ((n + 1).factorial : ℂ)⁻¹ *
        (((4 + 2 * r).factorial : ℂ) * (Nat.factorial 2 : ℂ) ^ n)⁻¹ *
        ((v.2.1.sign : ℂ) * a.wickSign * (contractionHistorySign h : ℂ)) *
        contractionCovarianceProduct C h * outerResidualIntegral tree a.blackVertex a.whiteVertex h C := by
  intro C tree h
  have hfac : (∏ i, (((a.words i).length.factorial : ℕ) : ℂ)) =
      ((4 + 2 * r).factorial : ℂ) * (Nat.factorial 2 : ℂ) ^ n := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ tag), hlen, if_pos rfl]
    have hrest (i : Fin (n + 1)) (hi : i ∈ Finset.univ.erase tag) :
        (((a.words i).length.factorial : ℕ) : ℂ) = (Nat.factorial 2 : ℂ) := by
      rw [hlen, if_neg (Finset.ne_of_mem_erase hi)]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ tag), Finset.card_univ, Fintype.card_fin]
    simp
  have hempty (i : Fin (n + 1)) : (subword ([] : SourceWord) v.1 i).length = 0 := rfl
  simp only [physicalT3PlaneVertexFactor, physicalT3CutoffVertexFactor, hempty,
    jetKernelOneStepDatumNormalization, hfac, List.length_nil, Nat.factorial_zero,
    Nat.cast_one, mul_one, Finset.prod_const_one, renormalizedVertexBBFChannel,
    renormalizedExternalVectors_monomial, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, outerResidualIntegral, C, tree, h]
  have hdegree : ((4 + 2 * r).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- For one ordinary primitive of degree four plus an even excess, each
finite masked weight contains the primitive tag once and the compensator
tag once per quadratic child. The weight keeps the entire residual
determinant as well as the selected entries. -/
theorem physicalT3_taggedHigherPrimitive_weight_of_childDegrees
    {n q r t : ℕ} {a : GaussianOccurrenceFamily (Fin (n+1)) (q + q + t)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S) (tag : Fin (n+1))
    (hlen : ∀ i, (a.words i).length = if i = tag then 4 + 2 * r else 2)
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (P J : Raw)
    (α : Fin t → JetLeg) (x : Fin t → Pt) (u z : ℂ) :
    let U (u z : ℂ) : SourceWord → Raw := fun _ k b y =>
      (if k = 4 + 2 * r then u * P k b y else 0) + (if k = 2 then z * J k b y else 0)
    physicalT3ProductionVertexWeight mask g (U u z) α x v =
      (u * z^n) * physicalT3ProductionVertexWeight mask g (U 1 1) α x v := by
  intro U
  let tagWeight (i : Fin (n+1)) := if i = tag then u else z
  let B (u z : ℂ) := sourceRGRawMaskedInput a mask (fun i => U u z (subword [] v.1 i))
  have hB (i : Fin (n+1)) (b : Fin (a.words i).length → JetLeg)
      (y : Fin (a.words i).length → Pt) :
      B u z i b y = tagWeight i * B 1 1 i b y := by
    unfold B sourceRGRawMaskedInput
    split_ifs with hm
    · have hne : 4 + 2 * r ≠ 2 := by omega
      by_cases hi : i = tag
      · simp [U, tagWeight, hlen, hi, hne]
      · simp [U, tagWeight, hlen, hi, Ne.symm hne]
    · simp
  have htag : (∏ i, tagWeight i) = u * z^n := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ tag)]
    have hr (i : Fin (n+1)) (hi : i ∈ Finset.univ.erase tag) : tagWeight i = z :=
      if_neg (Finset.ne_of_mem_erase hi)
    rw [Finset.prod_congr rfl hr, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ tag), Finset.card_univ, Fintype.card_fin]
    simp [tagWeight]
  have hInput (occ : Fin (q + q + t) → JetLeg × Pt) :
      jetKernelOneStepInputProduct a (B u z) occ =
        (u * z^n) * jetKernelOneStepInputProduct a (B 1 1) occ := by
    unfold jetKernelOneStepInputProduct
    simp_rw [hB]
    rw [Finset.prod_mul_distrib, htag]
  unfold physicalT3ProductionVertexWeight
  change _ * (_ * (jetKernelOneStepInputProduct a (B u z) _ * _)) =
    (u * z^n) * (_ * (_ * (jetKernelOneStepInputProduct a (B 1 1) _ * _)))
  rw [hInput]
  ring

/-- Extract the mixed monomial at a finite internal section of the
native correction. The displayed untagged value is its coefficient
on this canonical datum, with the same mask and receiving coordinate. -/
theorem physicalT3_taggedHigherPrimitive_finiteContraction_of_childDegrees
    {n q r t : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q + q + t))
    (S : Finset (Fin (q+q) → JetLeg × Pt)) (tag : Fin (n+1))
    (hlen : ∀ i, (a.words i).length = if i = tag then 4 + 2 * r else 2)
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (P J : Raw)
    (α : Fin t → JetLeg) (x : Fin t → Pt) (u z : ℂ) :
    let U (u z : ℂ) : SourceWord → Raw := fun _ k b y =>
      (if k = 4 + 2 * r then u * P k b y else 0) + (if k = 2 then z * J k b y else 0)
    physicalT3FiniteNativeContraction a [] S mask g (U u z) α x =
      (u * z^n) * physicalT3FiniteNativeContraction a [] S mask g (U 1 1) α x := by
  intro U
  have heven (i : Fin (n+1)) : Even (a.words i).length := by
    rw [hlen]
    split_ifs
    · exact ⟨2 + r, by omega⟩
    · decide
  rw [physicalT3FiniteNativeContraction_eq_productionSum a heven,
    physicalT3FiniteNativeContraction_eq_productionSum a heven,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ =>
    physicalT3_taggedHigherPrimitive_weight_of_childDegrees v tag hlen mask g P J α x u z

/-- Extract the mixed monomial from a canonical datum of the
independently cut plane evaluator. The four tests act on the same
ordered absolute coordinates as in the localized quartic readout.
The original production sum is supplied by the finite contraction
identity. -/
theorem physicalT3_taggedHigherPrimitive_fieldDatum_tag_of_childDegrees
    {n r : ℕ} {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (n + 1)) (h4 : d.external = 4) (tag : Fin (n + 1))
    (hlen : ∀ i, (d.family.words i).length = if i = tag then 4 + 2 * r else 2)
    (P J : Raw) (output : Fin 4 → JetLeg × Pt) (test : Fin 4 → JetLeg × Pt → ℂ) (u z : ℂ) :
    let U (u z : ℂ) : SourceWord → Raw := fun _ k b y =>
      (if k = 4 + 2 * r then u * P k b y else 0) + (if k = 2 then z * J k b y else 0)
    let factor := ∏ l, test l (output l)
    let α := Prod.fst ∘ output
    let x := Prod.snd ∘ output
    factor * F.fieldDatum g d (U u z) [] 4 α x =
      (u * z ^ n) * (factor * F.fieldDatum g d (U 1 1) [] 4 α x) := by
  intro U factor α x
  have hcast {M : Type} {k : ℕ} (h : k = 4) (f : Fin 4 → M) :
      h.symm ▸ f = f ∘ Fin.cast h := by
    subst k
    funext i
    rfl
  unfold PhysicalT3PlaneShellCutoff.fieldDatum
  simp only [dite_eq_left h4.symm]
  have hα := hcast h4 α
  have hx := hcast h4 x
  rw [hα, hx]
  let contract (a b : ℂ) := @physicalT3FiniteNativeContraction n d.pairs d.external
    d.family [] (F.internal d.pairs) d.mask g.value (U a b) (α ∘ Fin.cast h4) (x ∘ Fin.cast h4)
  change factor * contract u z = (u * z ^ n) * (factor * contract 1 1)
  have ht : contract u z = (u * z ^ n) * contract 1 1 :=
    physicalT3_taggedHigherPrimitive_finiteContraction_of_childDegrees
      (n := n) (q := d.pairs) (t := d.external)
      d.family (F.internal d.pairs) tag hlen d.mask g.value P J (α ∘ Fin.cast h4) (x ∘ Fin.cast h4) u z
  rw [ht, mul_left_comm]

/-- The same weighted localized test class preserves a nonzero tagged
row at its four emitted coordinates. This applies also to rows with
internal contractions. -/
theorem physicalT3_taggedHigherPrimitive_localizedTest_ne_zero
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (output : Fin 4 → JetLeg × Pt) {w : ℂ} (hw : w ≠ 0) :
    ∃ test : Fin 4 → JetLeg × Pt → ℂ,
      PhysicalT3LocalizedCorrectionTest s test ∧ (∏ l, test l (output l)) * w ≠ 0 := by
  obtain ⟨test, ht, hne⟩ := physicalT3_localizedCorrectionTest_exists_nonzero hκ hs
  exact ⟨test, ht, mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => hne l (output l)) hw⟩

/-- Expand the determinant by the set of rows taking the correction
covariance. For a multi-row choice the determinant retains every signed
fast matching on the complementary rows. -/
theorem physicalT3_residualDet_add_eq_sum_correctionRows
    {n : ℕ} (A Δ : Matrix (Fin n) (Fin n) ℂ) :
    (A + Δ).det = ∑ S : Finset (Fin n), (Matrix.of (S.piecewise Δ A)).det := by
  classical
  rw [add_comm]
  exact Matrix.detRowAlternating.map_add_univ Δ A

/-- The term with one corrected row is its contraction against the
original signed fast cofactors. This identity includes singular fast
matrices. -/
theorem physicalT3_residualDet_singleCorrectionRow_eq_adjugate
    {n : ℕ} (A Δ : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (Matrix.of (({i} : Finset (Fin n)).piecewise Δ A)).det =
      ∑ j, Δ i j * A.adjugate j i := by
  classical
  have hu : Matrix.of (({i} : Finset (Fin n)).piecewise Δ A) = A.updateRow i (Δ i) :=
    Finset.piecewise_singleton (fun a b => Δ a b) (fun a b => A a b) i
  rw [hu, Matrix.det_eq_sum_mul_adjugate_row _ i]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.updateRow_self]
  congr 1
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  congr 1
  ext a b
  by_cases ha : a = i
  · subst a
    simp
  · simp [Matrix.updateRow_ne, ha]

/-- The fast cofactor for a prescribed set of correction entries.
An assignment records the white partner of each corrected black row.
The sum keeps the signs of precisely the extending full matchings. -/
@[expose] noncomputable def physicalT3CorrectionRowsCofactor
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n))
    (partner : S → Fin n) : ℂ := by
  classical
  exact ∑ σ : Equiv.Perm (Fin n), if (fun i : S => σ i) = partner then
    (σ.sign : ℂ) * ∏ i ∈ Sᶜ, A i (σ i) else 0

/-- In a multi-row term each corrected entry is multiplied by its
joint fast cofactor. The original order of the row slots sets the
sign, including when the entries have coincident spatial coordinates. -/
theorem physicalT3_residualDet_correctionRows_eq_sum_cofactors
    {n : ℕ} (A Δ : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) :
    (Matrix.of (S.piecewise Δ A)).det =
      ∑ partner : S → Fin n, (∏ i : S, Δ i (partner i)) *
        physicalT3CorrectionRowsCofactor A S partner := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
  change (∑ σ : Equiv.Perm (Fin n), (σ.sign : ℂ) *
    ∏ i, S.piecewise Δ A i (σ i)) = _
  simp only [physicalT3CorrectionRowsCofactor, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  let f : S → Fin n := fun i => σ i
  have hsplit : (∏ i, S.piecewise Δ A i (σ i)) =
      (∏ i : S, Δ i (f i)) * ∏ i ∈ Sᶜ, A i (σ i) := by
    rw [← Finset.prod_mul_prod_compl S (fun i => S.piecewise Δ A i (σ i))]
    congr 1
    · rw [← Finset.prod_subtype S (fun _ => Iff.rfl) (fun i => Δ i (σ i))]
      exact Finset.prod_congr rfl fun i hi => by simp [Finset.piecewise, hi]
    · exact Finset.prod_congr rfl fun i hi => by
        simp [Finset.piecewise, Finset.mem_compl.mp hi]
  rw [hsplit, Finset.sum_eq_single f]
  · simp only [f, ite_true]
    ring
  · intro p _ hp
    rw [ite_eq_right (Ne.symm hp), mul_zero]
  · simp

/-- No full residual matching can extend a partner assignment that
uses one white slot twice. -/
theorem physicalT3_correctionRowsCofactor_eq_zero_of_not_injective
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n))
    (partner : S → Fin n) (h : ¬ Function.Injective partner) :
    physicalT3CorrectionRowsCofactor A S partner = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro σ _
  refine ite_eq_right fun he => h ?_
  rw [← he]
  exact σ.injective.comp Subtype.val_injective

/-- At every point of the forest cube the native residual determinant
has the same correction-row expansion. Both matrices are formed after
the original deletion maps, with the original interpolation weights. -/
theorem physicalT3_wickResidualDet_add_eq_sum_correctionRows
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (A Δ : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) :
    let F := wickResidualMatrix S b w A t h
    let C := wickResidualMatrix S b w Δ t h
    (wickResidualMatrix S b w (A + Δ) t h).det =
      ∑ R : Finset (Fin (q - S.toList.length)), (Matrix.of (R.piecewise C F)).det := by
  intro F C
  rw [show wickResidualMatrix S b w (A + Δ) t h = F + C from by
    ext i j
    simp only [F, C, Matrix.add_apply, wickResidualMatrix, mul_add]]
  exact physicalT3_residualDet_add_eq_sum_correctionRows F C

/-- The lifted resolvent contributes one factor per corrected entry in the
native residual determinant. The remaining fast entries carry the joint
cofactor, with signs fixed before the receiving test is applied. -/
theorem physicalT3_residualDet_effectiveCovariance_eq_correctionCofactorSum
    {q m : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (B W : Matrix (Fin q) (Fin m) ℂ) :
    let Δ := B * C * (1 + J.transpose * C)⁻¹ * W.transpose
    (A + Δ).det =
      ∑ S : Finset (Fin q), ∑ partner : S → Fin q,
        (∏ i : S, Δ i (partner i)) * physicalT3CorrectionRowsCofactor A S partner := by
  intro Δ
  rw [physicalT3_residualDet_add_eq_sum_correctionRows]
  exact Finset.sum_congr rfl fun S _ =>
    physicalT3_residualDet_correctionRows_eq_sum_cofactors A Δ S

end TiltedIsing.Impl.RG.Packet3
