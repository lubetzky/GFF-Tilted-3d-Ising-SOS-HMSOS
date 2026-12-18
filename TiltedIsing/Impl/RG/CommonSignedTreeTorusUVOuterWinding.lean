-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterFastImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusChannelWinding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedColumnMass
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import Mathlib.Tactic

/-! # Signed first changed entries of the outer UV comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped FirstSourceGaussianBanach InnerProductSpace

/-- The product with the first changed factor distinguished. Factors
before it are principal, and factors after it are physical. -/
@[expose] noncomputable def outerFirstChangedFactor {n : ℕ}
    (physical principal : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∏ j, if j < i then principal j else if j = i then physical j - principal j else physical j

/-- The integral of the residual determinant on the original BBF cube. -/
@[expose] noncomputable def outerResidualIntegral {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (C : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1), (wickResidualMatrix S b w C t h).det

/-- A signed outer summand, with its endpoint factors, selected lines
and forest cofactor. The sign includes the original external
assignment. The record also covers a one-vertex history. -/
@[expose] noncomputable def outerBBFProduct {V : Type*} [Fintype V] [LinearOrder V] {q ne : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (sign : ℂ)
    (endpoint : Fin ne → ℂ) (C : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  sign * (∏ v, endpoint v) * contractionCovarianceProduct C h * outerResidualIntegral S b w h C

/-- The outer difference at a fixed history uses one marked endpoint,
selected line, or residual column. The column integrates its changed
entry together with the full cofactor on the original forest cube. -/
@[expose] noncomputable def outerBBFFirstChange
    {V : Type*} [Fintype V] [LinearOrder V] {q ne : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (sign : ℂ)
    (endpoint principalEndpoint : Fin ne → ℂ)
    (C C₀ : Matrix (Fin q) (Fin q) ℂ) :
    (Fin ne ⊕ Fin S.toList.length ⊕ Fin (q-S.toList.length)) → ℂ
  | .inl i =>
      sign * outerFirstChangedFactor endpoint principalEndpoint i *
        contractionCovarianceProduct C h * outerResidualIntegral S b w h C
  | .inr (.inl i) =>
      let line (B : Matrix (Fin q) (Fin q) ℂ) (j : Fin S.toList.length) :=
        B (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j)
      sign * (∏ v, principalEndpoint v) * outerFirstChangedFactor (line C) (line C₀) i *
        outerResidualIntegral S b w h C
  | .inr (.inr j) =>
      sign * (∏ v, principalEndpoint v) * contractionCovarianceProduct C₀ h *
        shellResidualColumnIntegral S b w h C C₀ j

/-- Sum the signed first-change contributions without expanding the
residual determinant. This algebraic identity is on the occurrence
carrier, even when different occurrences have one quotient site. -/
theorem outerBBFProduct_sub_eq_sum_firstChanges
    {V : Type*} [Fintype V] [LinearOrder V] {q ne : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length) (sign : ℂ)
    (endpoint principalEndpoint : Fin ne → ℂ) (C C₀ : Matrix (Fin q) (Fin q) ℂ) :
    outerBBFProduct S b w h sign endpoint C - outerBBFProduct S b w h sign principalEndpoint C₀ =
      ∑ i, outerBBFFirstChange S b w h sign endpoint principalEndpoint C C₀ i := by
  let line (B : Matrix (Fin q) (Fin q) ℂ) (j : Fin S.toList.length) :=
    B (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j)
  have hline (B : Matrix (Fin q) (Fin q) ℂ) :
      contractionCovarianceProduct B h = ∏ j, line B j :=
    torusFirstStep_contractionCovarianceProduct_eq_selectedLines B h
  have he := product_sub_product_first endpoint principalEndpoint
  change _ = ∑ i, outerFirstChangedFactor endpoint principalEndpoint i at he
  have hl := product_sub_product_first (line C) (line C₀)
  change _ = ∑ i, outerFirstChangedFactor (line C) (line C₀) i at hl
  rw [← hline, ← hline] at hl
  have hr := wickResidualIntegral_sub_eq_sum_columnIntegrals S hS b w h C C₀
  change outerResidualIntegral S b w h C - outerResidualIntegral S b w h C₀ = _ at hr
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [outerBBFProduct, outerBBFFirstChange, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← he, ← hl, ← hr]
  ring

/-- Use a common lift of the original contraction occurrences. The
physical side is the independently defined outer logarithm row. The
comparison row contracts exactly the zero images at the lifted white
and black sites. The principal endpoint factors are supplied in
original endpoint and outgoing assignment order. The signed identity
keeps the residual cofactor intact. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusOuterHistoryRow_sub_principal_eq_sum_firstChanges
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    {J : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ) {k m : ℕ}
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace m)
    (U : Finset (Fin (2*m))) (i : PhysicalTorusOuterHistory J k m) :
    let word := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel word
    let colour j := (label j).2 != 0
    let role := firstTreeChoiceRole colour i.2.1.val
    let balance := i.2.1.property
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word) (firstTreeBalancedRoleEnum role balance)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role balance
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role balance
    let ext := L ∘ physicalTorusOuterWordVector ∘ label ∘ firstTreeRoleExternalSlot role balance
    let forest := i.2.2.1.val
    let history := i.2.2.2.1.val
    let out := i.2.2.2.2
    let sign := (k.factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign history : ℂ) *
      (monomialBasis m).coord U (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (out j) 1))
    let endpoint := Fin.append
      (fun v => physicalTorusOuterAmplitude D β ξ hT cut y A (i.1 v)) (fun j => ext j (out j))
    let C := (witnessMovingPhysicalSiteCovariance T S.family S.member y).submatrix b w
    ∀ (left right : Fin (firstTreeRoleCount role .fastBlack) → HexCoord)
      (principalEndpoint : Fin (k + firstTreeRoleCount role .external) → ℂ),
    let C₀ := Matrix.of fun a d => physicalTorusOuterFastImage S (left a) (right d) 0
    physicalTorusOuterHistoryRow D β ξ hT cut y A
        (witnessMovingPhysicalSiteCovariance T S.family S.member y) L U i -
      outerBBFProduct forest f.blackVertex f.whiteVertex history sign principalEndpoint C₀ =
      ∑ j, outerBBFFirstChange forest f.blackVertex f.whiteVertex history sign
        endpoint principalEndpoint C C₀ j := by
  intro word label colour role balance f b w ext forest history out sign endpoint C left right principalEndpoint C₀
  have he : physicalTorusOuterHistoryRow D β ξ hT cut y A
      (witnessMovingPhysicalSiteCovariance T S.family S.member y) L U i =
        outerBBFProduct forest f.blackVertex f.whiteVertex history sign endpoint C := by
    unfold physicalTorusOuterHistoryRow torusFirstStepBBFCoordinateEntry
    change ((k.factorial : ℂ)⁻¹ * ∏ v, physicalTorusOuterAmplitude D β ξ hT cut y A (i.1 v)) *
      torusFirstStepBBFCoordinateSummand f C ext U forest history out = _
    unfold torusFirstStepBBFCoordinateSummand outerBBFProduct outerResidualIntegral
    dsimp only [sign, endpoint]
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  rw [he]
  exact outerBBFProduct_sub_eq_sum_firstChanges forest i.2.2.1.property
    f.blackVertex f.whiteVertex history sign endpoint principalEndpoint C C₀

/-- On a short common lift, pay the actual outer fast entry before
applying the mixed Gram bound to the remaining residual columns.
The degree reserve controls the number of marked rows and columns.
The result is stated in Gram units, so that the common scaling of
the full and principal blocks is explicit. -/
theorem physicalTorusOuterResidualColumns_mass_le_of_shortLift
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (tree : Finset (ForestPair V)) (b w : Fin q → V) (h : ContractionHistory q tree.toList.length)
    (l r : Fin q → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (left right : Fin q → HexCoord)
    (hl : ∀ i, (left i : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (l i))
    (hr : ∀ j, (right j : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (r j))
    {B L gram : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hg : 0 < gram)
    (hperiod : ∀ γ : torusFirstStepModePeriodLattice T, γ ≠ 0 →
      B + L ≤ momentumNorm (γ.val.1, γ.val.2))
    (hshort : ∀ i j, let x := torusFirstStepModeCoordinates (left i) -
        torusFirstStepModeCoordinates (right j)
      momentumNorm (x.1, x.2) ≤ B)
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (A F : Fin q → H) (U W : Fin q → J) :
    let C₁ : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      (gram : ℂ)⁻¹ * witnessMovingPhysicalSiteCovariance T S.family S.member y (l i) (r j)
    let C₀ : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      (gram : ℂ)⁻¹ * physicalTorusOuterFastImage S (left i) (right j) 0
    (∀ i j, C₁ i j = ⟪A i, F j⟫_ℂ) → (∀ i j, C₀ i j = ⟪U i, W j⟫_ℂ) →
    (∀ i, ‖A i‖ ≤ 1) → (∀ i, ‖F i‖ ≤ 1) → (∀ i, ‖U i‖ ≤ 1) → (∀ i, ‖W i‖ ≤ 1) →
    (3/4 : ℝ)^(q+q+n) * (∑ j, ‖shellResidualColumnIntegral tree b w h C₁ C₀ j‖) ≤
      250 * (gram⁻¹ * (Real.exp (-C.rowExponent * Real.sqrt L) * C.rowMass)) := by
  intro C₁ C₀ hC₁ hC₀ hA hF hU hW
  let K₀ := gram⁻¹ * (Real.exp (-C.rowExponent * Real.sqrt L) * C.rowMass)
  have hK₀ : 0 ≤ K₀ := by unfold K₀; positivity [C.rowMass_pos]
  apply shellResidualColumnIntegrals_weighted_mass_le tree b w h C₁ C₀ A F U W
    hC₁ hC₀ hA hF hU hW K₀ hK₀
  intro i j
  let x := contractionResidualBlack h i
  let z := contractionResidualWhite h j
  change ‖C₁ x z - C₀ x z‖ ≤ K₀
  dsimp only [C₁, C₀]
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hg.le]
  exact mul_le_mul_of_nonneg_left
    (physicalTorusOuterFastImage_sub_principal_le_of_shortLift S K hK (l x) (r z)
      (left x) (right z) (hl x) (hr z) hB hL hperiod (hshort x z)) (inv_nonneg.mpr hg.le)

end TiltedIsing.Impl.RG.Packet3

