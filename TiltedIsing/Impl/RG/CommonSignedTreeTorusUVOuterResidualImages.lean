-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding
import Mathlib.Tactic

/-! # Nonprincipal images within the distinguished outer cofactor -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer

/-- Integrate the mixed residual determinant with a prescribed vector
of raw covariances in its distinguished column. The replacement gets
the original interpolation factor entry by entry. -/
@[expose] noncomputable def shellResidualMarkedColumn
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (tree : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q tree.toList.length)
    (full principal : Matrix (Fin q) (Fin q) ℂ) (j : Fin (q - tree.toList.length))
    (z : Fin (q - tree.toList.length) → ℂ) : ℂ :=
  ∫ t in Set.Icc (fun _ : tree => (0 : ℝ)) (fun _ => 1),
    ((shellFirstResidualColumn (wickResidualMatrix tree b w full t h)
      (wickResidualMatrix tree b w principal t h) j).updateCol j
        (fun i => wickResidualMatrix tree b w (fun _ _ => z i) t h i j)).det

/-- The cofactor integral is linear in the raw marked covariances. -/
noncomputable def shellResidualMarkedColumnLinearMap
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (tree : Finset (ForestPair V)) (htree : tree ∈ wickSpanningTrees) (b w : Fin q → V)
    (h : ContractionHistory q tree.toList.length)
    (full principal : Matrix (Fin q) (Fin q) ℂ) (j : Fin (q - tree.toList.length)) :
    (Fin (q - tree.toList.length) → ℂ) →ₗ[ℂ] ℂ := by
  let B (t : tree → ℝ) := shellFirstResidualColumn (wickResidualMatrix tree b w full t h)
    (wickResidualMatrix tree b w principal t h) j
  let line (t : tree → ℝ) (i : Fin (q - tree.toList.length)) :=
    wickResidualMatrix tree b w (fun _ _ => 1) t h i j
  let entry (z : Fin (q - tree.toList.length) → ℂ) (t : tree → ℝ) :=
    (B t |>.updateCol j (fun i => line t i * z i)).det
  have hdef (z : Fin (q - tree.toList.length) → ℂ) :
      shellResidualMarkedColumn tree b w h full principal j z =
        ∫ t in Set.Icc (fun _ : tree => (0 : ℝ)) (fun _ => 1), entry z t := by
    simp only [shellResidualMarkedColumn, entry, B, line, wickResidualMatrix, mul_one]
  have hforest := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp htree).1
  have hentry (C : Matrix (Fin q) (Fin q) ℂ) (i k : Fin (q - tree.toList.length)) :
      Continuous (fun t : tree → ℝ => wickResidualMatrix tree b w C t h i k) := by
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      ((continuous_forestInterpolation hforest (b (contractionResidualBlack h i))
        (w (contractionResidualWhite h k))).comp
        (continuous_forestEdgeParameters _ _ tree))).mul continuous_const
  have hint (z : Fin (q - tree.toList.length) → ℂ) :
      IntegrableOn (entry z) (Set.Icc (fun _ : tree => (0 : ℝ)) (fun _ => 1)) := by
    apply Continuous.integrableOn_Icc
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    by_cases hk : k = j
    · subst k
      simpa only [Matrix.updateCol_self, line] using
        (hentry (fun _ _ => 1) i j).fun_mul (continuous_const : Continuous (fun _ : tree → ℝ => z i))
    · rw [show (fun t => (B t |>.updateCol j (fun a => line t a * z a)) i k) =
          (fun t => B t i k) by funext t; simp [hk]]
      by_cases hk' : k < j
      · simpa only [B, shellFirstResidualColumn, ite_eq_left hk'] using hentry principal i k
      · simpa only [B, shellFirstResidualColumn, ite_eq_right hk', ite_eq_right hk] using hentry full i k
  refine ⟨⟨shellResidualMarkedColumn tree b w h full principal j, ?_⟩, ?_⟩
  · intro x y
    simp only [hdef]
    rw [← integral_add (hint x) (hint y)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      dsimp only [entry]
      rw [show (fun i => line t i * (x + y) i) =
        (fun i => line t i * x i) + (fun i => line t i * y i) by
          funext i; exact mul_add _ _ _]
      exact Matrix.det_updateCol_add _ _ _ _
  · intro a x
    simp only [hdef, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      dsimp only [entry]
      rw [show (fun i => line t i * (a • x) i) = a • (fun i => line t i * x i) by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        ring]
      exact Matrix.det_updateCol_smul _ _ _ _

/-- The distinguished residual column decomposes into signed marked
entries with the remaining Gram cofactor kept in its original order.
The source and spatial factors can therefore be placed on the marked
entry before estimating this cofactor. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem shellResidualColumnIntegral_eq_sum_entries
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (tree : Finset (ForestPair V)) (htree : tree ∈ wickSpanningTrees) (b w : Fin q → V)
    (h : ContractionHistory q tree.toList.length)
    (full principal : Matrix (Fin q) (Fin q) ℂ) (j : Fin (q - tree.toList.length)) :
    let z (i : Fin (q - tree.toList.length)) :=
      full (contractionResidualBlack h i) (contractionResidualWhite h j) -
        principal (contractionResidualBlack h i) (contractionResidualWhite h j)
    shellResidualColumnIntegral tree b w h full principal j =
      ∑ i, z i * shellResidualMarkedColumn tree b w h full principal j (Pi.single i 1) := by
  intro z
  let F := shellResidualMarkedColumnLinearMap tree htree b w h full principal j
  have hz : z = ∑ i, z i • Pi.single i 1 := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne (Ne.symm hk)]
    · simp
  have hcol : shellResidualColumnIntegral tree b w h full principal j = F z := by
    unfold shellResidualColumnIntegral
    change _ = shellResidualMarkedColumn tree b w h full principal j z
    unfold shellResidualMarkedColumn
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => congrArg Matrix.det ?_
    ext i k
    by_cases hk : k = j
    · subst k
      simp [Matrix.updateCol_self, shellFirstResidualColumn, wickResidualMatrix, z, mul_sub]
    · simp [hk]
  rw [hcol]
  conv_lhs => rw [hz, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- At the actual outer covariance, the residual entry retains its
absolute sum over nonprincipal images. The cofactor is integrated on
the same BBF cube with a unit marked entry and the original
interpolation. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusOuterResidualColumn_hasSum_nonprincipal
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (tree : Finset (ForestPair V)) (htree : tree ∈ wickSpanningTrees) (b w : Fin q → V)
    (h : ContractionHistory q tree.toList.length)
    (l r : Fin q → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (left right : Fin q → HexCoord)
    (hl : ∀ i, (left i : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (l i))
    (hr : ∀ j, (right j : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (r j))
    (scale : ℂ) (j : Fin (q - tree.toList.length)) :
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      scale * witnessMovingPhysicalSiteCovariance T S.family S.member y (l i) (r j)
    let C₀ : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      scale * physicalTorusOuterFastImage S (left i) (right j) 0
    let I := Fin (q - tree.toList.length) × {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}
    let row (a : I) := (scale * physicalTorusOuterFastImage S (left (contractionResidualBlack h a.1))
        (right (contractionResidualWhite h j)) a.2.val) *
      shellResidualMarkedColumn tree b w h C C₀ j (Pi.single a.1 1)
    Summable (fun a : I => ‖row a‖) ∧
      HasSum row (shellResidualColumnIntegral tree b w h C C₀ j) := by
  intro C C₀ I row
  let J := Fin (q - tree.toList.length)
  let Γ := torusFirstStepModePeriodLattice T
  let cf (i : J) := shellResidualMarkedColumn tree b w h C C₀ j (Pi.single i 1)
  let f (i : J) (γ : Γ) :=
    scale * physicalTorusOuterFastImage S (left (contractionResidualBlack h i))
      (right (contractionResidualWhite h j)) γ
  have hentry (i : J) : Summable (fun γ => ‖f i γ‖) ∧
      HasSum (f i) (C (contractionResidualBlack h i) (contractionResidualWhite h j)) := by
    have H := physicalTorusOuterFastImage_hasSum S (l (contractionResidualBlack h i))
      (r (contractionResidualWhite h j)) (left (contractionResidualBlack h i))
      (right (contractionResidualWhite h j)) (hl _) (hr _)
    exact ⟨by simpa only [f, norm_mul] using H.1.mul_left ‖scale‖, H.2.mul_left scale⟩
  have habs (i : J) : Summable (fun γ : {γ : Γ // γ ≠ 0} => ‖row (i,γ)‖) := by
    have hi : Function.Injective (Subtype.val : {γ : Γ // γ ≠ 0} → Γ) := Subtype.val_injective
    simpa only [row, f, cf, norm_mul, Function.comp_apply] using
      ((hentry i).1.comp_injective hi).mul_right ‖cf i‖
  have hs : Summable (fun a : I => ‖row a‖) :=
    (summable_prod_of_nonneg (fun a : I => norm_nonneg (row a))).2
      ⟨habs, Summable.of_finite⟩
  refine ⟨hs, ?_⟩
  convert hs.of_norm.hasSum using 1
  rw [hs.of_norm.tsum_prod, tsum_fintype, shellResidualColumnIntegral_eq_sum_entries tree htree]
  apply Finset.sum_congr rfl
  intro i _
  change (C (contractionResidualBlack h i) (contractionResidualWhite h j) -
    f i 0) * cf i = _
  have he := (hentry i).2.summable.tsum_eq_add_tsum_ite 0
  rw [(hentry i).2.tsum_eq] at he
  have hsub : (∑' γ : {γ : Γ // γ ≠ 0}, f i γ.val) =
      C (contractionResidualBlack h i) (contractionResidualWhite h j) - f i 0 := by
    refine (tsum_subtype {γ : Γ | γ ≠ 0} (f i)).trans ?_
    have hind (γ : Γ) : Set.indicator {γ : Γ | γ ≠ 0} (f i) γ =
        if γ = 0 then 0 else f i γ := by
      by_cases hz : γ = 0 <;> simp [Set.indicator, hz]
    rw [tsum_congr hind]
    exact (eq_sub_iff_add_eq').mpr he.symm
  change _ = ∑' c : {γ : Γ // γ ≠ 0}, f i c.val * cf i
  rw [tsum_mul_right, hsub]

end TiltedIsing.Impl.RG.Packet3

