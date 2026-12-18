-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesLocalGauge
public import TiltedIsing.Impl.RG.TorusFirstStepMarkedCofactors
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TiltedIsing.Impl.RG.CorrectGramCutoff
import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import TiltedIsing.Impl.RG.GramHadamardNode
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Signed image expansion within one BBF tree and minor -/

public section
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

open Lozenge

/-- Expand the tree lines and the determinant of the remaining contractions
on one carrier. Each minor column has an independent image index. Its
determinant sign stays in the sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_imageTreeMinor_hasSum {r q : ℕ}
    {I : Fin r → Type*} {J : Fin q → Type*}
    (line : (i : Fin r) → I i → ℂ)
    (A : (j : Fin q) → J j → Fin q → ℂ)
    (hline : ∀ i, Summable (fun p => ‖line i p‖))
    (hA : ∀ i j, Summable (fun p => ‖A j p i‖)) :
    HasSum (fun p : ((i : Fin r) → I i) × ((j : Fin q) → J j) =>
      (∏ i, line i (p.1 i)) * Matrix.det (Matrix.of fun i j => A j (p.2 j) i))
      ((∏ i, ∑' p, line i p) * Matrix.det (Matrix.of fun i j => ∑' p, A j p i)) := by
  classical
  have hl := jetWick_split_product_hasSum line (fun i => ∑' p, line i p) hline
    (fun i => (hline i).of_norm.hasSum)
  have hf : Summable (fun p : (i : Fin r) → I i => ‖∏ i, line i (p i)‖) := by
    simp only [norm_prod]
    exact (jetKernelOneStep_fintype_product_rows (fun i p => ‖line i p‖)
      (fun i => ∑' p, ‖line i p‖) (fun _ _ => norm_nonneg _) hline (fun _ => le_rfl)).1
  simp only [Matrix.det_apply, Matrix.of_apply, Finset.mul_sum]
  apply hasSum_sum
  intro σ _
  have hg := jetWick_split_product_hasSum (fun j p => A j p (σ j))
    (fun j => ∑' p, A j p (σ j)) (fun j => hA (σ j) j)
    (fun j => (hA (σ j) j).of_norm.hasSum)
  have hn : Summable (fun p : (j : Fin q) → J j => ‖∏ j, A j (p j) (σ j)‖) := by
    simp only [norm_prod]
    exact (jetKernelOneStep_fintype_product_rows (fun j p => ‖A j p (σ j)‖)
      (fun j => ∑' p, ‖A j p (σ j)‖) (fun _ _ => norm_nonneg _)
      (fun j => hA (σ j) j) (fun _ => le_rfl)).1
  have h := (hl.mul hg (hf.mul_norm hn).of_norm).const_smul (Equiv.Perm.sign σ)
  simpa only [mul_smul_comm] using h

private theorem image_abs_product_summable {P Q : Type*} (x : P → ℝ) (y : Q → ℝ)
    (hx : Summable x) (hy : Summable y) (hx₀ : ∀ p, 0 ≤ x p) (hy₀ : ∀ q, 0 ≤ y q) :
    Summable (fun p : P × Q => x p.1 * y p.2) := by
  apply (summable_prod_of_nonneg (f := fun p : P × Q => x p.1 * y p.2)
    (fun p => mul_nonneg (hx₀ p.1) (hy₀ p.2))).2
  refine ⟨fun p => hy.mul_left (x p), ?_⟩
  simp only [tsum_mul_left]
  exact hx.mul_right (∑' q, y q)

/-- An absolute majorant inside one tree fibre, taken before summing
over images. Separable nonnegative image weights can be absorbed in the
line entries and minor columns. The bound has a sum over permutations,
so its summability over arbitrarily large minors is a separate estimate. -/
theorem torusFirstStep_imageTreeMinor_absoluteBudget {r q : ℕ}
    {I : Fin r → Type*} {J : Fin q → Type*}
    (line : (i : Fin r) → I i → ℂ)
    (A : (j : Fin q) → J j → Fin q → ℂ)
    (hline : ∀ i, Summable (fun p => ‖line i p‖))
    (hA : ∀ i j, Summable (fun p => ‖A j p i‖)) :
    let mass (p : ((i : Fin r) → I i) × ((j : Fin q) → J j)) :=
      ‖(∏ i, line i (p.1 i)) * Matrix.det (Matrix.of fun i j => A j (p.2 j) i)‖
    Summable mass ∧ (∑' p, mass p) ≤ (∏ i, ∑' p, ‖line i p‖) *
      (∑ σ : Equiv.Perm (Fin q), ∏ j, ∑' p, ‖A j p (σ j)‖) := by
  classical
  intro mass
  let l (p : (i : Fin r) → I i) := ∏ i, ‖line i (p i)‖
  let m (σ : Equiv.Perm (Fin q)) (p : (j : Fin q) → J j) :=
    ∏ j, ‖A j (p j) (σ j)‖
  let b (p : ((i : Fin r) → I i) × ((j : Fin q) → J j)) := ∑ σ, l p.1 * m σ p.2
  have hl := jetKernelOneStep_fintype_product_rows (fun i p => ‖line i p‖)
    (fun i => ∑' p, ‖line i p‖) (fun _ _ => norm_nonneg _) hline (fun _ => le_rfl)
  have hm (σ : Equiv.Perm (Fin q)) := jetKernelOneStep_fintype_product_rows
    (fun j p => ‖A j p (σ j)‖) (fun j => ∑' p, ‖A j p (σ j)‖)
    (fun _ _ => norm_nonneg _) (fun j => hA (σ j) j) (fun _ => le_rfl)
  have hl₀ (p) : 0 ≤ l p := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hm₀ σ p : 0 ≤ m σ p := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hp (σ : Equiv.Perm (Fin q)) :
      Summable (fun p : ((i : Fin r) → I i) × ((j : Fin q) → J j) => l p.1 * m σ p.2) :=
    image_abs_product_summable l (m σ) hl.1 (hm σ).1 hl₀ (hm₀ σ)
  have hb : Summable b := summable_sum fun σ _ => hp σ
  have hle (p : ((i : Fin r) → I i) × ((j : Fin q) → J j)) : mass p ≤ b p := by
    unfold mass b
    rw [norm_mul, norm_prod, ← Finset.mul_sum]
    change l p.1 * ‖Matrix.det (Matrix.of fun i j => A j (p.2 j) i)‖ ≤
      l p.1 * ∑ σ, m σ p.2
    apply mul_le_mul_of_nonneg_left _ (hl₀ p.1)
    rw [Matrix.det_apply']
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro σ _
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      simp [Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
    rw [norm_mul, hsign, one_mul, norm_prod]
    rfl
  have hs := hb.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hb).trans ?_⟩
  unfold b
  rw [Summable.tsum_finsetSum (fun σ _ => hp σ), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  have hsl : Summable l := hl.1
  have hsm : Summable (m σ) := (hm σ).1
  rw [← hsl.tsum_mul_tsum hsm (hp σ)]
  exact mul_le_mul hl.2 (hm σ).2 (tsum_nonneg (hm₀ σ)) (by positivity)

/-- Image coefficient of one physical covariance entry, including the
site gauges and the boundary character of that image. -/
@[expose] noncomputable def torusFirstStepFastPairImage (T : RGTorusShape)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (b w : HexCoord)
    (γ : torusFirstStepModePeriodLattice T) : ℂ :=
  (torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b) *
    ((torusFirstStepOrientationCharacter y)⁻¹ γ.val *
      firstIntegrationFastKernel D.cutoff (torusFirstStepModeCoordinates (w - b) + γ.val))

/-- A physical fast-covariance entry is the sum of its absolute-convergent
image series, in the same gauge as the input pattern identity. -/
theorem torusFirstStep_fastPairImage_hasSum (T : RGTorusShape)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (b w : HexCoord) :
    (Summable (fun γ => ‖torusFirstStepFastPairImage T D y b w γ‖)) ∧
    HasSum (torusFirstStepFastPairImage T D y b w)
      (torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D.cutoff y
        ((w - b : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) := by
  obtain ⟨a, ha, hfast⟩ :=
    firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  have h₀ : Summable (fun x => ‖firstIntegrationFastKernel D.cutoff x‖) := by
    exact hfast.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => by
      apply le_mul_of_one_le_left (norm_nonneg _)
      apply Real.one_le_exp
      exact mul_nonneg ha.le (Real.sqrt_nonneg _)
  have hshift := h₀.comp_injective
    (i := fun γ : torusFirstStepModePeriodLattice T => torusFirstStepModeCoordinates (w - b) + γ.val)
    (fun _ _ h => Subtype.ext (add_left_cancel h))
  have hτ (γ : torusFirstStepModePeriodLattice T) :
      ‖(torusFirstStepOrientationCharacter y)⁻¹ γ.val‖ = 1 := by
    exact torusFirstStepOrientationCharacter_norm y (-γ.val)
  have hs : Summable (fun γ => ‖torusFirstStepFastPairImage T D y b w γ‖) := by
    simpa only [torusFirstStepFastPairImage, Function.comp_def, norm_mul, hτ, one_mul] using
      ((hshift.mul_left ‖torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b‖))
  refine ⟨hs, ?_⟩
  apply hs.of_norm.hasSum_iff.mpr
  rw [torusFirstTrees_actualFastPair_eq_gaugedLocalImage]
  simp only [torusFirstStepFastPairImage, firstStepTwistedImageSum,
    AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply, tsum_mul_left]

/-- In a bounded lift the actual fast pair differs from its zero image
by an exponentially small remainder. The bound depends on the gap
between the displacement bound and the shortest period and is uniform
in the twist (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_fastPairImage_sub_principal_le (D : TorusFirstStepCutoff) :
    ∃ a : ℝ, 0 < a ∧ ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (b w : HexCoord)
      (B L : ℝ), 0 ≤ B → 0 ≤ L →
      (∀ γ : torusFirstStepModePeriodLattice T, γ ≠ 0 →
        B + L ≤ momentumNorm (γ.val.1, γ.val.2)) →
      momentumNorm ((torusFirstStepModeCoordinates (w - b)).1,
        (torusFirstStepModeCoordinates (w - b)).2) ≤ B →
      ‖torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D.cutoff y
        ((w - b : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) -
          torusFirstStepFastPairImage T D y b w 0‖ ≤
        Real.exp (-a * Real.sqrt L) *
          firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff) := by
  obtain ⟨a, ha, hf⟩ :=
    firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  refine ⟨a, ha, ?_⟩
  intro T y b w B L hB hL hperiod hx
  let Γ := torusFirstStepModePeriodLattice T
  let τ := ((torusFirstStepOrientationCharacter y)⁻¹).compAddMonoidHom Γ.subtype
  let G := torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b
  let x := torusFirstStepModeCoordinates (w - b)
  let f := firstIntegrationFastKernel D.cutoff
  have hmode : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hG : ‖G‖ = 1 := by
    simp only [G, torusFirstTreesWhiteSiteGauge, torusFirstTreesBlackSiteGauge,
      norm_mul, norm_inv, torusFirstStepOrientationCharacter_norm, hmode, inv_one, one_mul]
  have hτ (γ : Γ) : ‖τ γ‖ = 1 := torusFirstStepOrientationCharacter_norm y (-γ.val)
  have hsum : Summable (fun γ : Γ => τ γ * f (x + γ.val)) := by
    have hg := (torusFirstStep_fastPairImage_hasSum T D y b w).1
    change Summable (fun γ : Γ => ‖G * (τ γ * f (x + γ.val))‖) at hg
    apply Summable.of_norm
    simpa only [norm_mul, hG, one_mul] using hg
  have hzero : torusFirstStepFastPairImage T D y b w 0 = G * f x := by
    change G * ((torusFirstStepOrientationCharacter y)⁻¹ (0 : HexCoord) * f (x + 0)) = _
    rw [AddChar.map_zero_eq_one, one_mul, add_zero]
  rw [torusFirstTrees_actualFastPair_eq_gaugedLocalImage, hzero]
  change ‖G * firstStepTwistedImageSum Γ τ f x - G * f x‖ ≤ _
  rw [← mul_sub, norm_mul, hG, one_mul,
    firstStepTwistedImageSum_sub_eq_remainder Γ τ f x hsum]
  exact firstStepImageRemainder_norm_le Γ τ hτ f a B L ha hB hL hf hperiod x hx

/-- A tree-line factor times its remaining fast minor, evaluated on
physical lifts, is the sum of the corresponding image-indexed factors. -/
theorem torusFirstStep_actualFastTreeMinor_hasSum (T : RGTorusShape)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) {r q : ℕ}
    (b w : Fin r → HexCoord) (bm wm : Fin q → HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let g (x z : HexCoord) := torusFirstStepModeGauge y *
      torusFirstStepActualFastPhysicalValue D.cutoff y
        ((z - x : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)
    HasSum (fun p : (Fin r → Γ) × (Fin q → Γ) =>
      (∏ i, torusFirstStepFastPairImage T D y (b i) (w i) (p.1 i)) *
        Matrix.det (Matrix.of fun i j => torusFirstStepFastPairImage T D y (bm j) (wm i) (p.2 j)))
      ((∏ i, g (b i) (w i)) * Matrix.det (Matrix.of fun i j => g (bm j) (wm i))) := by
  intro Γ g
  let f := torusFirstStepFastPairImage T D y
  have h (x z) := torusFirstStep_fastPairImage_hasSum T D y x z
  have he (x z) : (∑' p, f x z p) = g x z := (h x z).2.tsum_eq
  simpa only [he] using torusFirstStep_imageTreeMinor_hasSum
    (fun i => f (b i) (w i)) (fun j p i => f (bm j) (wm i) p)
    (fun i => (h (b i) (w i)).1) (fun i j => (h (bm j) (wm i)).1)

/-- The actual signed fast tree and its minor are absolutely summable
over their image variables at fixed contraction sizes. This bound keeps
the matrix minor intact in each image term. -/
theorem torusFirstStep_actualFastTreeMinor_absoluteBudget (T : RGTorusShape)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) {r q : ℕ}
    (b w : Fin r → HexCoord) (bm wm : Fin q → HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let f := torusFirstStepFastPairImage T D y
    let mass (p : (Fin r → Γ) × (Fin q → Γ)) :=
      ‖(∏ i, f (b i) (w i) (p.1 i)) *
        Matrix.det (Matrix.of fun i j => f (bm j) (wm i) (p.2 j))‖
    Summable mass ∧ (∑' p, mass p) ≤ (∏ i, ∑' γ, ‖f (b i) (w i) γ‖) *
      (∑ σ : Equiv.Perm (Fin q), ∏ j, ∑' γ, ‖f (bm j) (wm (σ j)) γ‖) := by
  intro Γ f mass
  exact torusFirstStep_imageTreeMinor_absoluteBudget
    (fun i => f (b i) (w i)) (fun j γ i => f (bm j) (wm i) γ)
    (fun i => (torusFirstStep_fastPairImage_hasSum T D y (b i) (w i)).1)
    (fun i j => (torusFirstStep_fastPairImage_hasSum T D y (bm j) (wm i)).1)

/-- The cofactor pays each surviving Gram slot separately. This keeps
the distinct interior and exceptional column bounds of a selected fat
patch when interpolating between planar and torus covariances. -/
theorem torusFirstStep_interpolatedCofactor_le_of_slotGram
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (u v : Fin (n + 1) → H) (u' v' : Fin (n + 1) → E)
    (R S : Fin (n + 1) → ℝ)
    (hu : ∀ i, ‖u i‖ ≤ R i) (hv : ∀ j, ‖v j‖ ≤ S j)
    (hu' : ∀ i, ‖u' i‖ ≤ R i) (hv' : ∀ j, ‖v' j‖ ≤ S j)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : Fin (n + 1)) :
    let M := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
    let M' := Matrix.of fun i j => ⟪u' i, v' j⟫_ℂ
    ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤
      (∏ k, R (i.succAbove k)) * ∏ k, S (j.succAbove k) := by
  intro M M'
  let blend (x : H) (y : E) :=
    WithLp.toLp 2 ((Real.sqrt (1 - t) : ℂ) • x, (Real.sqrt t : ℂ) • y)
  have h₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hblend (x : H) (y : E) (R : ℝ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖blend x y‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg x).trans hx)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(Real.sqrt (1 - t) : ℂ) • x‖ ^ 2 + ‖(Real.sqrt t : ℂ) • y‖ ^ 2 ≤ R ^ 2
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h₀, Real.sq_sqrt ht.1]
    have hx' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) h₀
    have hy' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 2) ht.1
    calc
      _ ≤ (1 - t) * R ^ 2 + t * R ^ 2 := add_le_add hx' hy'
      _ = _ := by ring
  have hinner (x z : H) (y w : E) :
      ⟪blend x y, blend z w⟫_ℂ =
        ⟪x, z⟫_ℂ + (t : ℂ) * (⟪y, w⟫_ℂ - ⟪x, z⟫_ℂ) := by
    simp only [blend, WithLp.prod_inner_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← pow_two, ← Complex.ofReal_pow,
      Real.sq_sqrt h₀, Real.sq_sqrt ht.1, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  let a (k : Fin n) := blend (u (i.succAbove k)) (u' (i.succAbove k))
  let b (k : Fin n) := blend (v (j.succAbove k)) (v' (j.succAbove k))
  have he : (M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove =
      Matrix.of (fun k l => ⟪a k, b l⟫_ℂ) := by
    ext k l
    simp only [M, M', a, b, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.of_apply, smul_eq_mul, hinner]
  rw [he]
  have ha k : ‖a k‖ ≤ R (i.succAbove k) := hblend _ _ _ (hu _) (hu' _)
  have hb k : ‖b k‖ ≤ S (j.succAbove k) := hblend _ _ _ (hv _) (hv' _)
  calc
    _ ≤ (∏ k, ‖a k‖) * ∏ l, ‖b l‖ := gramHadamardNode n a b
    _ ≤ _ :=
      mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ha k)
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hb k)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_nonneg fun k _ => (norm_nonneg _).trans (hu (i.succAbove k)))

/-- The straight interpolation between the planar and torus Gram
matrices preserves their common vector bound. Every marked-entry
cofactor uses only the remaining rows and columns (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_interpolatedCofactor_le_of_gram
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (u v : Fin (n + 1) → H) (u' v' : Fin (n + 1) → E)
    (R : ℝ) (hR : 0 ≤ R)
    (hu : ∀ i, ‖u i‖ ≤ R) (hv : ∀ j, ‖v j‖ ≤ R)
    (hu' : ∀ i, ‖u' i‖ ≤ R) (hv' : ∀ j, ‖v' j‖ ≤ R)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : Fin (n + 1)) :
    let M := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
    let M' := Matrix.of fun i j => ⟪u' i, v' j⟫_ℂ
    ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤
      R ^ (2 * n) := by
  clear hR
  simpa [← pow_add, two_mul] using
    torusFirstStep_interpolatedCofactor_le_of_slotGram u v u' v' (fun _ => R) (fun _ => R)
      hu hv hu' hv' t ht i j

/-- For a bounded common lift, compare the actual twisted-grid fast
minor with the planar minor by marking one nonprincipal image. The
marked family retains the cofactor determinant throughout and pays
only the squared number of choices of the marked entry
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_fastGridMinor_markedComparison (D : TorusFirstStepCutoff) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (q : ℕ)
        (x z : Fin (q + 1) → HexCoord) (B L : ℝ), 0 ≤ B → 0 ≤ L →
      (∀ γ : torusFirstStepModePeriodLattice T, γ ≠ 0 →
        B + L ≤ momentumNorm (γ.val.1, γ.val.2)) →
      (∀ i j, momentumNorm ((x j - z i).1, (x j - z i).2) ≤ B) →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := (torusFirstStepOrientationCharacter y)⁻¹
      let M := Matrix.of (fun i j => firstIntegrationFastKernel D.cutoff (x j - z i))
      let M' := Matrix.of (fun i j => torusFirstStepFastGridCovariance D.cutoff Γ τ (x j) (z i))
      let A := fun t : ℝ => M + (t : ℂ) • (M' - M)
      let mark := fun (t : ℝ) (i j : Fin (q + 1)) => jetGramEntryMark (A t) (M' - M) i j
      M'.det - M.det = (∫ t in (0 : ℝ)..1, ∑ j, ∑ i, mark t i j) ∧
        (∑ j, ∑ i, ∫ t in (0 : ℝ)..1, ‖mark t i j‖) ≤
          R ^ (2 * q) * ((q : ℝ) + 1) ^ 2 *
            (Real.exp (-a * Real.sqrt L) *
              firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff)) := by
  obtain ⟨a, ha, hf⟩ :=
    firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  obtain ⟨C, hC, htorus⟩ := torusFirstStep_torusGram_node D.cutoff
  obtain ⟨u, v, hplanar, hu, hv⟩ := correctGramFastKernel_gram D.cutoff
  let R := Real.sqrt (max C (1 + fatPatternGramConstant D.cutoff.weights))
  have hR : 0 < R := Real.sqrt_pos.mpr (hC.trans_le (le_max_left _ _))
  refine ⟨a, R, ha, hR, ?_⟩
  intro T y q x z B L hB hL hperiod hdist Γ τ M M' A mark
  have hτ (p : HexCoord) : ‖τ p‖ = 1 := torusFirstStepOrientationCharacter_norm y (-p)
  obtain ⟨u', v', hgram, hu', hv', _⟩ := htorus Γ τ hτ
  have h₁ : M = Matrix.of (fun i j => ⟪u (z i), v (x j)⟫_ℂ) := by
    ext i j
    exact (hplanar (x j) (z i)).symm
  have h₂ : M' = Matrix.of (fun i j => ⟪u' (z i), v' (x j)⟫_ℂ) := by
    ext i j
    exact hgram (x j) (z i)
  have hbound t (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : Fin (q + 1)) :
      ‖((A t).submatrix i.succAbove j.succAbove).det‖ ≤ R ^ (2 * q) := by
    dsimp only [A]
    rw [h₁, h₂]
    exact torusFirstStep_interpolatedCofactor_le_of_gram (u ∘ z) (v ∘ x) (u' ∘ z) (v' ∘ x)
      R hR.le
      (fun k => (hu (z k)).trans (Real.sqrt_le_sqrt (le_max_right _ _)))
      (fun k => (hv (x k)).trans (Real.sqrt_le_sqrt (le_max_right _ _)))
      (fun k => (Real.le_sqrt (norm_nonneg _) (hC.le.trans (le_max_left _ _))).mpr
        ((hu' (z k)).trans (le_max_left _ _)))
      (fun k => (Real.le_sqrt (norm_nonneg _) (hC.le.trans (le_max_left _ _))).mpr
        ((hv' (x k)).trans (le_max_left _ _))) t ht i j
  let f := firstIntegrationFastKernel D.cutoff
  let W := Real.exp (-a * Real.sqrt L) * firstStepPlanarWeightedNorm a f
  have hf₀ : Summable (fun p => ‖f p‖) := by
    exact hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  have hentry (i j : Fin (q + 1)) : ‖(M' - M) i j‖ ≤ W := by
    change ‖torusFirstStepFastGridCovariance D.cutoff Γ τ (x j) (z i) - f (x j - z i)‖ ≤ W
    rw [firstStepFastGridCovariance_eq_image D.cutoff Γ τ hτ D.insideFourierBoundary hf₀,
      infraredTorusImageCovariance_sub_eq_firstStepImageRemainder]
    · exact firstStepImageRemainder_norm_le Γ (τ.compAddMonoidHom Γ.subtype)
        (fun γ => hτ γ.val) f a B L ha hB hL hf hperiod _ (hdist i j)
    · apply Summable.of_norm
      simpa only [norm_mul, hτ, one_mul, Function.comp_def] using
        hf₀.comp_injective (i := fun γ : Γ => x j - z i + γ.val)
          (fun _ _ he => Subtype.ext (add_left_cancel he))
  obtain ⟨heq, hmass⟩ := torusFirstStep_markedCofactors_difference M M' (R ^ (2 * q)) hbound
  refine ⟨heq, hmass.trans ?_⟩
  calc
    _ ≤ R ^ (2 * q) * ∑ j : Fin (q + 1), ∑ _i : Fin (q + 1), W :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun i _ => hentry i j) (by positivity)
    _ = _ := by simp [pow_two, W]; ring

end TiltedIsing.Impl.RG
