-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowNativeGram
public import TiltedIsing.Impl.RG.FirstTreesGram
public import TiltedIsing.Impl.RG.JetKernelOneStepHistoryWickCount
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import Mathlib.Tactic

/-! # Generic BBF coefficient estimate from a native Gram bound

The selected log coefficient is estimated by its actual signed tree sum.
The residual determinant is controlled by the Gram representation, while
the contracted covariances and the surviving exterior coordinate remain
visible in the positive sum (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

private theorem firstTreeResidualGramWeight_le_pow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q r : ℕ} (u v : Fin q → H) (h : ContractionHistory q r)
    (R : ℝ) (hR : 0 ≤ R)
    (hu : ∀ i, ‖u i‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ R) :
    firstTreeResidualGramWeight u v h ≤ R ^ (2 * (q - r)) := by
  unfold firstTreeResidualGramWeight
  calc
    _ ≤ (∏ _i : Fin (q - r), R) *
        ∏ _j : Fin (q - r), R :=
      mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hu _))
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv _))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => hR)
    _ = _ := by simp [← pow_add, two_mul]

/-- A general covariance Gram representation bounds the actual marked
coefficient by its finite positive BBF sum. This preserves the contraction
products and the exterior coefficient, so later estimates can use the
actual native covariance and retained wedge. -/
theorem gaussianMarkedTreeCoefficient_norm_le_of_gramMajorant
    {V : Type*} [Fintype V] [LinearOrder V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin q) (Fin q) ℂ)
    (u v : Fin q → H) (hgram : ∀ i j, C i j = ⟪u i, v j⟫_ℂ)
    (R : ℝ) (hR : 0 ≤ R)
    (hu : ∀ i, ‖u i‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ R)
    (externalMonomial : Finset (Fin (2*d))) :
    ‖gaussianMarkedTreeCoefficient a id id e C externalMonomial‖ ≤
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          (‖contractionCovarianceProduct C h‖ *
            R ^ (2 * (q - S.toList.length))) *
              ‖(monomialBasis d).coord externalMonomial
                (ExteriorAlgebra.ιMulti ℂ t e)‖ := by
  classical
  have hwick : ‖a.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  unfold gaussianMarkedTreeCoefficient
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  have hsign : ‖(contractionHistorySign h : ℂ)‖ = 1 :=
    firstTree_unitSign_norm (contractionHistorySign h)
  have hC : C = fun i j => ⟪u i, v j⟫_ℂ := by
    ext i j
    exact hgram i j
  have hres :
      ‖∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex C s h).det‖ ≤
      R ^ (2 * (q - S.toList.length)) := by
    have hres' := (firstTreeResidualIntegral_le S a.blackVertex a.whiteVertex u v h).trans
      (firstTreeResidualGramWeight_le_pow u v h R hR hu hv)
    rw [← hC] at hres'
    exact hres'
  simp only [Matrix.submatrix_id_id, map_smul, norm_smul, norm_mul, hwick,
    hsign, mul_one, one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left hres (norm_nonneg _)

end TiltedIsing.Impl.RG

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Weak51.FiniteWindow
open scoped BigOperators InnerProductSpace MvPowerSeries

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open Grassmann

/-- The selected source-free logarithmic density on the exact finite-window
cutoff and ordered position carrier (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
@[expose] noncomputable def nativeWindowSourceFreeSelectionDensity (w : Window) (r f : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r 0 f}) (o : Slots f 0)
    (x : ReferenceUVBarePositions r 0) : ℂ :=
  let a := referenceUV_bareSelectedCoefficient w.L
    (referenceUV_gaussianTorusPotential w.L) (Fin.elim0) s o
  let C := Matrix.of fun i k =>
    if a.blackChirality i = a.whiteChirality k then
      nativeLine w (a.blackChirality i) (a.blackPosition x i - a.whitePosition x k)
    else 0
  (monomialBasis a.probeSize).coord a.monomial
    ((MvPowerSeries.coeff (referenceUV_labelIndex
      (Finset.univ : Finset (Fin r)))
      (referenceUV_finiteLog r
        (referenceUV_gaussianPartitionSeries C
          (a.occurrences.insertion
            (gaussianPhysicalSourceVectors id id (a.retainedProbes x)))
          (a.occurrences.insertion_parityMap _ a.evenWords) - 1)) :
            Grassmann.Algebra.even a.probeSize) : Grassmann.Algebra a.probeSize)

private theorem sourceFreeCoordCastBlackWedge {t f : ℕ} (h : t = f) :
    (monomialBasis f).coord
        (Finset.univ.image (fun i : Fin f => i.castLE (by omega)))
      (ExteriorAlgebra.ιMulti ℂ t (fun i => blackVector (Fin.cast h i))) = 1 := by
  subst t
  let e : Fin f ↪o Fin (2*f) := OrderEmbedding.ofStrictMono
    (fun i : Fin f => i.castLE (by omega)) (fun _ _ h => h)
  let u : Finset (Fin (2*f)) := Finset.univ.image e
  have hu : u.card = f := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have he : u.orderEmbOfFin hu = e :=
    (Finset.orderEmbOfFin_unique' hu
      (fun i => Finset.mem_image_of_mem e (Finset.mem_univ i))).symm
  have hm : monomialBasis f u = ExteriorAlgebra.ιMulti ℂ f blackVector := by
    change (Pi.basisFun ℂ (Fin (2*f))).ExteriorAlgebra u = _
    rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2*f))) hu,
      ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    change ExteriorAlgebra.ιMulti ℂ f
      (⇑(Pi.basisFun ℂ (Fin (2*f))) ∘ ⇑(u.orderEmbOfFin hu)) = _
    rw [he]
    congr 1
    funext i
    rw [Function.comp_apply, Pi.basisFun_apply]
    rfl
  change (monomialBasis f).coord u (ExteriorAlgebra.ιMulti ℂ f blackVector) = 1
  rw [← hm]
  simp

private theorem sourceFreeSelectedWedge {r f : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (s : {s // s ∈ referenceUV_bareSelections r 0 f}) (o : Slots f 0)
    (x : ReferenceUVBarePositions r 0) :
    let A := referenceUV_bareSelectedCoefficient L v (Fin.elim0) s o
    (monomialBasis A.probeSize).coord A.monomial
      (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x)) = 1 := by
  exact sourceFreeCoordCastBlackWedge (Finset.mem_filter.mp s.property).2.2

private theorem contractionCovarianceProduct_norm_le_of_entries
    {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hC : ∀ i j, ‖C i j‖ ≤ R ^ 2) {n : ℕ} (h : ContractionHistory m n) :
    ‖contractionCovarianceProduct C h‖ ≤ R ^ (2*n) := by
  induction n generalizing m with
  | zero => simp [contractionCovarianceProduct]
  | succ n ih =>
    cases m with
    | zero => exact h.elim
    | succ m =>
      rcases h with ⟨i, j, h⟩
      simp only [contractionCovarianceProduct, norm_mul]
      have hsub : ∀ i' j', ‖(C.submatrix i.succAbove j.succAbove) i' j'‖ ≤ R ^ 2 :=
        fun i' j' => hC (i.succAbove i') (j.succAbove j')
      have htail := ih (C.submatrix i.succAbove j.succAbove) hsub h
      calc
        ‖C i j‖ * ‖contractionCovarianceProduct
            (C.submatrix i.succAbove j.succAbove) h‖ ≤ R ^ 2 * R ^ (2*n) :=
          mul_le_mul (hC i j) htail (norm_nonneg _) (by positivity)
        _ = R ^ (2*(n+1)) := by rw [← pow_add]; congr 1; omega

/-- The source-free selected logarithmic density has the square-free
factorial majorant required by the finite-window coefficient bridge.
The bound is uniform in the selected insertion, anchor, and position;
its constant may depend on the fixed window (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem nativeWindowSourceFreeSelectionDensity_norm_le_factorial_pow (w : Window) :
    ∃ D : NNReal, 1 ≤ D ∧ ∀ (r f : ℕ),
      2 ≤ r → ∀ (s : {s // s ∈ referenceUV_bareSelections r 0 f})
        (o : Slots f 0) (x : ReferenceUVBarePositions r 0),
        ‖nativeWindowSourceFreeSelectionDensity w r f s o x‖ ≤
          (r.factorial : ℝ) * (D : ℝ)^r := by
  classical
  obtain ⟨R, hR, Ufield, Vfield, hnorm, hgramNative⟩ := nativeLine_has_uniform_gram_bound w
  let D : NNReal := ⟨256 * R^4, by positivity⟩
  have hD : 1 ≤ D := by
    apply NNReal.coe_le_coe.mpr
    change (1 : ℝ) ≤ 256 * R^4
    have hfour : 1 ≤ R^4 := one_le_pow₀ hR
    nlinarith
  refine ⟨D, hD, ?_⟩
  intro r f hr s o x
  let a := referenceUV_bareSelectedCoefficient w.L
    (referenceUV_gaussianTorusPotential w.L) (Fin.elim0) s o
  let C : Matrix (Fin a.contractedPairs) (Fin a.contractedPairs) ℂ := Matrix.of fun i k =>
    if a.blackChirality i = a.whiteChirality k then
      nativeLine w (a.blackChirality i) (a.blackPosition x i - a.whitePosition x k)
    else 0
  let U : Fin a.contractedPairs → EuclideanSpace ℂ
      (Fin (irDim (gmt20NativeUVRadius (w.M : ℤ)) w.L)) :=
    fun i => Ufield (a.blackChirality i) (a.blackPosition x i)
  let V : Fin a.contractedPairs → EuclideanSpace ℂ
      (Fin (irDim (gmt20NativeUVRadius (w.M : ℤ)) w.L)) :=
    fun i => Vfield (a.whiteChirality i) (a.whitePosition x i)
  have hu : ∀ i, ‖U i‖ ≤ R := fun i => (hnorm _ _).1
  have hv : ∀ i, ‖V i‖ ≤ R := fun i => (hnorm _ _).2
  have hgram : ∀ i k, C i k = ⟪U i, V k⟫_ℂ := by
    intro i k
    dsimp [C, U, V]
    simpa using hgramNative (a.blackChirality i) (a.whiteChirality k)
      (a.blackPosition x i) (a.whitePosition x k)
  have hC : ∀ i k, ‖C i k‖ ≤ R^2 := by
    intro i k
    rw [hgram]
    have hUi : ‖U i‖ ≤ R^1 := by simpa using hu i
    have hVk : ‖V k‖ ≤ R^1 := by simpa using hv k
    calc
      ‖⟪U i, V k⟫_ℂ‖ ≤ ‖U i‖ * ‖V k‖ := norm_inner_le_norm _ _
      _ ≤ R^1 * R^1 := mul_le_mul hUi hVk (norm_nonneg _) (by linarith)
      _ = R^2 := by norm_num [pow_succ]
  have hcount := referenceUV_bareSelectedCoefficient_count w.L
    (referenceUV_gaussianTorusPotential w.L) (Fin.elim0) s o
  have ham : 2*a.contractedPairs + f = 4*r := by
    simpa [a] using hcount
  have hpair : a.contractedPairs ≤ 2*r := by omega
  have hcoord : ‖(monomialBasis a.probeSize).coord a.monomial
      (ExteriorAlgebra.ιMulti ℂ a.retainedSlots (a.retainedProbes x))‖ = 1 := by
    rw [show (monomialBasis a.probeSize).coord a.monomial
      (ExteriorAlgebra.ιMulti ℂ a.retainedSlots (a.retainedProbes x)) = 1 from
        sourceFreeSelectedWedge w.L (referenceUV_gaussianTorusPotential w.L) s o x]
    simp
  have hpoint : nativeWindowSourceFreeSelectionDensity w r f s o x =
      gaussianMarkedTreeCoefficient a.occurrences id id (a.retainedProbes x) C a.monomial := by
    letI : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
    simpa only [nativeWindowSourceFreeSelectionDensity, a, C, Fintype.card_fin,
      Nat.add_zero] using
      (referenceUV_gaussianPartitionSeries_log_eq_markedTree
        a.occurrences id id (a.retainedProbes x) C a.evenWords a.monomial)
  have hmajor := gaussianMarkedTreeCoefficient_norm_le_of_gramMajorant
    a.occurrences (a.retainedProbes x) C U V hgram R (by linarith) hu hv a.monomial
  have hterm {S : Finset (ForestPair (Fin r))} (hS : S ∈ wickSpanningTrees)
      {H : ContractionHistory a.contractedPairs S.toList.length}
      (hH : H ∈ compatibleContractionHistories S.toList a.occurrences.blackVertex
        a.occurrences.whiteVertex) :
      (‖contractionCovarianceProduct C H‖ * R ^ (2*(a.contractedPairs-S.toList.length))) *
        ‖(monomialBasis a.probeSize).coord a.monomial
          (ExteriorAlgebra.ιMulti ℂ a.retainedSlots (a.retainedProbes x))‖ ≤ R^(2*a.contractedPairs) := by
    have hl := contractionHistory_le H
    rw [hcoord]
    simp only [mul_one]
    have hprod := contractionCovarianceProduct_norm_le_of_entries C R (by linarith) hC H
    calc
      ‖contractionCovarianceProduct C H‖ * R ^ (2*(a.contractedPairs-S.toList.length)) ≤
          R^(2*S.toList.length) * R^(2*(a.contractedPairs-S.toList.length)) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = R^(2*a.contractedPairs) := by
        rw [← pow_add]
        congr 1
        omega
  have hsumTerm :
      (∑ S ∈ wickSpanningTrees (V := Fin r),
        ∑ H ∈ compatibleContractionHistories S.toList a.occurrences.blackVertex
            a.occurrences.whiteVertex,
          (‖contractionCovarianceProduct C H‖ *
            R^(2*(a.contractedPairs-S.toList.length))) *
              ‖(monomialBasis a.probeSize).coord a.monomial
                (ExteriorAlgebra.ιMulti ℂ a.retainedSlots (a.retainedProbes x))‖) ≤
      ((∑ S ∈ wickSpanningTrees (V := Fin r),
        (compatibleContractionHistories S.toList a.occurrences.blackVertex
          a.occurrences.whiteVertex).card : ℕ) : ℝ) * R^(2*a.contractedPairs) := by
    calc
      _ ≤ ∑ S ∈ wickSpanningTrees (V := Fin r),
          ∑ H ∈ compatibleContractionHistories S.toList a.occurrences.blackVertex
              a.occurrences.whiteVertex, R^(2*a.contractedPairs) := by
        apply Finset.sum_le_sum
        intro S hS
        apply Finset.sum_le_sum
        intro H hH
        exact hterm hS hH
      _ = ∑ S ∈ wickSpanningTrees (V := Fin r),
          ((compatibleContractionHistories S.toList a.occurrences.blackVertex
            a.occurrences.whiteVertex).card : ℝ) * R^(2*a.contractedPairs) := by
        apply Finset.sum_congr rfl
        intro S hS
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [Nat.cast_sum, Finset.sum_mul]
  let owner : Fin a.contractedPairs ⊕ Fin a.contractedPairs → Fin r :=
    Sum.elim a.occurrences.blackVertex a.occurrences.whiteVertex
  let cap (i : Fin r) := Nat.card {j : Fin a.contractedPairs ⊕ Fin a.contractedPairs // owner j = i}
  have hcap : ∑ i : Fin r, cap i = 2*a.contractedPairs := by
    have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv owner)
    have hcard' : ∑ i : Fin r, cap i = a.contractedPairs + a.contractedPairs := by
      simpa [cap, owner, Nat.card_eq_fintype_card, Fintype.card_sigma,
        Fintype.card_sum, Fintype.card_fin] using hcard
    omega
  have hprod : ∏ i : Fin r, (4:ℕ)^(cap i) = 4^(2*a.contractedPairs) := by
    rw [Finset.prod_pow_eq_pow_sum, hcap]
  have hhist := jetKernelOneStep_wick_histories_sum_le_assigned
    a.occurrences.blackVertex a.occurrences.whiteVertex
  let assigned := JetKernelOneStepAssignedWickTrees cap
  have hreserve := referenceUV_wickTree_assignments_four_vertex_reserve cap hr
  have hnat :
      (∑ S ∈ wickSpanningTrees (V := Fin r),
        (compatibleContractionHistories S.toList a.occurrences.blackVertex
          a.occurrences.whiteVertex).card) ≤ (r-2).factorial * 4^(2*a.contractedPairs) := by
    have hpow : 1 ≤ (4:ℕ)^r := by exact Nat.one_le_pow' r 3
    have hmul : Nat.card (JetKernelOneStepAssignedWickTrees cap) ≤
        (r-2).factorial * ∏ i, (4:ℕ)^(cap i) := by
      calc
        _ ≤ (4:ℕ)^r * Nat.card (JetKernelOneStepAssignedWickTrees cap) := by
          have h := Nat.mul_le_mul_right
            (Nat.card (JetKernelOneStepAssignedWickTrees cap)) hpow
          simpa using h
        _ ≤ _ := hreserve
    have hbase := hhist.trans hmul
    rw [hprod] at hbase
    exact hbase
  have hrealCount :
      ((∑ S ∈ wickSpanningTrees (V := Fin r),
        (compatibleContractionHistories S.toList a.occurrences.blackVertex
          a.occurrences.whiteVertex).card : ℕ) : ℝ) ≤
        ((r-2).factorial : ℝ) * (4:ℝ)^(2*a.contractedPairs) := by
    exact_mod_cast hnat
  have hreal : ‖nativeWindowSourceFreeSelectionDensity w r f s o x‖ ≤
      ((r-2).factorial : ℝ) * (4:ℝ)^(2*a.contractedPairs) * R^(2*a.contractedPairs) := by
    calc
      _ = ‖gaussianMarkedTreeCoefficient a.occurrences id id (a.retainedProbes x)
          C a.monomial‖ := by rw [hpoint]
      _ ≤ (∑ S ∈ wickSpanningTrees (V := Fin r),
        ∑ H ∈ compatibleContractionHistories S.toList a.occurrences.blackVertex
          a.occurrences.whiteVertex,
          (‖contractionCovarianceProduct C H‖ * R^(2*(a.contractedPairs-S.toList.length))) *
            ‖(monomialBasis a.probeSize).coord a.monomial
              (ExteriorAlgebra.ιMulti ℂ a.retainedSlots (a.retainedProbes x))‖) := hmajor
      _ ≤ ((∑ S ∈ wickSpanningTrees (V := Fin r),
        (compatibleContractionHistories S.toList a.occurrences.blackVertex
          a.occurrences.whiteVertex).card : ℕ) : ℝ) * R^(2*a.contractedPairs) := hsumTerm
      _ ≤ ((r-2).factorial : ℝ) * (4:ℝ)^(2*a.contractedPairs) * R^(2*a.contractedPairs) := by
        exact mul_le_mul_of_nonneg_right hrealCount (by positivity)
  have hRpow : R^(2*a.contractedPairs) ≤ R^(4*r) := by
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have h4R : (4:ℝ)^(2*a.contractedPairs) * R^(2*a.contractedPairs) ≤
      (4:ℝ)^(4*r) * R^(4*r) := by
    have hpair' : 2*a.contractedPairs ≤ 4*r := by omega
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hpair')
      (hRpow) (by positivity) (by positivity)
  have hfinal :
      ((r-2).factorial : ℝ) * (4:ℝ)^(4*r) * R^(4*r) ≤
        (r.factorial : ℝ) * (D : ℝ)^r := by
    dsimp [D]
    have hfac : ((r-2).factorial : ℝ) ≤ (r.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : r-2 ≤ r)
    have hpow : (4:ℝ)^(4*r) * R^(4*r) = (256*R^4)^r := by
      calc
        _ = ((4:ℝ)^4)^r * (R^4)^r := by rw [pow_mul, pow_mul]
        _ = ((4:ℝ)^4 * R^4)^r := by rw [mul_pow]
        _ = _ := by norm_num
    calc
      _ = ((r-2).factorial : ℝ) * (256*R^4)^r := by rw [mul_assoc, hpow]
      _ ≤ (r.factorial : ℝ) * (256*R^4)^r :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
  exact hreal.trans <| (by
    calc
      _ = ((r-2).factorial : ℝ) *
          ((4:ℝ)^(2*a.contractedPairs) * R^(2*a.contractedPairs)) := by ring
      _ ≤ ((r-2).factorial : ℝ) * ((4:ℝ)^(4*r) * R^(4*r)) :=
        mul_le_mul_of_nonneg_left h4R (by positivity)
      _ = ((r-2).factorial : ℝ) * (4:ℝ)^(4*r) * R^(4*r) := by ring
      _ ≤ (r.factorial : ℝ) * (D : ℝ)^r := hfinal)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
