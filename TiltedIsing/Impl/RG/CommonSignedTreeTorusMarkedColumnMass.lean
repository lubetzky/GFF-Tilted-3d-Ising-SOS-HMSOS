-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusResidualColumns
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedResidualReserve
import TiltedIsing.Impl.RG.ShortMemoryDeterminantDerivative
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksDegreeReserve
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWeights
import TiltedIsing.Impl.RG.TruncatedExpectationGramInterpolation
import Mathlib.Tactic

/-! # Absolute mass of the distinguished shell residual columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory
open scoped BigOperators InnerProductSpace TensorProduct

/-- In column order, the principal entries precede the first changed
column and the full entries follow it. The middle column retains
its signed change inside the determinant. -/
@[expose] noncomputable def shellFirstResidualColumn {n : ℕ}
    (full principal : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i k => if k < j then principal i k else if k = j then full i k - principal i k else full i k

/-- The mixed unmarked columns can use the direct sum of the two
Gram spaces. Each cofactor then costs at most `(√2)^d`, where
`d` is the cofactor size. The marked entry is left explicit.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem shellFirstResidualColumn_det_norm_le
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    {n : ℕ} (full principal : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A B : Fin (n + 1) → H) (U V : Fin (n + 1) → J)
    (hfull : ∀ i j, full i j = ⟪A i, B j⟫_ℂ)
    (hprincipal : ∀ i j, principal i j = ⟪U i, V j⟫_ℂ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hU : ∀ i, ‖U i‖ ≤ 1) (hV : ∀ i, ‖V i‖ ≤ 1)
    (j : Fin (n + 1)) :
    ‖(shellFirstResidualColumn full principal j).det‖ ≤
      Real.sqrt 2 ^ n * ∑ i, ‖full i j - principal i j‖ := by
  let left (i : Fin (n+1)) := WithLp.toLp 2 (A i, U i)
  let right (k : Fin (n+1)) :=
    WithLp.toLp 2 (if k < j then (0, V k) else (B k, 0))
  have hleft (i : Fin (n+1)) : ‖left i‖ ≤ Real.sqrt 2 := by
    apply (Real.le_sqrt (norm_nonneg _) (by norm_num)).2
    change ‖WithLp.toLp 2 (A i, U i)‖ ^ 2 ≤ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖A i‖ ^ 2 + ‖U i‖ ^ 2 ≤ 2
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (A i)]) (hA i),
      sq_le_sq' (by linarith [norm_nonneg (U i)]) (hU i)]
  have hright (k : Fin (n+1)) : ‖right k‖ ≤ 1 := by
    unfold right
    split_ifs
    · simpa using hV k
    · simpa using hB k
  have hm : shellFirstResidualColumn full principal j =
      (Matrix.of fun i k => ⟪left i, right k⟫_ℂ).updateCol j
        (fun i => full i j - principal i j) := by
    ext i k
    by_cases hk : k = j
    · subst k
      simp [shellFirstResidualColumn]
    · by_cases hkj : k < j
      · simp [shellFirstResidualColumn, hk, hkj, left, right,
          WithLp.prod_inner_apply, hprincipal]
      · simp [shellFirstResidualColumn, hk, hkj, left, right,
          WithLp.prod_inner_apply, hfull]
  rw [hm, Finset.mul_sum]
  apply (shortMemory_gram_marked_column_bound left right (fun i => full i j - principal i j) j).trans
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm (Real.sqrt 2 ^ n)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hl : (∏ a : Fin n, ‖left (i.succAbove a)‖) ≤ Real.sqrt 2 ^ n := by
    simpa using Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a (_ : a ∈ Finset.univ) =>
      hleft (i.succAbove a))
  have hr : (∏ a : Fin n, ‖right (j.succAbove a)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun a _ => hright (j.succAbove a))
  exact (mul_le_mul hl hr (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (by positivity)).trans_eq (mul_one _)

/-- Integrate the first changed column on the original forest cube.
The unmarked columns use the same interpolation on both sides. -/
@[expose] noncomputable def shellResidualColumnIntegral
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (full principal : Matrix (Fin q) (Fin q) ℂ)
    (j : Fin (q - S.toList.length)) : ℂ :=
  ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (shellFirstResidualColumn (wickResidualMatrix S b w full t h)
      (wickResidualMatrix S b w principal t h) j).det

private theorem shellResidualColumn_integrableOn
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (full principal : Matrix (Fin q) (Fin q) ℂ) (j : Fin (q - S.toList.length)) :
    IntegrableOn (fun t => (shellFirstResidualColumn (wickResidualMatrix S b w full t h)
      (wickResidualMatrix S b w principal t h) j).det)
      (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)) := by
  have hac := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp hS).1
  have hentry (M : Matrix (Fin q) (Fin q) ℂ) (i k : Fin (q-S.toList.length)) :
      Continuous (fun t : S → ℝ => wickResidualMatrix S b w M t h i k) := by
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      ((continuous_forestInterpolation hac (b (contractionResidualBlack h i))
        (w (contractionResidualWhite h k))).comp
        (continuous_forestEdgeParameters _ _ S))).mul continuous_const
  apply Continuous.integrableOn_Icc
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i k
  by_cases hkj : k < j
  · simpa only [shellFirstResidualColumn, ite_eq_left hkj] using hentry principal i k
  · by_cases hke : k = j
    · simpa only [shellFirstResidualColumn, ite_eq_right hkj, ite_eq_left hke, Pi.sub_apply] using
        (hentry full i k).fun_sub (hentry principal i k)
    · simpa only [shellFirstResidualColumn, ite_eq_right hkj, ite_eq_right hke] using hentry full i k

/-- Telescoping a forest integral on a common history preserves the
cofactor with the changed entry. The two covariances are indexed by
the original paired occurrences, so this also applies before any
periodization or Gram estimate. -/
theorem wickResidualIntegral_sub_eq_sum_columnIntegrals
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (full principal : Matrix (Fin q) (Fin q) ℂ) :
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    (∫ t in cube, (wickResidualMatrix S b w full t h).det) -
      (∫ t in cube, (wickResidualMatrix S b w principal t h).det) =
      ∑ j, shellResidualColumnIntegral S b w h full principal j := by
  intro cube
  have int (M : Matrix (Fin q) (Fin q) ℂ) :
      IntegrableOn (fun t => (wickResidualMatrix S b w M t h).det) cube := by
    simpa only [cube, eval_contractionHistoryMinor] using
      integrableOn_contractionHistoryMinor hS b w M h
  rw [← integral_sub (int full) (int principal)]
  unfold shellResidualColumnIntegral
  rw [show (∑ j, ∫ t in cube, (shellFirstResidualColumn (wickResidualMatrix S b w full t h)
        (wickResidualMatrix S b w principal t h) j).det) = _ from
      (integral_finsetSum _ (fun j _ =>
        shellResidualColumn_integrableOn S hS b w h full principal j)).symm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t =>
    matrix_det_sub_eq_firstColumn (wickResidualMatrix S b w full t h)
      (wickResidualMatrix S b w principal t h)

/-- The summed distinguished integrals reassemble the signed residual
defect on compatible lifts. This formula preserves the individual
columns for the absolute estimate. -/
theorem shellResidualWindingIntegral_eq_sum_columnIntegrals
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length) (l m : Fin q → JetLeg × Pt) :
    let s := infraredScale D.shell k
    let full : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeJetBBFUnitPairing Γ τ g s (cGram*s)
        ((l i).1, ((l i).2 : Pt ⧸ Γ)) ((m j).1, ((m j).2 : Pt ⧸ Γ))
    let principal : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeBBFLiftedUnitPairing D τ g s cGram (l i) (m j)
    shellResidualWindingIntegral Γ τ D g s cGram S b w h l m =
      ∑ j, shellResidualColumnIntegral S b w h full principal j := by
  intro s full principal
  rw [shellResidualWindingIntegral_eq_firstColumn Γ τ hτ D k κ c₁ cΓ cGram g hm hg S hS b w h l m]
  unfold shellResidualColumnIntegral
  exact integral_finsetSum _ (fun j _ => shellResidualColumn_integrableOn S hS b w h full principal j)

/-- Bound the absolute sum before combining the signed forest
integrals. The short bound is imposed only on the original residual
pair entries. The alternative bound `2` holds entrywise on long lifts.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem shellResidualColumnIntegrals_mass_le
    {V H J : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    {q : ℕ} (S : Finset (ForestPair V))
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (full principal : Matrix (Fin q) (Fin q) ℂ)
    (A B : Fin q → H) (U W : Fin q → J)
    (hfull : ∀ i j, full i j = ⟪A i, B j⟫_ℂ)
    (hprincipal : ∀ i j, principal i j = ⟪U i, W j⟫_ℂ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hU : ∀ i, ‖U i‖ ≤ 1) (hW : ∀ i, ‖W i‖ ≤ 1)
    (K : ℝ)
    (hentry : ∀ i j : Fin (q - S.toList.length),
      ‖full (contractionResidualBlack h i) (contractionResidualWhite h j) -
        principal (contractionResidualBlack h i) (contractionResidualWhite h j)‖ ≤ K) :
    let d := q - S.toList.length
    (∑ j, ‖shellResidualColumnIntegral S b w h full principal j‖) ≤
      (d : ℝ)^2 * Real.sqrt 2 ^ d * K := by
  intro d
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let finiteCube : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube, Real.volume_Icc_pi]⟩
  have hpoint (t : S → ℝ) (j : Fin d) :
      ‖(shellFirstResidualColumn (wickResidualMatrix S b w full t h)
        (wickResidualMatrix S b w principal t h) j).det‖ ≤
        Real.sqrt 2 ^ d * (d : ℝ) * K := by
    let graph := forestEdgeSetGraph (fun x : ForestPair V => x.1.1) (fun x => x.1.2) S
    let params := forestEdgeParameters (fun x : ForestPair V => x.1.1) (fun x => x.1.2) S t
    obtain ⟨v, hv, hnorm⟩ := forestInterpolation_exists_complex_unit_gram graph params
    let l i := contractionResidualBlack h i
    let m j := contractionResidualWhite h j
    let weight i j := (forestInterpolation graph params (b (l i)) (w (m j)) : ℂ)
    have hweight i j : ‖weight i j‖ ≤ 1 := by
      change ‖(forestInterpolation graph params (b (l i)) (w (m j)) : ℂ)‖ ≤ 1
      rw [← hv]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hnorm, hnorm, one_mul])
    let A' i := A (l i) ⊗ₜ[ℂ] v (b (l i))
    let B' j := B (m j) ⊗ₜ[ℂ] v (w (m j))
    let U' i := U (l i) ⊗ₜ[ℂ] v (b (l i))
    let W' j := W (m j) ⊗ₜ[ℂ] v (w (m j))
    have hAt i k : wickResidualMatrix S b w full t h i k = ⟪A' i, B' k⟫_ℂ := by
      change weight i k * full (l i) (m k) = _
      dsimp only [A', B']
      rw [hfull, TensorProduct.inner_tmul, hv]
      exact mul_comm _ _
    have hBt i k : wickResidualMatrix S b w principal t h i k = ⟪U' i, W' k⟫_ℂ := by
      change weight i k * principal (l i) (m k) = _
      dsimp only [U', W']
      rw [hprincipal, TensorProduct.inner_tmul, hv]
      exact mul_comm _ _
    have hsmall i k : ‖wickResidualMatrix S b w full t h i k -
        wickResidualMatrix S b w principal t h i k‖ ≤ K := by
      change ‖weight i k * full (l i) (m k) - weight i k * principal (l i) (m k)‖ ≤ K
      rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hweight i k)).trans (hentry i k)
    have hmat {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ)
        (L R : Fin d → H ⊗[ℂ] EuclideanSpace ℂ V) (L' R' : Fin d → J ⊗[ℂ] EuclideanSpace ℂ V)
        (hM : ∀ i k, M i k = inner ℂ (L i) (R k))
        (hN : ∀ i k, N i k = inner ℂ (L' i) (R' k))
        (hL : ∀ i, ‖L i‖ ≤ 1) (hR : ∀ i, ‖R i‖ ≤ 1)
        (hL' : ∀ i, ‖L' i‖ ≤ 1) (hR' : ∀ i, ‖R' i‖ ≤ 1)
        (hMN : ∀ i k, ‖M i k - N i k‖ ≤ K) (j : Fin d) :
        ‖(shellFirstResidualColumn M N j).det‖ ≤ Real.sqrt 2 ^ d * (d : ℝ) * K := by
      cases d with
      | zero => exact Fin.elim0 j
      | succ d =>
        apply (shellFirstResidualColumn_det_norm_le M N L R L' R'
          hM hN hL hR hL' hR' j).trans
        have ht : (∑ i, ‖M i j - N i j‖) ≤ (d+1 : ℕ) * K := by
          simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hMN i j)
        rw [mul_assoc]
        apply mul_le_mul _ (by simpa only [Nat.cast_succ] using ht) (by positivity) (by positivity)
        exact pow_le_pow_right₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
          (Nat.le_succ _)
    exact hmat _ _ A' B' U' W' hAt hBt
      (fun i => by simpa only [A', TensorProduct.norm_tmul, hnorm, mul_one] using hA (l i))
      (fun i => by simpa only [B', TensorProduct.norm_tmul, hnorm, mul_one] using hB (m i))
      (fun i => by simpa only [U', TensorProduct.norm_tmul, hnorm, mul_one] using hU (l i))
      (fun i => by simpa only [W', TensorProduct.norm_tmul, hnorm, mul_one] using hW (m i))
      hsmall j
  have hi (j : Fin d) : ‖shellResidualColumnIntegral S b w h full principal j‖ ≤
      Real.sqrt 2 ^ d * (d : ℝ) * K := by
    have hconst := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
      (Filter.Eventually.of_forall fun t => hpoint t j)
    simpa [shellResidualColumnIntegral, cube, Real.volume_Icc_pi, Measure.real] using hconst
  calc
    _ ≤ ∑ _j : Fin d, Real.sqrt 2 ^ d * (d : ℝ) * K := Finset.sum_le_sum fun j _ => hi j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The incoming degree pays for the two residual occurrence choices
and the mixed Gram cofactors. The reserve is applied to the mass
of the distinguished columns before the signed sum. -/
theorem shellResidualColumnIntegrals_weighted_mass_le
    {V H J : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    {q n : ℕ} (S : Finset (ForestPair V))
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (full principal : Matrix (Fin q) (Fin q) ℂ)
    (A B : Fin q → H) (U W : Fin q → J)
    (hfull : ∀ i j, full i j = ⟪A i, B j⟫_ℂ)
    (hprincipal : ∀ i j, principal i j = ⟪U i, W j⟫_ℂ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hU : ∀ i, ‖U i‖ ≤ 1) (hW : ∀ i, ‖W i‖ ≤ 1)
    (K : ℝ) (hK : 0 ≤ K)
    (hentry : ∀ i j : Fin (q - S.toList.length),
      ‖full (contractionResidualBlack h i) (contractionResidualWhite h j) -
        principal (contractionResidualBlack h i) (contractionResidualWhite h j)‖ ≤ K) :
    (3/4 : ℝ)^(q+q+n) * (∑ j, ‖shellResidualColumnIntegral S b w h full principal j‖) ≤
      250 * K := by
  let d := q - S.toList.length
  have hq : d ≤ q := Nat.sub_le _ _
  have hpow : (3/4 : ℝ)^(q+q+n) * Real.sqrt 2 ^ d ≤ (4/5 : ℝ)^q := by
    have hroot : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hbase : (3/4 : ℝ)^2 * Real.sqrt 2 ≤ 4/5 := by
      have hi : Real.sqrt 2 ≤ 64/45 := by
        rw [Real.sqrt_le_left (by positivity)]
        norm_num
      linarith
    calc
      _ ≤ (3/4 : ℝ)^(q+q) * Real.sqrt 2 ^ q := by
        apply mul_le_mul _ (pow_le_pow_right₀ hroot hq) (by positivity) (by positivity)
        rw [pow_add]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      _ = ((3/4 : ℝ)^2 * Real.sqrt 2)^q := by rw [← two_mul, pow_mul, mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _
  have hcnt : (d : ℝ)^2 * (4/5 : ℝ)^q ≤ 250 := by
    simpa using jetPropagatorMark_degreeReserve q 0 d (by simpa using hq)
  have hmass := shellResidualColumnIntegrals_mass_le S b w h full principal A B U W
    hfull hprincipal hA hB hU hW K hentry
  calc
    _ ≤ (3/4 : ℝ)^(q+q+n) * ((d : ℝ)^2 * Real.sqrt 2 ^ d * K) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = ((d : ℝ)^2 * ((3/4 : ℝ)^(q+q+n) * Real.sqrt 2 ^ d)) * K := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans hcnt) hK

/-- The actual native residual columns on a compatible lift after
reserving the full incoming degree. The short branch pays at the
marked covariance entry and the long branch uses the lifted endpoint
words and the selected tree path. Unary self-contractions are included. -/
theorem shellResidualColumnIntegrals_mass_le_of_periodReserve
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram) (hc : 0 < cGram)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : JetLeg × (Pt ⧸ Γ) → E)
    (hAB : ∀ l m, finiteVolumeJetBBFUnitPairing Γ τ g (infraredScale D.shell k)
      (cGram * infraredScale D.shell k) l m = ⟪A l,B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (R : ℝ) (hperiod : ∀ γ : Γ, γ ≠ 0 → 2 * R ≤ ‖rgIntegerDisplacement γ.val‖)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r+1)) (u : Fin (q + q + n) → JetLeg × Pt)
    (c : ℝ) (hc₀ : 0 ≤ c) (hcκ : c ≤ κ) :
    let s := infraredScale D.shell k
    let l (i : Fin q) := u (Fin.castAdd n (Fin.castAdd q i))
    let m (i : Fin q) := u (Fin.castAdd n (Fin.natAdd q i))
    let z := rgIntegerDisplacement ∘ Prod.snd ∘ u
    let len :=
      (∑ v, √(s * Metric.diam (Set.range (fun j => z ((a.words v).get j))))) +
        ∑ j : Fin h.1.val.toList.length, √(s * dist
          (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))))
          (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))))
    let Q (i : JetLeg × Pt) : JetLeg × (Pt ⧸ Γ) := (i.1, (i.2 : Pt ⧸ Γ))
    let full : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeJetBBFUnitPairing Γ τ g s (cGram*s) (Q (l i)) (Q (m j))
    let principal : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeBBFLiftedUnitPairing D τ g s cGram (l i) (m j)
    (3/4 : ℝ)^(q+q+n) *
      (∑ j, ‖shellResidualColumnIntegral h.1.val a.blackVertex a.whiteVertex
        h.2.val full principal j‖) ≤
      250 * (max (c₁ / (cGram*s^2)) 2 * Real.exp (-c * √(s*R)) * Real.exp (c*len)) := by
  intro s l m z len Q full principal
  obtain ⟨P⟩ := hg.1.2
  have hs : 0 < s := P.scale_pos
  obtain ⟨H,hN,hI,U,V,hUV,hU,hV⟩ :=
    sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
  let localNormedGroup := hN
  let localInnerSpace := hI
  have hplane (L M : JetLeg × Pt) :
      finiteVolumeBBFLiftedUnitPairing D τ g s cGram L M = ⟪U L, V M⟫_ℂ := by
    rw [← hUV]
    unfold finiteVolumeBBFLiftedUnitPairing jetKernelOneStepUnitPairing jetKernelOneStepJetPairing
    have ht := (sourceRGShellPairing D g).translate M.2 (L.1,L.2-M.2) (M.1,0)
    simp only [sub_add_cancel, zero_add] at ht
    rw [ht]
  let M := max (c₁ / (cGram*s^2)) 2
  let decay := Real.exp (-c * √(s*R))
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_right _ _)
  have hentry (i j : Fin (q - h.1.val.toList.length)) :
      ‖full (contractionResidualBlack h.2.val i) (contractionResidualWhite h.2.val j) -
        principal (contractionResidualBlack h.2.val i) (contractionResidualWhite h.2.val j)‖ ≤
        M * decay * Real.exp (c*len) := by
    by_cases hlen : len < √(s*R)
    · let bi := Fin.castAdd n (Fin.castAdd q (contractionResidualBlack h.2.val i))
      let wj := Fin.castAdd n (Fin.natAdd q (contractionResidualWhite h.2.val j))
      have hdist : ‖rgIntegerDisplacement ((u bi).2 - (u wj).2)‖ ≤ R := by
        by_contra! hfar
        have hnorm : dist (z bi) (z wj) = ‖rgIntegerDisplacement ((u bi).2 - (u wj).2)‖ := by
          rw [dist_eq_norm]
          congr 1
          ext <;> simp [z, rgIntegerDisplacement, Int.cast_sub]
        have H := jetBBF_metric_winding_charge a h root z s R hs.le bi wj (hnorm ▸ hfar.le)
        exact (not_le_of_gt hlen) H
      have he := sourceRGShellBounds_unitPairing_short_sub_le Γ τ hτ D k κ c₁ cΓ cGram
        g hm hg hc R hperiod (u bi) (u wj) hdist
      refine he.trans ?_
      have hdec : Real.exp (-κ * √(s*R)) ≤ decay :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcκ) (Real.sqrt_nonneg _))
      exact (mul_le_mul (le_max_left _ _) hdec (Real.exp_nonneg _) hM).trans
        (le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp (mul_nonneg hc₀ (by dsimp only [len]; positivity))))
    · have hpay : 1 ≤ decay * Real.exp (c*len) := by
        dsimp only [decay]
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left (le_of_not_gt hlen) hc₀]
      have hfull (x y) : full x y = ⟪A (Q (l x)), B (Q (m y))⟫_ℂ := hAB _ _
      have hprinc (x y) : principal x y = ⟪U (l x), V (m y)⟫_ℂ := hplane _ _
      rw [hfull, hprinc]
      refine (norm_sub_le _ _).trans (le_trans (b := 1 + 1) (add_le_add ?_ ?_) ?_)
      · exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hA _)).trans (hB _))
      · exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hU _)).trans (hV _))
      · rw [mul_assoc]
        have htwo : (2 : ℝ) ≤ M := le_max_right _ _
        exact ((show (1 : ℝ) + 1 = 2 by norm_num).le.trans htwo).trans
          (le_mul_of_one_le_right hM hpay)
  exact shellResidualColumnIntegrals_weighted_mass_le (n := n) h.1.val
    a.blackVertex a.whiteVertex h.2.val full principal (A ∘ Q ∘ l) (B ∘ Q ∘ m) (U ∘ l) (V ∘ m)
    (fun _ _ => hAB _ _) (fun _ _ => hplane _ _)
    (fun _ => hA _) (fun _ => hB _) (fun _ => hU _) (fun _ => hV _)
    (M * decay * Real.exp (c*len)) (by positivity) hentry

end TiltedIsing.Impl.RG.Packet3

