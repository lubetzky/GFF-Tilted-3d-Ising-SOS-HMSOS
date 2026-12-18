-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWeights
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # The existing datum on the finite quotient -/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The unscaled spatial weight on all occurrences of a quotient row. -/
@[expose] noncomputable def finiteVolumeJetBBFPositionWeight
    (Γ : AddSubgroup (ℤ × ℤ)) (κ s : ℝ) {n : ℕ} (x : Fin n → Q[Γ]) : ℝ :=
  Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ x))

/-- Common translations cancel in every term of the quotient diameter. -/
theorem finiteVolumeJetBBFPositionWeight_translate
    (Γ : AddSubgroup (ℤ × ℤ)) (κ s : ℝ) {n : ℕ} (x : Fin n → Q[Γ]) (t : Q[Γ]) :
    finiteVolumeJetBBFPositionWeight Γ κ s (fun i => x i + t) =
      finiteVolumeJetBBFPositionWeight Γ κ s x := by
  simp [finiteVolumeJetBBFPositionWeight, finiteVolumeJetDiameter, add_sub_add_right_eq_sub]

/-- The same spatial weight on one selected covariance line. -/
@[expose] noncomputable def finiteVolumeJetBBFLineWeight
    (Γ : AddSubgroup (ℤ × ℤ)) (κ s : ℝ) (x : Q[Γ]) : ℝ :=
  Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ x))

/-- Reconstruction on an original local word slot. -/
theorem jetBBFSpatialEquiv_symm_word
    {X : Type*} [AddCommGroup X] {r N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N) (root : Fin r)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := X) a pivot)
    (x : {x : Fin r → X // x root = 0}) (i : Fin r) (j : Fin (a.words i).length) :
    ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := X) a root pivot).symm
      (y,x)).val ((a.words i).get j) =
      (((y i).val j).1, ((y i).val j).2 + x.val i) := by
  have hh := a.wordSlotsEquiv.symm_apply_apply ⟨i,j⟩
  change a.wordSlotsEquiv.symm ((a.words i).get j) = ⟨i,j⟩ at hh
  change (((y (a.wordSlotsEquiv.symm _).1).val (a.wordSlotsEquiv.symm _).2).1,
    ((y (a.wordSlotsEquiv.symm _).1).val (a.wordSlotsEquiv.symm _).2).2 +
      x.val (a.wordSlotsEquiv.symm _).1) = _
  rw [hh]

/-- The line-weight product in the original history's edge order. -/
@[expose] noncomputable def finiteVolumeJetBBFHistoryLineWeight
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s : ℝ)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → JetLeg × Q[Γ]) : ℝ :=
  (s ^ 2) ^ r * ∏ k : Fin h.1.val.toList.length,
    finiteVolumeJetBBFLineWeight Γ κ s
      ((z (Fin.castAdd n (Fin.castAdd q
        (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))).2 -
      (z (Fin.castAdd n (Fin.natAdd q
        (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))).2)

/-- The exact row identity required by the primitive norm datum, with
all area factors and the original selected covariance product. -/
theorem finiteVolumeJetBBF_parent_rows_product
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s : ℝ) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot)
    (x : {x : Fin (r + 1) → Q[Γ] // x root = 0}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ])
      a root pivot).symm (y,x)).val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    ‖contractionCovarianceProduct
      (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ *
        finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z =
      ∏ v, jetBBFParentRow a g (finiteVolumeJetBBFLineWeight Γ κ s) s root pivot h y v
        (x.val v.val - x.val (renormalizedAnchorParent G
          (wickSpanningTrees_isTree h.1.property).connected root v)) := by
  dsimp only
  simp_rw [jetBBFParentRow_eq a g ht]
  rw [Finset.prod_mul_distrib]
  have hcard : Fintype.card {v : Fin (r + 1) // v ≠ root} = r := by
    rw [Fintype.card_subtype_compl (fun v : Fin (r + 1) => v = root)]
    simp
  rw [Finset.prod_const, Finset.card_univ, hcard]
  rw [finiteVolumeJetBBFHistoryLineWeight]
  rw [mul_left_comm]
  congr 1
  exact jetKernelOneStep_parent_row_product h.1.val h.1.property root h.2.val _ _

/-- W1–W2 for the scaled output and child weights. This is pointwise
on the actual spatial bijection, with no output estimate as a premise. -/
theorem finiteVolumeJetBBF_scaled_weight_gluing
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot)
    (x : {x : Fin (r + 1) → Q[Γ] // x root = 0}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ])
      a root pivot).symm (y,x)).val
    (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (z (Fin.natAdd (q + q) i)).2) ≤
      (∏ i, (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => ((y i).val j).2)) *
        finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z := by
  dsimp only
  let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ])
    a root pivot).symm (y,x)).val
  letI := finiteVolumeJetPseudoMetric Γ
  have hh := jetBBF_metric_weight_history a h root (fun j => (z j).2) κ s hκ hs.le
  simp_rw [← finiteVolumeJetDiameter_eq_diam] at hh
  change finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (z (Fin.natAdd (q+q) i)).2) ≤
    _ * _ at hh
  have hw (i : Fin (r + 1)) :
      finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z ((a.words i).get j)).2) =
        finiteVolumeJetBBFPositionWeight Γ κ s (fun j => ((y i).val j).2) := by
    change finiteVolumeJetBBFPositionWeight Γ κ s (fun j =>
      (((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ])
        a root pivot).symm (y,x)).val ((a.words i).get j)).2) = _
    simp_rw [jetBBFSpatialEquiv_symm_word]
    rw [finiteVolumeJetBBFPositionWeight_translate]
  change _ ≤ (∏ i, finiteVolumeJetBBFPositionWeight Γ κ s
    (fun j => (z ((a.words i).get j)).2)) * _ at hh
  simp_rw [hw] at hh
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (sq_nonneg s))).trans_eq
  simp only [finiteVolumeJetBBFHistoryLineWeight, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs0 : s ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
  have hc : ((s ^ 2)⁻¹) ^ (r + 1) * (s ^ 2) ^ r = (s ^ 2)⁻¹ := by
    rw [pow_succ, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
  let W := ∏ i, finiteVolumeJetBBFPositionWeight Γ κ s (fun j => ((y i).val j).2)
  let L := ∏ k : Fin h.1.val.toList.length,
    finiteVolumeJetBBFLineWeight Γ κ s
      ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))).2 -
        (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))).2)
  change (s ^ 2)⁻¹ * (W * L) = (((s ^ 2)⁻¹) ^ (r + 1) * W) * ((s ^ 2) ^ r * L)
  linear_combination -W * L * hc

/-- Primitive norm data for actual masked carrier coefficients. The
area factors are exact: each input and the output carries `s⁻²` and
each selected line carries `s²`. `hinput` concerns a single original
input, never a contracted kernel or a positive complete spatial sum. -/
@[expose] noncomputable def finiteVolumeJetBBFNormData
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (f e : Fin (r + 1) → ℕ) (mass : Fin (r + 1) → ℝ)
    (hlen : ∀ i, (a.words i).length = f i)
    (heven : ∀ i, Even (a.words i).length)
    (hret : n = ∑ i, e i)
    (hcap : ∀ i, Nat.card {j : Fin q ⊕ Fin q //
      Sum.elim a.blackVertex a.whiteVertex j = i} = f i - e i)
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (A B : JetLeg × Q[Γ] → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (κ s lam : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (pin : Fin n) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (hinput : ∀ i, (∑' y : {y : Fin (a.words i).length → JetLeg × Q[Γ] //
        (y (pivot i)).2 = 0},
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
        ‖K i
          (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ (f i).factorial * mass i) :
    JetKernelOneStepNormData JetLeg Q[Γ] H f e mass lam where
  q := q
  n := n
  retained_degree := hret
  datum := a
  lengths := hlen
  even := heven
  capacity := hcap
  covariance := g
  left := A
  right := B
  gram := hg
  left_bound := hA
  right_bound := hB
  kernel := K
  translate := hK
  weight := fun _ x => (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s x
  weight_nonneg _ _ := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le
  pin := pin
  root := root
  pivot := pivot
  pin_eq := hpin
  childWeight := fun _ y => (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)
  childWeight_nonneg _ _ := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le
  input_summable _ := Summable.of_finite
  input_bound := hinput
  row := jetBBFParentRow a g (finiteVolumeJetBBFLineWeight Γ κ s) s root pivot
  row_nonneg _ _ _ _ := mul_nonneg (sq_nonneg s) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  row_summable _ _ _ := Summable.of_finite
  row_bound h y i := by
    apply (jetBBFParentRow_summable a g ht (finiteVolumeJetBBFLineWeight Γ κ s) s _
      (fun _ _ => Summable.of_finite) hgl root pivot h y i).2.trans_eq
    field_simp
  lineWeight h y x := finiteVolumeJetBBFHistoryLineWeight Γ a κ s h
    ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot).symm (y,x)).val
  weight_gluing := finiteVolumeJetBBF_scaled_weight_gluing Γ a κ s hκ hs root pivot
  row_identity h y x := by
    have hh := finiteVolumeJetBBF_parent_rows_product Γ a g ht κ s root pivot h y x
    dsimp only at hh ⊢
    convert hh using 1
    congr 1
    ext v
    simp

end TiltedIsing.Impl.RG
