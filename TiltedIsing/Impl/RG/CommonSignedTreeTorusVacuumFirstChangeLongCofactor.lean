-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSpatial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatch
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePeriodicGram
import TiltedIsing.Impl.RG.ForestFormulaTensor
import TiltedIsing.Impl.RG.GramHadamardNode
import Mathlib.Tactic

/-! # A plain Gram bound on the actual hard-column cofactor -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix MeasureTheory Lozenge Transfer Weak51
open scoped InnerProductSpace TensorProduct ComplexConjugate

private theorem mixedForestMinor_norm_le
    {V H K : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {q n : ℕ} (g : SimpleGraph V) (t : Sym2 V → ℝ)
    (b w : Fin q → V) (rows cols : Fin n → Fin q)
    (C P : Matrix (Fin q) (Fin q) ℂ) (keep : Fin q → Bool)
    (U W : Fin q → H) (X Y : Fin q → K) {M : ℝ} (hM : 0 ≤ M)
    (hC : ∀ a k, C a k = ⟪U a,W k⟫_ℂ) (hP : ∀ a k, P a k = ⟪X a,Y k⟫_ℂ)
    (hU : ∀ a, ‖U a‖ ≤ Real.sqrt M) (hW : ∀ k, ‖W k‖ ≤ Real.sqrt M)
    (hX : ∀ a, ‖X a‖ ≤ Real.sqrt M) (hY : ∀ k, ‖Y k‖ ≤ Real.sqrt M) :
    let mixed : Matrix (Fin q) (Fin q) ℂ := fun a k => if keep k then P a k else C a k
    let M₀ : Matrix (Fin q) (Fin q) ℂ :=
      fun a k => (forestInterpolation g t (b a) (w k) : ℂ) * mixed a k
    ‖(M₀.submatrix rows cols).det‖ ≤ (Real.sqrt (2*M) * Real.sqrt M)^n := by
  intro mixed M₀
  let L (a : Fin q) : WithLp 2 (H × K) := WithLp.toLp 2 (U a, X a)
  let R (k : Fin q) : WithLp 2 (H × K) :=
    if keep k then WithLp.toLp 2 (0, Y k) else WithLp.toLp 2 (W k, 0)
  have hPair (a k : Fin q) : mixed a k = ⟪L a, R k⟫_ℂ := by
    by_cases hk : keep k
    · simp only [mixed, hk, if_true, R, L, WithLp.prod_inner_apply, inner_zero_right,
        zero_add, hP]
    · simp only [mixed, hk, Bool.false_eq_true, if_false, R, L, WithLp.prod_inner_apply, inner_zero_right,
        add_zero, hC]
  have hL (a : Fin q) : ‖L a‖ ≤ Real.sqrt (2*M) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖U a‖^2 + ‖X a‖^2 ≤ _
    have hh (u : ℝ) (hu : 0 ≤ u) (hh : u ≤ Real.sqrt M) : u^2 ≤ M :=
      (Real.le_sqrt hu hM).mp hh
    linarith only [hh _ (norm_nonneg _) (hU a), hh _ (norm_nonneg _) (hX a)]
  have hR (k : Fin q) : ‖R k‖ ≤ Real.sqrt M := by
    by_cases hk : keep k
    · simpa only [R, hk, if_true, WithLp.norm_toLp_snd] using hY k
    · simpa only [R, hk, Bool.false_eq_true, if_false, WithLp.norm_toLp_fst] using hW k
  obtain ⟨v,hv,hvNorm⟩ := forestInterpolation_tensor_gram (H := WithLp 2 (H × K)) g t
  let l (a : Fin n) := L (rows a) ⊗ₜ[ℂ] v (b (rows a))
  let r (k : Fin n) := R (cols k) ⊗ₜ[ℂ] v (w (cols k))
  have heq : M₀.submatrix rows cols = Matrix.of fun a k => ⟪l a,r k⟫_ℂ := by
    ext a k
    change (forestInterpolation g t (b (rows a)) (w (cols k)) : ℂ) * mixed (rows a) (cols k) =
      ⟪l a,r k⟫_ℂ
    rw [show ⟪l a,r k⟫_ℂ = _ from hv _ _ _ _, ← hPair, mul_comm]
  rw [heq]
  refine (gramHadamardNode n l r).trans ?_
  rw [mul_pow]
  have hprod (s : ℝ) : (∏ _ : Fin n, s) = s^n := by simp
  rw [← hprod (Real.sqrt (2*M)), ← hprod (Real.sqrt M)]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => (hvNorm _ _).trans_le (hL _)))
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => (hvNorm _ _).trans_le (hR _)))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)

/-- The exact integrated cofactor of the hard column telescope has a
plain Gram bound. The selected tree slots and the marked pair never
enter its degree power. The two Gram spaces need not be compatible.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem shellResidualMarkedColumn_norm_le_of_separateGrams
    {V H K : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {q n : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (hn : n+1 = q-S.toList.length)
    (i j : Fin (n+1)) (C P : Matrix (Fin q) (Fin q) ℂ)
    (keep : Fin q → Bool)
    (hkeep : ∀ k : Fin (n+1), keep (contractionResidualWhite h (k.cast hn)) = decide (k < j))
    (U W : Fin q → H) (X Y : Fin q → K) {M : ℝ} (hM : 0 ≤ M)
    (hC : ∀ a k, C a k = ⟪U a,W k⟫_ℂ) (hP : ∀ a k, P a k = ⟪X a,Y k⟫_ℂ)
    (hU : ∀ a, ‖U a‖ ≤ Real.sqrt M) (hW : ∀ k, ‖W k‖ ≤ Real.sqrt M)
    (hX : ∀ a, ‖X a‖ ≤ Real.sqrt M) (hY : ∀ k, ‖Y k‖ ≤ Real.sqrt M) :
    ‖shellResidualMarkedColumn S b w h C P (j.cast hn) (Pi.single (i.cast hn) 1)‖ ≤
      (Real.sqrt (2*M) * Real.sqrt M)^n := by
  classical
  let e := finCongr hn
  let g := forestEdgeSetGraph (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) S
  let p := forestEdgeParameters (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) S
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let _ : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let mixed : Matrix (Fin q) (Fin q) ℂ := fun a k => if keep k then P a k else C a k
  let rows : Fin n ↪ Fin q :=
    (Fin.succAboveEmb i).trans (e.toEmbedding.trans (contractionResidualBlack h))
  let cols : Fin n ↪ Fin q :=
    (Fin.succAboveEmb j).trans (e.toEmbedding.trans (contractionResidualWhite h))
  let f (t : S → ℝ) := ((shellFirstResidualColumn (wickResidualMatrix S b w C t h)
    (wickResidualMatrix S b w P t h) (e j)).updateCol (e j)
      (fun a => wickResidualMatrix S b w
        (fun _ _ => (Pi.single (e i) (1 : ℂ) : Fin (q-S.toList.length) → ℂ) a) t h a (e j))).det
  let budget := (Real.sqrt (2 * M) * Real.sqrt M)^n
  have hPoint (t : S → ℝ) : ‖f t‖ ≤ budget := by
    let ρ (a k : Fin q) : ℂ := forestInterpolation g (p t) (b a) (w k)
    let M₀ : Matrix (Fin q) (Fin q) ℂ := fun a k => ρ a k * mixed a k
    let L := (wickResidualMatrix S b w C t h).submatrix e e
    let R := (wickResidualMatrix S b w P t h).submatrix e e
    let z := ρ (contractionResidualBlack h (e i)) (contractionResidualWhite h (e j))
    have hdet : f t =
        ((shellFirstResidualColumn L R j).updateCol j (Pi.single i z)).det := by
      unfold f
      rw [← det_submatrix_equiv_self e]
      congr 1
      ext a k
      have he (l : Fin (n+1)) : e l = l.cast hn := rfl
      by_cases hk : k = j
      · subst k
        by_cases ha : a = i
        · subst a
          simp [Matrix.submatrix_apply, wickResidualMatrix, z, ρ, g, p]
        · have ha' : e a ≠ e i := fun E => ha (e.injective E)
          simp [Matrix.submatrix_apply, wickResidualMatrix, Pi.single_eq_of_ne ha,
            Pi.single_eq_of_ne ha']
      · have hk' : e k ≠ e j := fun E => hk (e.injective E)
        simp [Matrix.submatrix_apply, hk, L, R,
          shellFirstResidualColumn, he, Fin.cast_lt_cast, Fin.cast_inj]
    let mixResidual : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
      fun a k => if k < j then R a k else L a k
    have hminor : mixResidual.submatrix i.succAbove j.succAbove = M₀.submatrix rows cols := by
      ext a k
      change (if j.succAbove k < j then ρ (rows a) (cols k) * P (rows a) (cols k)
        else ρ (rows a) (cols k) * C (rows a) (cols k)) =
        ρ (rows a) (cols k) * (if keep (cols k) then P (rows a) (cols k) else C (rows a) (cols k))
      have hk : keep (cols k) = decide (j.succAbove k < j) := hkeep (j.succAbove k)
      rw [hk]
      by_cases hlt : j.succAbove k < j <;> simp [hlt]
    rw [hdet, vacuumFirstChange_markedColumn_norm_eq_minor]
    change ‖z‖ * ‖(mixResidual.submatrix i.succAbove j.succAbove).det‖ ≤ budget
    rw [hminor]
    have hz : ‖z‖ ≤ 1 := by
      obtain ⟨v, hv, hnorm⟩ := forestInterpolation_exists_complex_unit_gram g (p t)
      unfold z ρ
      rw [← hv]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hnorm, hnorm, one_mul])
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans
      (mixedForestMinor_norm_le g (p t) b w rows cols C P keep U W X Y hM hC hP hU hW hX hY)
  have hI := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (f := f) (C := budget) (Filter.Eventually.of_forall hPoint)
  simpa [f, shellResidualMarkedColumn, e, cube, budget, Real.volume_Icc_pi, Measure.real] using hI
 
/-- A convolution on finitely many lifted sites has a Gram bound from
the full lattice mass. The realization identifies repeated coordinates
before taking a row or column sum. -/
theorem vacuumFirstChange_planarGram_of_latticeMass
    {n : ℕ} (x z : Fin n → HexCoord) (f : HexCoord → ℂ)
    {M : ℝ} (hf : Summable (fun t => ‖f t‖)) (hM : (∑' t, ‖f t‖) ≤ M) :
    let I := ↥(Finset.univ.image x)
    let J := ↥(Finset.univ.image z)
    ∃ U W : Fin n → EuclideanSpace ℂ (I × J),
      (∀ a k, f (x a-z k) = ⟪U a,W k⟫_ℂ) ∧
      (∀ a, ‖U a‖ ≤ Real.sqrt M) ∧ ∀ k, ‖W k‖ ≤ Real.sqrt M := by
  classical
  intro I J
  let H := EuclideanSpace ℂ (I × J)
  let F (i : I) (j : J) := f (i.val-j.val)
  let L (a : I) : H := WithLp.toLp 2 fun ij =>
    if ij.1 = a then infraredGramLeft (F ij.1 ij.2) else 0
  let R (b : J) : H := WithLp.toLp 2 fun ij =>
    if ij.2 = b then infraredGramRight (F ij.1 ij.2) else 0
  have hM₀ := (tsum_nonneg fun t => norm_nonneg (f t)).trans hM
  have hPair (a : I) (b : J) : F a b = ⟪L a,R b⟫_ℂ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    change F a b = ∑ i, ∑ j,
      ⟪(if i = a then infraredGramLeft (F i j) else 0),
        (if j = b then infraredGramRight (F i j) else 0)⟫_ℂ
    rw [Finset.sum_eq_single a]
    · simp only [ite_true]
      rw [Finset.sum_eq_single b]
      · simp only [ite_true, RCLike.inner_apply']
        exact (infraredGramFactor_inner _).symm
      · intro j _ hj
        simp [hj]
      · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hL (a : I) : ‖L a‖ ≤ Real.sqrt M := by
    apply (Real.le_sqrt (norm_nonneg _) hM₀).mpr
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    change (∑ i, ∑ j, ‖if i = a then infraredGramLeft (F i j) else 0‖^2) ≤ M
    have hterm (i : I) (j : J) : ‖if i = a then infraredGramLeft (F i j) else 0‖^2 =
        if i = a then ‖F i j‖ else 0 := by
      by_cases hi : i = a <;> simp [hi, (infraredGramFactor_norms _).1]
    simp only [hterm, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_eq_single a]
    swap
    · intro a' _ hne
      simp [hne]
    swap
    · simp
    simp only [ite_true]
    have hinj : Function.Injective (fun j : J => a.val-j.val) :=
      fun j j' h => Subtype.ext (sub_right_inj.mp h)
    exact (by simpa only [tsum_fintype, F, Function.comp_apply] using
      (tsum_comp_le_tsum_of_inj hf (fun t => norm_nonneg (f t)) hinj).trans hM)
  have hR (b : J) : ‖R b‖ ≤ Real.sqrt M := by
    apply (Real.le_sqrt (norm_nonneg _) hM₀).mpr
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    change (∑ i, ∑ j, ‖if j = b then infraredGramRight (F i j) else 0‖^2) ≤ M
    have hterm (i : I) (j : J) : ‖if j = b then infraredGramRight (F i j) else 0‖^2 =
        if j = b then ‖F i j‖ else 0 := by
      by_cases hj : j = b <;> simp [hj, (infraredGramFactor_norms _).2]
    simp only [hterm]
    have hsum (i : I) : (∑ j : J, if j = b then ‖F i j‖ else 0) = ‖F i b‖ := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hne
        simp [hne]
      · simp
    simp only [hsum]
    have hinj : Function.Injective (fun i : I => i.val-b.val) :=
      fun i i' h => Subtype.ext (sub_left_inj.mp h)
    exact (by simpa only [tsum_fintype, F, Function.comp_apply] using
      (tsum_comp_le_tsum_of_inj hf (fun t => norm_nonneg (f t)) hinj).trans hM)
  let wx (a : Fin n) : I := ⟨x a,Finset.mem_image_of_mem x (Finset.mem_univ a)⟩
  let wz (k : Fin n) : J := ⟨z k,Finset.mem_image_of_mem z (Finset.mem_univ k)⟩
  exact ⟨L ∘ wx, R ∘ wz,
    fun a k => hPair (wx a) (wz k), fun a => hL (wx a), fun k => hR (wz k)⟩

end TiltedIsing.Impl.RG.Packet3

