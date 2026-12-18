-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumLiftedComparison
import Mathlib.Tactic

/-! # Absolute summation of a regular vacuum lift fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory Lozenge
open scoped InnerProductSpace

private theorem markedColumn_norm_le_of_entryBound
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ} (tree : Finset (ForestPair V))
    (b w : Fin q → V) (h : ContractionHistory q tree.toList.length)
    (C L : Matrix (Fin q) (Fin q) ℂ)
    {M : ℝ} (hM : 1 ≤ M) (hC : ∀ i j, ‖C i j‖ ≤ M) (hL : ∀ i j, ‖L i j‖ ≤ M)
    (i j : Fin (q-tree.toList.length)) :
    ‖shellResidualMarkedColumn tree b w h C L j (Pi.single i 1)‖ ≤
      Fintype.card (Equiv.Perm (Fin (q-tree.toList.length))) * M^(q-tree.toList.length) := by
  let R := Fin (q-tree.toList.length)
  let cube := Set.Icc (fun _ : tree => (0 : ℝ)) (fun _ => 1)
  let M' := (Fintype.card (Equiv.Perm R) : ℝ) * M^(q-tree.toList.length)
  let _ : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let F (s : tree → ℝ) := ((shellFirstResidualColumn (wickResidualMatrix tree b w C s h)
    (wickResidualMatrix tree b w L s h) j).updateCol j (fun a =>
      wickResidualMatrix tree b w (fun _ _ => (Pi.single i (1 : ℂ) : R → ℂ) a) s h a j))
  have hEntry (t : tree → ℝ) (a d : R) : ‖F t a d‖ ≤ M := by
    let g := forestEdgeSetGraph (fun x : ForestPair V => x.1.1) (fun x : ForestPair V => x.1.2) tree
    let p := forestEdgeParameters (fun x : ForestPair V => x.1.1) (fun x : ForestPair V => x.1.2) tree t
    obtain ⟨v,hv,hn⟩ := forestInterpolation_exists_complex_unit_gram g p
    have hw (a d : R) :
        ‖(forestInterpolation g p (b (contractionResidualBlack h a))
          (w (contractionResidualWhite h d)) : ℂ)‖ ≤ 1 := by
      rw [← hv]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hn,hn,one_mul])
    have hW (K : Matrix (Fin q) (Fin q) ℂ) (hK : ∀ i j, ‖K i j‖ ≤ M) :
        ‖wickResidualMatrix tree b w K t h a d‖ ≤ M := by
      unfold wickResidualMatrix
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw a d)).trans (hK _ _)
    by_cases hd : d = j
    · subst d
      unfold F
      rw [Matrix.updateCol_self]
      apply hW
      intro a' d'
      by_cases ha : a = i <;> simp [ha, hM, zero_le_one.trans hM]
    · by_cases hd' : d < j
      · simpa [F,Matrix.updateCol_ne,hd,shellFirstResidualColumn,hd'] using hW L hL
      · simpa [F,Matrix.updateCol_ne,hd,shellFirstResidualColumn,hd'] using hW C hC
  have hDet (t : tree → ℝ) : ‖(F t).det‖ ≤ M' := by
    rw [Matrix.det_apply']
    refine (norm_sum_le _ _).trans ?_
    unfold M'
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro σ _
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
    rw [norm_mul, hsign, one_mul, norm_prod]
    simpa only [R,Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := (Finset.univ : Finset R))
        (fun a _ => norm_nonneg (F t (σ a) a)) (fun a _ => hEntry t (σ a) a)
  have hb := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (Filter.Eventually.of_forall hDet)
  simpa [shellResidualMarkedColumn,F,M',R,cube,Real.volume_Icc_pi,Measure.real] using hb

/-- For a regular endpoint fibre, the selected-line images have already
been used to lift the tree. The remaining signed change is the marked
residual entry on that lift. Once each covariance image series is
summable, the entire fibre converges absolutely, with its original
interpolation cofactor grouped. This is a statement about one fixed
connected history and supplies no estimate over connected orders. -/
theorem vacuumLiftedResidualChanges_hasSum_of_images
    {Γ : Type*} [AddCommGroup Γ] {r m q : ℕ}
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → Fin (r+1)) (h : ContractionHistory q S.toList.length)
    (hc : ContractionHistoryCompatible S.toList b w h)
    (owner : Fin (m+1) → Fin (r+1)) (offset : Fin (m+1) → Γ)
    (sign : ℂ) (endpoint : Fin (r+1) → ℂ)
    (C : Matrix (Fin q) (Fin q) ℂ) (image : Fin q → Fin q → Γ → ℂ)
    (habs : ∀ a d, Summable (fun γ => ‖image a d γ‖))
    (himage : ∀ a d, HasSum (image a d) (C a d)) :
    let U := VacuumSourceLifts Γ owner offset
    let R := Fin (q-S.toList.length)
    let L (u : U) : Matrix (Fin q) (Fin q) ℂ := fun a d =>
      image a d (u.val.1 (b a) - u.val.1 (w d))
    let line (u : U) l := L u (jetKernelOneStepHistoryBlackEmbedding h l)
      (jetKernelOneStepHistoryWhiteEmbedding h l)
    let J := Fin (r+1) ⊕ Fin S.toList.length ⊕ ((R × R) × {γ : Γ // γ ≠ 0})
    let row (v : U × J) :=
      vacuumLiftedFirstChange S b w h sign endpoint endpoint (line v.1) C image v.1.val.1 v.2
    let planar u := outerBBFProduct S b w h sign endpoint (L u)
    Summable (fun v => ‖row v‖) ∧ Summable (fun u => ‖planar u‖) ∧
      HasSum row (outerBBFProduct S b w h sign endpoint C - ∑' u, planar u) := by
  intro U R L line J row planar
  let l (a d : Fin q) := ∑' γ, ‖image a d γ‖
  let M := 1 + ∑ a, ∑ d, l a d
  have hl (a d : Fin q) : 0 ≤ l a d := tsum_nonneg fun _ => norm_nonneg _
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun d _ => hl a d)
  have hlM (a d : Fin q) : l a d ≤ M := by
    refine (Finset.single_le_sum (fun k _ => hl a k) (Finset.mem_univ d)).trans ?_
    exact (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => hl k j)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)
  have hC (a d : Fin q) : ‖C a d‖ ≤ M := by
    rw [← (himage a d).tsum_eq]
    exact (norm_tsum_le_tsum_norm (habs a d)).trans (hlM a d)
  have hL (u : U) (a d : Fin q) : ‖L u a d‖ ≤ M :=
    ((habs a d).le_tsum _ (fun _ _ => norm_nonneg _)).trans (hlM a d)
  let K := (Fintype.card (Equiv.Perm R) : ℝ) * M^(q-S.toList.length)
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hM) _)
  let A := ‖sign * ∏ v, endpoint v‖
  let T (u : U) := ‖contractionCovarianceProduct (L u) h‖
  have hTree : Summable T :=
    (vacuumSourceLift_product_hasSum_of_images S hS b w h hc owner offset image C habs himage).1
  let I := R × R
  let Z := {γ : Γ // γ ≠ 0}
  let f (i : I) := (contractionResidualBlack h i.1,contractionResidualWhite h i.2)
  have hiSum (u : U) (i : I) :
      let g (γ : Z) := ‖image (f i).1 (f i).2 (u.val.1 (b (f i).1) - u.val.1 (w (f i).2) + γ.val)‖
      Summable g ∧ (∑' γ, g γ) ≤ l (f i).1 (f i).2 := by
    intro g
    let e (γ : Z) := u.val.1 (b (f i).1) - u.val.1 (w (f i).2) + γ.val
    have hi : Function.Injective e := fun _ _ hh => Subtype.ext (add_left_cancel hh)
    exact ⟨(habs _ _).comp_injective hi,tsum_comp_le_tsum_of_inj (habs _ _) (fun _ => norm_nonneg _) hi⟩
  let res (u : U) (i : I) (γ : Z) := ‖row (u,.inr (.inr (i,γ)))‖
  have hRes (u : U) (i : I) :
      Summable (res u i) ∧ (∑' γ, res u i γ) ≤ (A*T u*K) * l (f i).1 (f i).2 := by
    let e (γ : Z) := u.val.1 (b (f i).1) - u.val.1 (w (f i).2) + γ.val
    let g (γ : Z) := ‖image (f i).1 (f i).2 (e γ)‖
    have hle (γ : Z) : res u i γ ≤ (A*T u*K) * g γ := by
      have hcf := markedColumn_norm_le_of_entryBound S b w h C (L u) hM hC (hL u) i.1 i.2
      have he : res u i γ = (A*T u) * g γ *
          ‖shellResidualMarkedColumn S b w h C (L u) i.2 (Pi.single i.1 1)‖ := by
        change ‖((sign * (∏ v, endpoint v)) * ∏ l, line u l) *
          (image (f i).1 (f i).2 (e γ) *
            shellResidualMarkedColumn S b w h C (L u) i.2 (Pi.single i.1 1))‖ = _
        have hline : (∏ l, line u l) = contractionCovarianceProduct (L u) h :=
          (torusFirstStep_contractionCovarianceProduct_eq_selectedLines (L u) h).symm
        rw [hline]
        simp only [norm_mul, A,T,g, mul_assoc]
      rw [he, mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcf (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
    have hg : Summable (fun γ => (A*T u*K) * g γ) := (hiSum u i).1.mul_left _
    have hr := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    refine ⟨hr,(hr.tsum_le_tsum hle hg).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hiSum u i).2 (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK)
  have hr (u : U) : Summable (fun v : I × Z => res u v.1 v.2) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun i => (hRes u i).1, Summable.of_finite⟩
  have ht (u : U) : (∑' v : I × Z, res u v.1 v.2) ≤
      A*T u*K * ∑ i : I, l (f i).1 (f i).2 := by
    rw [(hr u).tsum_prod, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hRes u i).2
  have hd : Summable (fun u : U => ∑' v : I × Z, res u v.1 v.2) := by
    apply (((hTree.mul_left A).mul_right K).mul_right _).of_nonneg_of_le
    · intro u
      exact tsum_nonneg fun _ => norm_nonneg _
    · exact ht
  have hz₀ (u : U) (i : Fin (r+1)) : row (u,.inl i) = 0 := by
    have hzero : outerFirstChangedFactor endpoint endpoint i = 0 := by
      unfold outerFirstChangedFactor
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    change sign * outerFirstChangedFactor endpoint endpoint i * _ * _ = 0
    simp only [hzero, mul_zero, zero_mul]
  have hz₁ (u : U) (i : Fin S.toList.length) : row (u,.inr (.inl i)) = 0 := by
    have hzero : outerFirstChangedFactor (line u) (line u) i = 0 := by
      unfold outerFirstChangedFactor
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    change sign * (∏ v, endpoint v) * outerFirstChangedFactor (line u) (line u) i * _ = 0
    simp only [hzero, mul_zero, zero_mul]
  have hrow (u : U) : Summable (fun v : J => ‖row (u,v)‖) :=
    Summable.sum _ Summable.of_finite (Summable.sum _ Summable.of_finite (hr u))
  have hz (u : U) : (∑' v : J, ‖row (u,v)‖) = ∑' v : I × Z, res u v.1 v.2 := by
    let R₁ (v : Fin S.toList.length ⊕ (I × Z)) := ‖row (u,.inr v)‖
    have hR₁ : Summable R₁ := Summable.sum _ Summable.of_finite (hr u)
    rw [Summable.tsum_sum (f := fun v : J => ‖row (u,v)‖) Summable.of_finite hR₁]
    change (∑' i : Fin (r+1), ‖row (u,.inl i)‖) + (∑' v, R₁ v) = _
    rw [Summable.tsum_sum (f := R₁) Summable.of_finite (hr u)]
    change (∑' i : Fin (r+1), ‖row (u,.inl i)‖) +
      ((∑' i : Fin S.toList.length, ‖row (u,.inr (.inl i))‖) + ∑' v : I × Z, res u v.1 v.2) = _
    simp only [hz₀,hz₁,norm_zero,tsum_zero,zero_add]
  have hmass : Summable (fun v : U × J => ‖row v‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrow, hd.congr (fun u => (hz u).symm)⟩
  have hcomp := vacuumLiftedComparison_hasSum_of_mass S hS b w h hc owner offset sign endpoint
    (fun _ => endpoint) line C image habs himage hmass
  have he (u : U) : (∏ l, line u l) = contractionCovarianceProduct (L u) h :=
    (torusFirstStep_contractionCovarianceProduct_eq_selectedLines (L u) h).symm
  simpa only [he,planar,outerBBFProduct] using And.intro hmass hcomp

end TiltedIsing.Impl.RG.Packet3

