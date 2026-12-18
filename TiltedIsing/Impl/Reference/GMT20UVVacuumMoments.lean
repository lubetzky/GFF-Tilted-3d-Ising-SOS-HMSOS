-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityNormalizationDictionary
import TiltedIsing.Impl.RG.TruncatedExpectationIndependentFamily
import TiltedIsing.Impl.RG.ReferenceDensityShellBubble
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # Chiral vacuum moments of the finite UV band

The paired Fourier densities retain their two ordered fields. The
single-chirality moments can be tested before the interaction sum joins
the two chirality blocks.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The finite Gaussian moment of the ordered density insertions of one
chirality, with a periodic momentum on each insertion. -/
noncomputable def gmt20UVChiralMoment (L : ℝ) (hL : 0 < L) (N : ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) ℂ)
    (ω : Bool) {r : ℕ} (p : Fin r → ℤ × ℤ) : ℂ :=
  gaussianCovarianceFunctional C
    (List.ofFn fun i => referenceDensityTorusDensityFourier L hL N ω (p i)).prod

private theorem chiralMoment_eq_detSum (L : ℝ) (hL : 0 < L) (N : ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) ℂ)
    (ω : Bool) {r : ℕ} (p : Fin r → ℤ × ℤ) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    gmt20UVChiralMoment L hL N C ω p =
      ∑ a : Fin r → Fin d × Fin d,
        (∏ i, referenceDensityTorusDensityMatrix L hL N ω (p i) (a i).1 (a i).2) *
          (C.submatrix (fun i => (a i).1) (fun i => (a i).2)).det := by
  intro d
  let F := MultilinearMap.mkPiAlgebraFin ℂ r (Algebra d)
  let A := fun i => referenceDensityTorusDensityMatrix L hL N ω (p i)
  have hd (i : Fin r) :
      referenceDensityTorusDensityFourier L hL N ω (p i) =
        ∑ a : Fin d × Fin d, A i a.1 a.2 • pair a.1 a.2 := by
    rw [Fintype.sum_prod_type]
    rfl
  change gaussianCovarianceFunctional C
    (F (fun i => referenceDensityTorusDensityFourier L hL N ω (p i))) = _
  simp_rw [hd]
  rw [F.map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [F.map_smul_univ, map_smul, smul_eq_mul]
  congr 1
  exact gaussianCovarianceFunctional_pairWord C _ _

/-- With a symmetric Fourier covariance, reversing all density transfers
preserves the chiral moment. The reindexing exchanges the black and white
labels and transposes the Wick determinant. -/
theorem gmt20UVChiralMoment_neg_transfer (L : ℝ) (hL : 0 < L) (N : ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) ℂ)
    (hC : C.transpose = C) (ω : Bool) {r : ℕ} (p : Fin r → ℤ × ℤ) :
    gmt20UVChiralMoment L hL N C ω (fun i => -p i) =
      gmt20UVChiralMoment L hL N C ω p := by
  classical
  rw [chiralMoment_eq_detSum, chiralMoment_eq_detSum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.prodComm _ _) _ _ fun a => ?_
  have hd (i : Fin r) :
      referenceDensityTorusDensityMatrix L hL N ω (-p i) (a i).1 (a i).2 =
        referenceDensityTorusDensityMatrix L hL N ω (p i) (a i).2 (a i).1 := by
    unfold referenceDensityTorusDensityMatrix
    have hp : (referenceDensityTorusDecode L hL N (a i).2).2.val -
          (referenceDensityTorusDecode L hL N (a i).1).2.val =
        -((referenceDensityTorusDecode L hL N (a i).1).2.val -
          (referenceDensityTorusDecode L hL N (a i).2).2.val) := (neg_sub _ _).symm
    have he (u v : ℤ × ℤ) : (u.1 - v.1, u.2 - v.2) = u - v := rfl
    simp only [he, hp]
    congr 1
    apply propext
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, neg_eq_iff_eq_neg.mpr h₃⟩,
      fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, neg_eq_iff_eq_neg.mp h₃⟩⟩
  have hm :
      C.submatrix (fun i => (a i).2) (fun i => (a i).1) =
        (C.submatrix (fun i => (a i).1) (fun i => (a i).2)).transpose := by
    ext i j
    exact (congrFun (congrFun hC (a i).2) (a j).1).symm
  change (∏ i, referenceDensityTorusDensityMatrix L hL N ω (-p i) (a i).1 (a i).2) *
      (C.submatrix (fun i => (a i).1) (fun i => (a i).2)).det =
    (∏ i, referenceDensityTorusDensityMatrix L hL N ω (p i) (a i).2 (a i).1) *
      (C.submatrix (fun i => (a i).2) (fun i => (a i).1)).det
  simp only [hd, hm, Matrix.det_transpose]

private theorem band_diagonal_odd
    (L : ℝ) (h : ℤ) (ω : Bool) (n : ℤ × ℤ) :
    referenceDensityScalePropagator L h ω
      (referenceDensityQuarterTurn (referenceDensityQuarterTurn n)) =
      -referenceDensityScalePropagator L h ω n := by
  unfold referenceDensityScalePropagator
  rw [referenceDensityScaleCutoff_quarterTurn, referenceDensityScaleCutoff_quarterTurn]
  have hn : referenceDensityShellMomentum L
      (referenceDensityQuarterTurn (referenceDensityQuarterTurn n)) =
        -referenceDensityShellMomentum L n := by
    rw [referenceDensityShellMomentum_eq_physicalModeMomentum,
      referenceDensityPhysicalModeMomentum_quarterTurn,
      referenceDensityPhysicalModeMomentum_quarterTurn]
    rfl
  rw [hn]
  have hD (q : ℝ × ℝ) :
      referenceDensityShellDispersion ω (-q) = -referenceDensityShellDispersion ω q := by
    cases ω <;> apply Complex.ext <;> simp [referenceDensityShellDispersion,
      referenceDensityDiracDispersion]
  rw [hD, div_neg]

/-- An odd number of density insertions has zero chiral expectation on every
finite antiperiodic band. Reflection of the retained momenta reverses all
transfers and contributes one minus sign per Wick pair. -/
theorem gmt20UVChiralMoment_eq_zero_of_odd (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h k : ℤ) (ω : Bool) {r : ℕ} (hr : Odd r) (p : Fin r → ℤ × ℤ) :
    gmt20UVChiralMoment L hL N (-referenceUV_bandCovariance L hL h k N) ω p = 0 := by
  classical
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  let C := -referenceUV_bandCovariance L hL h k N
  let K := referenceDensityRetainedQuarterTurn L hL N
  let F := referenceDensityTorusFieldModeEquiv L hL N
  let e : Fin d ≃ Fin d := F.symm.trans ((Equiv.refl Bool).prodCongr (K.trans K)) |>.trans F
  have hdecode (i : Fin d) :
      referenceDensityTorusDecode L hL N (e i) =
        ((referenceDensityTorusDecode L hL N i).1,
          K (K (referenceDensityTorusDecode L hL N i).2)) := by
    simp only [referenceDensityTorusDecode, e, Equiv.trans_apply, F, Equiv.symm_apply_apply]
    rfl
  have hK (a : ReferenceDensityRetainedMode L hL N) :
      (K (K a)).val = referenceDensityQuarterTurn (referenceDensityQuarterTurn a.val) := rfl
  have hcov (i j : Fin d) : C (e i) (e j) = -C i j := by
    by_cases hij : i = j
    · subst j
      simp only [C, Matrix.neg_apply, referenceUV_bandCovariance, Matrix.diagonal_apply_eq,
        hdecode, hK, band_diagonal_odd L]
      ring
    · simp [C, referenceUV_bandCovariance, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (fun h => hij (e.injective h))]
  have hD (q : ℤ × ℤ) (i j : Fin d) :
      referenceDensityTorusDensityMatrix L hL N ω (-q) (e i) (e j) =
        referenceDensityTorusDensityMatrix L hL N ω q i j := by
    unfold referenceDensityTorusDensityMatrix
    have hp (a b : ℤ × ℤ) :
        referenceDensityQuarterTurn (referenceDensityQuarterTurn a) -
          referenceDensityQuarterTurn (referenceDensityQuarterTurn b) = -(a-b) := by
      ext <;> simp [referenceDensityQuarterTurn] <;> omega
    have hPair (a b : ℤ × ℤ) : (a.1-b.1, a.2-b.2) = a-b := rfl
    simp only [hdecode, hK, hPair, hp, neg_inj]
  have hs : C.transpose = C := by
    simp [C, referenceUV_bandCovariance]
  let M : (Fin r → ℤ × ℤ) → ℂ := gmt20UVChiralMoment L hL N C ω
  have he : M (fun i => -p i) = -M p := by
    change gmt20UVChiralMoment L hL N C ω (fun i => -p i) =
      -gmt20UVChiralMoment L hL N C ω p
    rw [chiralMoment_eq_detSum, chiralMoment_eq_detSum, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv
      (Equiv.piCongrRight fun _ : Fin r => (e.symm.prodCongr e.symm)) _ _ fun a => ?_
    let b : Fin r → Fin d × Fin d := fun i => (e.symm (a i).1, e.symm (a i).2)
    have hb₁ (i : Fin r) : e (b i).1 = (a i).1 := e.apply_symm_apply _
    have hb₂ (i : Fin r) : e (b i).2 = (a i).2 := e.apply_symm_apply _
    have hm : C.submatrix (fun i => (a i).1) (fun i => (a i).2) =
        -(C.submatrix (fun i => (b i).1) (fun i => (b i).2)) := by
      ext i j
      simpa only [Matrix.submatrix_apply, Matrix.neg_apply, hb₁ i, hb₂ j] using
        hcov (b i).1 (b j).2
    change _ = -((∏ i, referenceDensityTorusDensityMatrix L hL N ω (p i) (b i).1 (b i).2) *
      (C.submatrix (fun i => (b i).1) (fun i => (b i).2)).det)
    rw [hm, Matrix.det_neg, Fintype.card_fin, hr.neg_one_pow, neg_one_mul]
    simp only [show ∀ i : Fin r,
      referenceDensityTorusDensityMatrix L hL N ω (-p i) (a i).1 (a i).2 =
        referenceDensityTorusDensityMatrix L hL N ω (p i) (b i).1 (b i).2 from fun i => by
          simpa only [hb₁ i, hb₂ i] using hD (p i) (b i).1 (b i).2, mul_neg]
  have hb := (gmt20UVChiralMoment_neg_transfer L hL N C hs ω p).symm.trans he
  change M p = 0
  linear_combination hb / 2

private theorem band_flip_propagator (L : ℝ) (h : ℤ) (ω : Bool) (n : ℤ × ℤ) :
    referenceDensityScalePropagator L h (!ω) n =
      -(starRingEnd ℂ) (referenceDensityScalePropagator L h ω n) := by
  have hD (q : ℝ × ℝ) :
      referenceDensityShellDispersion (!ω) q =
        -(starRingEnd ℂ) (referenceDensityShellDispersion ω q) := by
    cases ω <;> apply Complex.ext <;> simp [referenceDensityShellDispersion,
      referenceDensityDiracDispersion, Complex.mul_re, Complex.mul_im]
  simp [referenceDensityScalePropagator, hD, div_neg]

/-- The opposite-chirality Fourier moment is the complex conjugate, with
the sign from conjugating the Dirac inverse at each Wick pair. -/
theorem gmt20UVChiralMoment_flip (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h k : ℤ) (ω : Bool) {r : ℕ} (p : Fin r → ℤ × ℤ) :
    let C := -referenceUV_bandCovariance L hL h k N
    gmt20UVChiralMoment L hL N C (!ω) p =
      (-1 : ℂ)^r * (starRingEnd ℂ) (gmt20UVChiralMoment L hL N C ω p) := by
  classical
  intro C
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  let F := referenceDensityTorusFieldModeEquiv L hL N
  let e : Fin d ≃ Fin d :=
    (F.symm.trans (Equiv.boolNot.prodCongr (Equiv.refl _))).trans F
  have hdecode (i : Fin d) :
      referenceDensityTorusDecode L hL N (e i) =
        (!(referenceDensityTorusDecode L hL N i).1,
          (referenceDensityTorusDecode L hL N i).2) := by
    simp only [referenceDensityTorusDecode, e, Equiv.trans_apply, F, Equiv.symm_apply_apply]
    rfl
  have hcov (i j : Fin d) : C (e i) (e j) = -(starRingEnd ℂ) (C i j) := by
    by_cases hij : i = j
    · subst j
      simp only [C, Matrix.neg_apply, referenceUV_bandCovariance, Matrix.diagonal_apply_eq,
        hdecode, band_flip_propagator, map_neg, map_mul, map_pow, map_sub, Complex.conj_ofReal]
      ring
    · simp [C, referenceUV_bandCovariance, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (fun he => hij (e.injective he))]
  have hD (q : ℤ × ℤ) (i j : Fin d) :
      referenceDensityTorusDensityMatrix L hL N (!ω) q (e i) (e j) =
        (starRingEnd ℂ) (referenceDensityTorusDensityMatrix L hL N ω q i j) := by
    simp [referenceDensityTorusDensityMatrix, hdecode]
    split_ifs <;> simp
  rw [chiralMoment_eq_detSum, chiralMoment_eq_detSum, map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv
    (Equiv.piCongrRight fun _ : Fin r => (e.symm.prodCongr e.symm)) _ _ fun a => ?_
  let b : Fin r → Fin d × Fin d := fun i => (e.symm (a i).1, e.symm (a i).2)
  have hb₁ (i : Fin r) : e (b i).1 = (a i).1 := e.apply_symm_apply _
  have hb₂ (i : Fin r) : e (b i).2 = (a i).2 := e.apply_symm_apply _
  have hm : C.submatrix (fun i => (a i).1) (fun i => (a i).2) =
      -((C.submatrix (fun i => (b i).1) (fun i => (b i).2)).map (starRingEnd ℂ)) := by
    ext i j
    simpa only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.map_apply, hb₁ i, hb₂ j]
      using hcov (b i).1 (b j).2
  change _ = (-1 : ℂ)^r * (starRingEnd ℂ)
    ((∏ i, referenceDensityTorusDensityMatrix L hL N ω (p i) (b i).1 (b i).2) *
      (C.submatrix (fun i => (b i).1) (fun i => (b i).2)).det)
  rw [hm, Matrix.det_neg, Fintype.card_fin]
  have hdet (X : Matrix (Fin r) (Fin r) ℂ) :
      (X.map (starRingEnd ℂ)).det = (starRingEnd ℂ) X.det :=
    ((starRingEnd ℂ).map_det X).symm
  rw [hdet]
  simp only [show ∀ i : Fin r,
    referenceDensityTorusDensityMatrix L hL N (!ω) (p i) (a i).1 (a i).2 =
      (starRingEnd ℂ) (referenceDensityTorusDensityMatrix L hL N ω (p i) (b i).1 (b i).2)
        from fun i => by simpa only [hb₁ i, hb₂ i] using hD (p i) (b i).1 (b i).2,
    map_mul, map_prod]
  ring

private theorem chiralDensity_mem (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (p : ℤ × ℤ) :
    referenceDensityTorusDensityFourier L hL N ω p ∈ Submodule.span ℂ
      (gaussianColourWordsOn {i | (referenceDensityTorusDecode L hL N i).1 = ω}) := by
  unfold referenceDensityTorusDensityFourier bilinearForm
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  simp only [referenceDensityTorusDensityMatrix]
  split_ifs with h
  · apply Submodule.smul_mem
    have he : pair i j = gaussianColourWord (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) := by
      simp [gaussianColourWord, pair, psiB, psiW, blackVector, whiteVector]
    rw [he]
    exact Submodule.subset_span ⟨1, 1, _, _, fun _ => h.1, fun _ => h.2.1, rfl⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _

private theorem list_prod_density_split {n : ℕ} {A : Type*} (s : List A)
    (U V : A → Algebra n) (hU : ∀ a, GrassmannEven (U a)) :
    (s.map fun a => U a * V a).prod = (s.map U).prod * (s.map V).prod := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hc : Commute ((s.map U).prod) (V a) := by
      apply Commute.list_prod_left
      intro u hu
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      exact (hU i).commute _
    rw [mul_assoc, ← mul_assoc (V a), ← hc.eq, mul_assoc, mul_assoc]

/-- The actual finite density interaction has nonnegative vacuum moments
at all orders for real coupling and nonnegative Fourier interaction.
Odd orders vanish and even orders are sums of squared chiral moments. -/
theorem gmt20UV_densityInteraction_vacuumMoment_nonneg (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h k : ℤ) (g : ℝ) (v : ℤ × ℤ → ℝ) (hv : ∀ p, 0 ≤ v p) (r : ℕ) :
    0 ≤ (gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h k N)
      (referenceDensityTorusInteraction L hL N (g : ℂ) (fun p => (v p : ℂ)) ^ r)).re := by
  classical
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  let C := -referenceUV_bandCovariance L hL h k N
  let E := gaussianCovarianceFunctional C
  let S := referenceDensityTorusDifferenceSet L hL N
  let U := referenceDensityTorusDensityFourier L hL N true
  let V := fun p : ℤ × ℤ => referenceDensityTorusDensityFourier L hL N false (-p)
  let coeff (p : ℤ × ℤ) : ℂ := (g : ℂ) * (L : ℂ)^2 * (v p : ℂ)
  let F := MultilinearMap.mkPiAlgebraFin ℂ r (Algebra d)
  have hu (p : ℤ × ℤ) : GrassmannEven (U p) := bilinearForm_even _
  have hs (ω : Bool) (p : Fin r → ℤ × ℤ) :
      (List.ofFn fun i => referenceDensityTorusDensityFourier L hL N ω (p i)).prod ∈
        Submodule.span ℂ (gaussianColourWordsOn
          {i | (referenceDensityTorusDecode L hL N i).1 = ω}) := by
    simpa only [List.map_ofFn, Function.comp_def] using
      gaussianColourWordsOn_list_prod _ (referenceDensityTorusDensityFourier L hL N ω)
        (List.ofFn p) (fun a _ => chiralDensity_mem L hL N ω a)
  have hcross : ∀ i : Fin d, (referenceDensityTorusDecode L hL N i).1 = true →
      ∀ j : Fin d, (referenceDensityTorusDecode L hL N j).1 = false →
        C i j = 0 ∧ C j i = 0 := by
    intro i hi j hj
    have hne : i ≠ j := by
      rintro rfl
      simp [hi] at hj
    simp [C, referenceUV_bandCovariance, Matrix.diagonal_apply_ne _ hne,
      Matrix.diagonal_apply_ne _ hne.symm]
  have hm (p : Fin r → ℤ × ℤ) :
      E ((List.ofFn fun i => U (p i) * V (p i)).prod) =
        gmt20UVChiralMoment L hL N C true p *
          gmt20UVChiralMoment L hL N C false (fun i => -p i) := by
    have hh := list_prod_density_split (List.ofFn p) U V hu
    simp only [List.map_ofFn, Function.comp_def] at hh
    rw [hh]
    simpa only [List.map_ofFn, gmt20UVChiralMoment, U, V, E] using
      gaussianCovarianceFunctional_supported_mul C
        {i | (referenceDensityTorusDecode L hL N i).1 = true}
        {i | (referenceDensityTorusDecode L hL N i).1 = false}
        hcross (hs true p) (hs false (fun i => -p i))
  have hV : referenceDensityTorusInteraction L hL N (g : ℂ) (fun p => (v p : ℂ)) =
      ∑ p : {p // p ∈ S}, coeff p.val • (U p.val * V p.val) := by
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach S (fun p => coeff p • (U p * V p))).symm
  change 0 ≤ (E (referenceDensityTorusInteraction L hL N (g : ℂ)
    (fun p => (v p : ℂ)) ^ r)).re
  have hf (x : Algebra d) : F (fun _ => x) = x^r :=
    MultilinearMap.mkPiAlgebraFin_apply_const x
  rw [← hf]
  rw [hV, F.map_sum, map_sum]
  simp only [F.map_smul_univ, map_smul, smul_eq_mul]
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro a _
  let p : Fin r → ℤ × ℤ := fun i => (a i).val
  change 0 ≤ ((∏ i, coeff (p i)) *
    E ((List.ofFn fun i => U (p i) * V (p i)).prod)).re
  rw [hm]
  rcases Nat.even_or_odd r with he | ho
  · have hsym : C.transpose = C := by simp [C, referenceUV_bandCovariance]
    rw [gmt20UVChiralMoment_neg_transfer L hL N C hsym]
    have hh := gmt20UVChiralMoment_flip L hL N h k true p
    change gmt20UVChiralMoment L hL N C false p = _ at hh
    rw [he.neg_one_pow, one_mul] at hh
    rw [hh, Complex.mul_conj]
    have hc : (∏ i, coeff (p i)) =
        (((g^r) * ∏ i, (L^2 * v (p i)) : ℝ) : ℂ) := by
      simp only [coeff, mul_assoc, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_prod]
    rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (mul_nonneg (he.pow_nonneg _) (Finset.prod_nonneg fun i _ =>
      mul_nonneg (sq_nonneg L) (hv (p i)))) (Complex.normSq_nonneg _)
  · rw [gmt20UVChiralMoment_eq_zero_of_odd L hL N h k true ho p, zero_mul, mul_zero]
    simp

end TiltedIsing.Impl.Reference

