-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellLineBound
public import TiltedIsing.Impl.RG.InfraredTorusRemainderGram
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Discrete Gram factors for the running source shells -/

public section
open Classical
open scoped BigOperators ComplexConjugate InnerProductSpace ContDiff
namespace TiltedIsing.Impl.RG

/-- Factor a normalized finite spectral sum with independent left and right
multipliers. The same vectors work for all differentiated matrix entries. -/
theorem finiteSpectral_gram_of_mass
    {I L R : Type*} [Fintype I] (v C : ℝ) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (g : I → ℂ) (a : L → I → ℂ) (b : R → I → ℂ)
    (A : L → ℝ) (B : R → ℝ) (hA : ∀ l, 0 ≤ A l) (hB : ∀ r, 0 ≤ B r)
    (ha : ∀ l i, g i ≠ 0 → ‖a l i‖ ≤ A l)
    (hb : ∀ r i, g i ≠ 0 → ‖b r i‖ ≤ B r)
    (hmass : v * ∑ i, ‖g i‖ ≤ C) :
    ∃ U : L → EuclideanSpace ℂ I, ∃ W : R → EuclideanSpace ℂ I,
      (∀ l r, (v : ℂ) * ∑ i, a l i * b r i * g i = ⟪U l, W r⟫_ℂ) ∧
      (∀ l, ‖U l‖ ≤ Real.sqrt C * A l) ∧
      (∀ r, ‖W r‖ ≤ Real.sqrt C * B r) := by
  let U (l : L) : EuclideanSpace ℂ I :=
    WithLp.toLp 2 fun i => (Real.sqrt v : ℂ) * (conj (a l i) * infraredGramLeft (g i))
  let W (r : R) : EuclideanSpace ℂ I :=
    WithLp.toLp 2 fun i => (Real.sqrt v : ℂ) * (b r i * infraredGramRight (g i))
  have hnorm (F : I → ℂ) (M : ℝ) (hM : 0 ≤ M)
      (factor : ℂ → ℂ) (hf : ∀ z, ‖factor z‖ = Real.sqrt ‖z‖)
      (hF : ∀ i, g i ≠ 0 → ‖F i‖ ≤ M) :
      ‖(WithLp.toLp 2 (fun i => (Real.sqrt v : ℂ) * (F i * factor (g i))) :
        EuclideanSpace ℂ I)‖ ≤ Real.sqrt C * M := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num)
      (mul_nonneg (Real.sqrt_nonneg _) hM)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hC]
    calc
      _ ≤ ∑ i, v * (M ^ 2 * ‖g i‖) := by
        apply Finset.sum_le_sum
        intro i _
        change ‖(Real.sqrt v : ℂ) * (F i * factor (g i))‖ ^ 2 ≤ _
        simp only [norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg v), mul_pow, hf,
          Real.sq_sqrt hv, Real.sq_sqrt (norm_nonneg _)]
        by_cases hi : g i = 0
        · simp [hi]
        · gcongr
          exact hF i hi
      _ = (v * ∑ i, ‖g i‖) * M ^ 2 := by
        simp only [← Finset.mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
  refine ⟨U, W, ?_, fun l => hnorm _ _ (hA l) _ (fun z => (infraredGramFactor_norms z).1)
    (fun i hi => by simpa using ha l i hi),
    fun r => hnorm _ _ (hB r) _ (fun z => (infraredGramFactor_norms z).2) (hb r)⟩
  intro l r
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ⟪(Real.sqrt v : ℂ) * (conj (a l i) * infraredGramLeft (g i)),
    (Real.sqrt v : ℂ) * (b r i * infraredGramRight (g i))⟫_ℂ
  simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply]
  have hv' : (Real.sqrt v : ℂ) ^ 2 = (v : ℂ) := by exact_mod_cast Real.sq_sqrt hv
  calc
    _ = (Real.sqrt v : ℂ) ^ 2 * (a l i * b r i *
        (conj (infraredGramLeft (g i)) * infraredGramRight (g i))) := by
      rw [hv', infraredGramFactor_inner]
    _ = _ := by ring

/-- Each momentum coordinate controls its own derivative factor. -/
theorem jetLegMultiplier_norm_le_of_coordinates
    (α : Fin 4) (m : JetMultiIndex) (q : ℝ × ℝ) (R : ℝ)
    (hq : ∀ i, |jetMomentumCoordinate q i| ≤ R) :
    ‖jetLegMultiplier α m q‖ ≤ R ^ m.order := by
  unfold jetLegMultiplier JetMultiIndex.order
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  have hsign : |jetLabelSign α| = 1 := by unfold jetLabelSign; split <;> norm_num
  simp only [norm_pow, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    hsign, one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (hq i) _

/-- The undifferentiated symbol obeys the inverse-scale supremum bound
from the same (G1) hypothesis, using Fourier reconstruction on the
principal square. -/
theorem sourceRGShellBounds_symbol_norm_le
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (w : Fin 2)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi) :
    ‖g w q‖ ≤ c₁ / infraredScale D.shell k := by
  obtain ⟨S⟩ := hg.1.2
  let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u))
    JetMultiIndex.zero JetMultiIndex.zero w
  obtain ⟨hs, hFourier⟩ := jetShellJetSymbol_lattice_fourier D k w g JetMultiIndex.zero JetMultiIndex.zero hm
    (hg.1.1 w) (contDiff_infty.mpr (hg.2 w))
  have hEq : (∑' x : ℤ × ℤ, f x *
      Complex.exp (-Complex.I * (momentumPairing q (x.1, x.2) : ℂ))) = g w q := by
    simpa [f, jetShellJetSymbol] using hFourier q hq
  have he (x : ℤ × ℤ) :
      (sourceRGShellPairing D g).value ((jetBlackLabel w, JetMultiIndex.zero), x)
          ((jetWhiteLabel w, JetMultiIndex.zero), 0) = f x := by
    fin_cases w <;> simp [sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, f]
  have hl := S.line_summable (jetBlackLabel w, JetMultiIndex.zero)
    (jetWhiteLabel w, JetMultiIndex.zero)
  have hbound := S.line_bound (jetBlackLabel w, JetMultiIndex.zero)
    (jetWhiteLabel w, JetMultiIndex.zero)
  simp_rw [he] at hl hbound
  have hnorm (x : ℤ × ℤ) : ‖f x *
      Complex.exp (-Complex.I * (momentumPairing q (x.1, x.2) : ℂ))‖ = ‖f x‖ := by
    rw [norm_mul, Complex.norm_exp]
    simp [Complex.mul_re]
  rw [← hEq]
  refine (norm_tsum_le_tsum_norm (hs.congr (fun x => (hnorm x).symm))).trans ?_
  simp_rw [hnorm]
  refine (hs.tsum_le_tsum (fun x => ?_) hl).trans ?_
  · exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
      (mul_nonneg S.kappa_nonneg (Real.sqrt_nonneg _)))
  · simpa [JetMultiIndex.order, JetMultiIndex.zero] using hbound

/-- Uniform discrete Gram factors for all derivative labels of one
actual running shell. The normalized reciprocal counting bound
depends only on the allowed shapes, stopping threshold and adaptation.
The kernel uses the same local boundary gauge as its twisted images. -/
theorem sourceRGShellBounds_torus_gram
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (P : InfraredTorusPeriodBasis Γ) (B b N cstar : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hc : 0 < cstar)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (w : Fin 2)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hstop : cstar ≤ N * infraredScale D.shell k) :
    let s := infraredScale D.shell k
    let L := max 1 ‖jetAdaptedMomentumInverse D‖
    let C := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * L ^ 2 * c₁
    let I := AddChar ((ℤ × ℤ) ⧸ Γ) ℂ
    ∃ U W : JetMultiIndex → (ℤ × ℤ) → EuclideanSpace ℂ I,
      (∀ m m' x y, infraredTorusImageCovariance Γ τ
        (jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w)
        (x - y) = ⟪U m x, W m' y⟫_ℂ) ∧
      (∀ m x, ‖U m x‖ ≤ Real.sqrt (C * s) * (2 * L * s) ^ m.order) ∧
      (∀ m y, ‖W m y‖ ≤ Real.sqrt (C * s) * (2 * L * s) ^ m.order) := by
  intro s L C I
  obtain ⟨S⟩ := hg.1.2
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 0 ≤ L := by linarith
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  let point (χ : I) := infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
  let v : ℝ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹
  have hradius (q : ℝ × ℝ) (hq : g w q ≠ 0) : momentumNorm q ≤ 2 * L * s := by
    let z : ℂ := ⟨q.1, q.2⟩
    have hz := jetShell_adaptedAnnulus_le_lowRadius D le_rfl z (hg.1.1 w hq)
    rw [← jetKernelOneStep_momentumNorm] at hz
    exact hz.trans (by
      rw [show 2 * L * s = L * (2 * s) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hsup (q : ℝ × ℝ) : ‖g w q‖ ≤ c₁ / s := by
    by_cases hq : g w q = 0
    · rw [hq, norm_zero]
      positivity
    apply sourceRGShellBounds_symbol_norm_le D k κ c₁ cΓ g w hm hg
    let z : ℂ := ⟨q.1, q.2⟩
    have hz := (jetShell_adaptedAnnulus_le_lowRadius D le_rfl z (hg.1.1 w hq)).trans_lt hm
    exact ⟨(Complex.abs_re_le_norm z).trans hz.le, (Complex.abs_im_le_norm z).trans hz.le⟩
  have hstop' : cstar ≤ N * (L * s) :=
    hstop.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs.le hL) hN.le)
  have hmass : v * ∑ χ : I, ‖g w (point χ)‖ ≤ C * s := by
    have h := infraredTorus_basis_symbol_mass Γ P B b N (L * s) cstar (c₁ / s)
      hB hb hN (by positivity) hc (by positivity) hstop' hupper hlower τ hτ (g w) hsup
      (fun q hq => by
        by_contra hz
        exact (not_lt_of_ge (hradius q hz)) (by linarith))
    refine h.trans_eq ?_
    dsimp only [C]
    field_simp
  let wave (χ : I) (x : ℤ × ℤ) :=
    Complex.exp (Complex.I * (momentumPairing (point χ) (x.1, x.2) : ℂ))
  let a (l : JetMultiIndex × (ℤ × ℤ)) (χ : I) :=
    jetLegMultiplier (jetBlackLabel w) l.1 (point χ) * wave χ l.2
  let b' (l : JetMultiIndex × (ℤ × ℤ)) (χ : I) :=
    jetLegMultiplier (jetWhiteLabel w) l.1 (point χ) * wave χ (-l.2)
  let bound (l : JetMultiIndex × (ℤ × ℤ)) := (2 * L * s) ^ l.1.order
  have hbound (α : Fin 4) (l : JetMultiIndex × (ℤ × ℤ)) (χ : I)
      (hχ : g w (point χ) ≠ 0) : ‖jetLegMultiplier α l.1 (point χ)‖ ≤ bound l := by
    apply jetLegMultiplier_norm_le_of_coordinates
    intro i
    let z : ℂ := ⟨(point χ).1, (point χ).2⟩
    have hz : ‖z‖ ≤ 2 * L * s := by
      rw [← jetKernelOneStep_momentumNorm]
      exact hradius _ hχ
    fin_cases i
    · exact (Complex.abs_re_le_norm z).trans hz
    · exact (Complex.abs_im_le_norm z).trans hz
  obtain ⟨U, W, hUW, hU, hW⟩ := finiteSpectral_gram_of_mass v (C * s) (by positivity)
    (by dsimp only [C]; positivity) (fun χ : I => g w (point χ)) a b' bound bound
    (fun l => by dsimp [bound]; positivity) (fun l => by dsimp [bound]; positivity)
    (fun l χ hχ => by
      simpa [a, wave, norm_mul, Complex.norm_exp_I_mul_ofReal] using
        hbound (jetBlackLabel w) l χ hχ)
    (fun l χ hχ => by
      simpa [b', wave, norm_mul, Complex.norm_exp_I_mul_ofReal] using
        hbound (jetWhiteLabel w) l χ hχ)
    hmass
  refine ⟨fun m x => U (m, x), fun m y => W (m, y), ?_, fun m x => hU (m, x),
    fun m y => hW (m, y)⟩
  intro m m' x y
  obtain ⟨habs, hFourier⟩ := jetShellJetSymbol_lattice_fourier D k w g m m' hm
    (hg.1.1 w) (contDiff_infty.mpr (hg.2 w))
  rw [infraredTorusImageCovariance_fourier_of_lattice_fourier Γ τ hτ _ habs _ hFourier,
    ← hUW]
  rw [show (v : ℂ) = (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ by simp [v]]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  have hw : wave χ x * wave χ (-y) = wave χ (x - y) := by
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub,
      Int.cast_neg, Int.cast_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_sub]
    ring
  change jetShellJetSymbol w (g w) m m' (point χ) * wave χ (x - y) = _
  rw [← hw]
  unfold a b' jetShellJetSymbol
  ring

/-- The actual shifted-grid covariance in a periodic gauge. A unitary
change of gauge preserves each differentiated row norm. -/
@[expose] noncomputable def finiteVolumeJetGaugeShell
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (g : (ℝ × ℝ) → ℂ) (w : Fin 2)
    (m m' : JetMultiIndex) (q : (ℤ × ℤ) ⧸ Γ) : ℂ :=
  τ (infraredTorusImageEquiv Γ (q, 0)) * jetFiniteVolumeShellJet Γ τ g w m m' q

/-- A single Gram system for the periodic-gauge pairing on the quotient.
The finite Fourier basis handles all derivative orders at once. -/
theorem sourceRGShellBounds_quotient_gram
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (P : InfraredTorusPeriodBasis Γ) (B b N cstar : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hc : 0 < cstar)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (w : Fin 2)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hstop : cstar ≤ N * infraredScale D.shell k) :
    let Q := (ℤ × ℤ) ⧸ Γ
    let s := infraredScale D.shell k
    let L := max 1 ‖jetAdaptedMomentumInverse D‖
    let C := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * L ^ 2 * c₁
    let I := AddChar Q ℂ
    ∃ U W : JetMultiIndex → Q → EuclideanSpace ℂ I,
      (∀ m m' x y, finiteVolumeJetGaugeShell Γ τ (g w) w m m' (x - y) =
        ⟪U m x, W m' y⟫_ℂ) ∧
      (∀ m x, ‖U m x‖ ≤ Real.sqrt (C * s) * (2 * L * s) ^ m.order) ∧
      (∀ m y, ‖W m y‖ ≤ Real.sqrt (C * s) * (2 * L * s) ^ m.order) := by
  intro Q s L C I
  obtain ⟨U, W, hGram, hU, hW⟩ :=
    sourceRGShellBounds_torus_gram Γ P B b N cstar hB hb hN hc hupper hlower
      τ hτ D k κ c₁ cΓ g w hm hg hstop
  let lift (q : Q) := infraredTorusImageEquiv Γ (q, 0)
  refine ⟨fun m x => (τ (lift x))⁻¹ • U m (lift x),
    fun m y => (τ (lift y))⁻¹ • W m (lift y), ?_, ?_, ?_⟩
  · intro m m' x y
    rw [inner_smul_left, inner_smul_right, ← hGram]
    have ht : ∀ z, conj ((τ z)⁻¹) = τ z := by
      intro z
      have h := Complex.inv_def (τ z)
      simp only [Complex.normSq_eq_norm_sq, hτ, one_pow, inv_one, Complex.ofReal_one, mul_one] at h
      rw [h, starRingEnd_self_apply]
    have hdiff : ((lift x - lift y : ℤ × ℤ) : Q) = x - y := by
      rw [QuotientAddGroup.mk_sub, infraredTorusImageEquiv_quotient,
        infraredTorusImageEquiv_quotient]
    have hGauge (f : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
        τ z * infraredTorusImageCovariance Γ τ f z =
          infraredTwistedPeriodization Γ (fun _ => 1) (fun z => τ z * f z) (z : Q) := by
      rw [infraredTorusImageCovariance, ← mul_assoc,
        mul_inv_cancel₀ (τ.val_isUnit z).ne_zero, one_mul]
    unfold finiteVolumeJetGaugeShell
    rw [sourceRGShellBounds_grid_eq_periodization Γ τ hτ D k κ c₁ cΓ g w m m' hm hg,
      ← infraredTorusImageCovariance_lift Γ τ, hGauge, ht, ← mul_assoc,
      ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, hGauge,
      infraredTorusImageEquiv_quotient, hdiff]
  · intro m x
    simpa only [norm_smul, norm_inv, hτ, inv_one, one_mul] using hU m (lift x)
  · intro m y
    simpa only [norm_smul, norm_inv, hτ, inv_one, one_mul] using hW m (lift y)

/-- The gauge used for the quotient Gram vectors keeps the line bound. -/
theorem sourceRGShellBounds_quotient_line_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (w : Fin 2) (m m' : JetMultiIndex)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g) :
    let s := infraredScale D.shell k
    (∑ q : (ℤ × ℤ) ⧸ Γ, ‖finiteVolumeJetGaugeShell Γ τ (g w) w m m' q‖ *
      Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
      c₁ * s ^ (m.order + m'.order) / s := by
  simpa only [finiteVolumeJetGaugeShell, norm_mul, hτ, one_mul] using
    sourceRGShellBounds_grid_line_le Γ τ hτ D k κ c₁ cΓ g w m m' hm hg

end TiltedIsing.Impl.RG
