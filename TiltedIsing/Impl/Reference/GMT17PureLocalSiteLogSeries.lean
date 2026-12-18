-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteScale
import Mathlib.Tactic

/-!
# The site log series of one integration (construction lemma, item N2)

The step `V^{(J+1)} = log ∫ P_{g_J}(dξ)
exp(V̂(φ + ξ))` is carried in the site algebra: if the step exponent is the external image of a site
element `Y`, its logarithm is the external image of the site log series
`S(Y) = Σ_{n ≥ 1} κ_n(Y)/n!` (GMT17 (6.52), arXiv:1406.7710; GMT20 (6.49)–(6.52),
arXiv:1904.07526), which converges by the cluster bound of `GMT17PureLocalSiteCluster`.

## Statement (helpers; no source statement is claimed here)

* `basisTsum b y` (definition): `Σ_U (Σ' n, b.coord U (y n)) • b U`. `map_basisTsum` (PROVEN):
 a linear map between finite free modules commutes with `basisTsum` when the coordinates are
 absolutely summable; `summable_coord_map` (PROVEN): it preserves that summability.
* `siteLogCoefficient C Y n = κ_n^C(Y)/n!`, `siteLogSum C Y = basisTsum (monomialBasis D)
 (siteLogCoefficient C Y)` (definitions). `siteLogCoefficient_zero` (PROVEN): the `n = 0` term is
 `0`. `siteLogCoefficient_siteScale` (PROVEN): scale covariance, from `cumulant_diagSub_siteScale`.
* `stepLogSum_eq_site` (PROVEN; premise: coordinatewise absolute summability of the site series):
 the mode coordinates of the step log series are absolutely summable and
 `stepLogSum g (substitute (ext Y)) = ext (siteLogSum (siteCov B W g) Y)`.
* `summable_siteLogCoefficient` (PROVEN; premises: those of the cluster bound, real constants,
 `4Gδ/a < 1`): the premise of `stepLogSum_eq_site`.
* `siteLogSum_pinned_le` (PROVEN; premises: those of `pinned_coord_cumulant_siteScale_le`): in scale
 units, `Σ_{V ∋ g} |S(W)_V| σ^{-|V|} λ^{|V|} ≤ δ (1 - 4Gδ/a)⁻¹` for every generator `g`. The output
 of one step has rooted activity bounded independently of the number of sites.
* `GMT20Parameters.pureLocalPotential_succ_eq_site` (PROVEN; premises: `scalarPart V^{(J)}_L = 0`,
 a site representation `hrep` of the step-`J` exponent, the summability above): the vacuum factor of
 step `J` is `exp(coord_∅ S)` and `V^{(J+1)}_L = ext(S - coord_∅ S)`, `S = siteLogSum (siteCov B W
 g_J) Y`. A conditional helper; the premises are discharged by a site representation of the
 exponent (open for `J ≥ 1`: it needs the site forms of the subtracted local parts, item N3, and
 of `V^{(J)}`, which this lemma provides inductively).
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock

section BasisTsum

variable {ι ι' M M' : Type*} [Fintype ι] [Fintype ι'] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup M'] [Module ℂ M']

/-- The coordinatewise sum `Σ_U (Σ' n, b.coord U (y n)) • b U` of a sequence along a basis. -/
noncomputable def basisTsum (b : Module.Basis ι ℂ M) (y : ℕ → M) : M :=
  ∑ U, (∑' n, b.coord U (y n)) • b U

theorem coord_basisTsum (b : Module.Basis ι ℂ M) (y : ℕ → M) (U : ι) :
    b.coord U (basisTsum b y) = ∑' n, b.coord U (y n) := by
  classical
  unfold basisTsum
  rw [map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

omit [Fintype ι'] in
theorem summable_coord_map (b : Module.Basis ι ℂ M) (b' : Module.Basis ι' ℂ M')
    (Φ : M →ₗ[ℂ] M') (y : ℕ → M) (hy : ∀ U, Summable fun n => ‖b.coord U (y n)‖) (U' : ι') :
    Summable fun n => ‖b'.coord U' (Φ (y n))‖ := by
  have hexp : ∀ n, b'.coord U' (Φ (y n)) = ∑ V, b.coord V (y n) * b'.coord U' (Φ (b V)) := by
    intro n
    have hy' : y n = ∑ V, b.coord V (y n) • b V := by
      simp only [Module.Basis.coord_apply]; exact (b.sum_repr (y n)).symm
    conv_lhs => rw [hy']
    rw [map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_sum (s := Finset.univ) fun V _ => (hy V).mul_right ‖b'.coord U' (Φ (b V))‖)
  rw [hexp]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp

theorem map_basisTsum (b : Module.Basis ι ℂ M) (b' : Module.Basis ι' ℂ M')
    (Φ : M →ₗ[ℂ] M') (y : ℕ → M) (hy : ∀ U, Summable fun n => ‖b.coord U (y n)‖) :
    Φ (basisTsum b y) = basisTsum b' fun n => Φ (y n) := by
  classical
  refine b'.ext_elem fun U' => ?_
  have h1 := coord_basisTsum b' (fun n => Φ (y n)) U'
  simp only [Module.Basis.coord_apply] at h1
  rw [h1]
  have hexp : ∀ n, b'.repr (Φ (y n)) U' = ∑ V, b.coord V (y n) * b'.coord U' (Φ (b V)) := by
    intro n
    have hy' : y n = ∑ V, b.coord V (y n) • b V := by
      simp only [Module.Basis.coord_apply]; exact (b.sum_repr (y n)).symm
    conv_lhs => rw [hy']
    rw [map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Module.Basis.coord_apply]
  simp only [hexp]
  rw [Summable.tsum_finsetSum fun V _ => ((hy V).of_norm).mul_right _]
  unfold basisTsum
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.coord_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [tsum_mul_right]

end BasisTsum

variable {D m : ℕ}

/-- The site logarithmic coefficients `κ_n(Y)/n!` of one integration with site covariance `C`. -/
noncomputable def siteLogCoefficient (C : Matrix (Fin D) (Fin D) ℂ) (Y : Algebra D) (n : ℕ) :
    Algebra D :=
  ((n.factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant C (fun _ : Fin n => diagSub D Y)

/-- The site log series `Σ_n κ_n(Y)/n!`, coordinate by coordinate. -/
noncomputable def siteLogSum (C : Matrix (Fin D) (Fin D) ℂ) (Y : Algebra D) : Algebra D :=
  basisTsum (monomialBasis D) (siteLogCoefficient C Y)

theorem siteLogCoefficient_zero (C : Matrix (Fin D) (Fin D) ℂ) (Y : Algebra D) :
    siteLogCoefficient C Y 0 = 0 := by
  simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant]

theorem siteLogCoefficient_siteScale (C : Matrix (Fin D) (Fin D) ℂ) (σ : ℂ) (Y : Algebra D)
    (n : ℕ) :
    siteLogCoefficient C (siteScale D σ Y) n = siteScale D σ (siteLogCoefficient (σ ^ 2 • C) Y n) := by
  unfold siteLogCoefficient
  rw [cumulant_diagSub_siteScale, map_smul]

theorem stepLogCoefficient_eq_site (g : Fin m → ℂ) (B W : Fin D → Fin m → ℂ) (Y : Algebra D)
    (n : ℕ) :
    stepLogCoefficient g (substitute (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Y))) n =
      phiEmbed (ExteriorAlgebra.map (extSiteMap B W) (siteLogCoefficient (siteCov B W g) Y n)) := by
  rw [stepLogCoefficient_phiEmbed_map, siteLogCoefficient]
  simp only [map_smul]

/-- **The step log sum through a site representation** (PROVEN, conditional on the coordinatewise
absolute summability of the site log series): the mode coordinates of the step log series are
absolutely summable, and `stepLogSum = ext (siteLogSum)`. -/
theorem stepLogSum_eq_site (g : Fin m → ℂ) (B W : Fin D → Fin m → ℂ) (Y : Algebra D)
    (hsum : ∀ V, Summable fun n => ‖(monomialBasis D).coord V (siteLogCoefficient (siteCov B W g) Y n)‖) :
    (∀ U, Summable fun n => ‖(basis m).coord U (stepLogCoefficient g
      (substitute (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Y))) n)‖) ∧
    stepLogSum g (substitute (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Y))) =
      phiEmbed (ExteriorAlgebra.map (extSiteMap B W) (siteLogSum (siteCov B W g) Y)) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Algebra D →ₗ[ℂ] Alg m,
      ∀ y, Φ y = phiEmbed (ExteriorAlgebra.map (extSiteMap B W) y) :=
    ⟨(phiEmbed (m := m)).toLinearMap ∘ₗ (ExteriorAlgebra.map (extSiteMap B W)).toLinearMap,
      fun _ => rfl⟩
  have hstep : ∀ n, stepLogCoefficient g (substitute (phiEmbed
      (ExteriorAlgebra.map (extSiteMap B W) Y))) n = Φ (siteLogCoefficient (siteCov B W g) Y n) :=
    fun n => by rw [stepLogCoefficient_eq_site, hΦ]
  refine ⟨fun U => by
    simpa only [hstep] using (summable_coord_map (monomialBasis D) (basis m) Φ _ hsum U), ?_⟩
  have hdef : ∀ X : Alg m, stepLogSum g X = basisTsum (basis m) (stepLogCoefficient g X) :=
    fun _ => rfl
  rw [hdef, ← hΦ (siteLogSum _ _), siteLogSum, map_basisTsum (monomialBasis D) (basis m) Φ _ hsum]
  congr 1
  funext n
  exact hstep n

/-- Real form of the pinned cluster bound at one nonempty coordinate (`λ = 1`). -/
theorem norm_coord_cumulant_le_of_mem {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra d)
    (hWeven : ∀ U, (monomialBasis d).repr W U ≠ 0 → Even U.card)
    {G δ a : ℝ} (hG : 0 ≤ G) (hδ0 : 0 ≤ δ) (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g') ≤ ENNReal.ofReal G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * d)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis d).repr W S.1‖ * (1 + max 1 γ) ^ S.1.card) *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal δ) (r : ℕ)
    {V : Finset (Fin (2 * d))} {g : Fin (2 * d)} (hg : g ∈ V) :
    ‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖ ≤
      (r + 1).factorial * (δ * (4 * (G * δ / a)) ^ r) := by
  have h := pinned_coord_cumulant_le C u v hgram hu hv W hWeven le_rfl ha hrow hδ r g
  have h1 := (Finset.single_le_sum (f := fun V' : Finset (Fin (2 * d)) =>
    ENNReal.ofReal (‖(monomialBasis d).coord V'
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖ *
        (if g ∈ V' then (1 : ℝ) ^ V'.card else 0)))
    (fun _ _ => by positivity) (Finset.mem_univ V)).trans h
  simp only [hg, ite_true, one_pow, mul_one] at h1
  have hR : ((r + 1).factorial : ℝ≥0∞) *
      (ENNReal.ofReal δ * (4 * (ENNReal.ofReal G * ENNReal.ofReal δ / ENNReal.ofReal a)) ^ r) =
      ENNReal.ofReal ((r + 1).factorial * (δ * (4 * (G * δ / a)) ^ r)) := by
    rw [← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_div_of_pos ha,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hδ0,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  rw [hR] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- **Summability of the site log series** (PROVEN; conditional helper): under the hypotheses of the
cluster bound with `4Gδ/a < 1`, every coordinate of `κ_n(W)/n!` is absolutely summable in `n`. -/
theorem summable_siteLogCoefficient {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra d)
    (hW0 : (monomialBasis d).repr W ∅ = 0)
    (hWeven : ∀ U, (monomialBasis d).repr W U ≠ 0 → Even U.card)
    {G δ a : ℝ} (hG : 0 ≤ G) (hδ0 : 0 ≤ δ) (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g') ≤ ENNReal.ofReal G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * d)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis d).repr W S.1‖ * (1 + max 1 γ) ^ S.1.card) *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal δ)
    (hq : 4 * (G * δ / a) < 1) (V : Finset (Fin (2 * d))) :
    Summable fun n => ‖(monomialBasis d).coord V (siteLogCoefficient C W n)‖ := by
  set q := 4 * (G * δ / a) with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hgeo : Summable fun r : ℕ => (2 * d + 1 : ℝ) * (δ * q ^ r) :=
    (summable_geometric_of_lt_one hq0 hq).mul_left δ |>.mul_left _
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun r => ?_) hgeo)
  have hfac : (0 : ℝ) < (r + 1).factorial := by positivity
  rw [siteLogCoefficient, map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hfac]
  by_cases hV : V = ∅
  · subst hV
    have h := norm_coord_empty_cumulant_le C u v hgram hu hv W hW0 hWeven hG hδ0 ha hrow hδ r
    refine h.trans ?_
    have hr : (r.factorial : ℝ) ≤ (r + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
    have hd : ((2 * d : ℕ) : ℝ) ≤ 2 * d + 1 := by push_cast; linarith
    calc ((2 * d : ℕ) : ℝ) * r.factorial * (δ * q ^ r) ≤
          (2 * d + 1) * (r + 1).factorial * (δ * q ^ r) := by gcongr
      _ = _ := by ring
  · obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr hV
    have h := norm_coord_cumulant_le_of_mem C u v hgram hu hv W hWeven hG hδ0 ha hrow hδ r hg
    refine h.trans ?_
    have h0 : 0 ≤ δ * q ^ r := by positivity
    have h1 : (1 : ℝ) ≤ 2 * d + 1 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h0 h1) hfac.le

theorem ofReal_norm_tsum_le (x : ℕ → ℂ) :
    ENNReal.ofReal ‖∑' n, x n‖ ≤ ∑' n, ENNReal.ofReal ‖x n‖ := by
  by_cases h : Summable fun n => ‖x n‖
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _) h]
    exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm h)
  · have hx : ¬ Summable x := fun hx => h (summable_norm_iff.mpr hx)
    rw [tsum_eq_zero_of_not_summable hx, norm_zero, ENNReal.ofReal_zero]
    exact zero_le

/-- **Rooted activity of the site log sum in scale units** (PROVEN; conditional helper, N2): under
the hypotheses of `pinned_coord_cumulant_siteScale_le` with `q = 4Gδ/a < 1`, the output
`S = Σ_n κ_n(W)/n!` satisfies `Σ_{V ∋ g} |S_V| σ^{-|V|} λ^{|V|} ≤ δ/(1-q)` for every generator `g`. -/
theorem siteLogSum_pinned_le (C : Matrix (Fin D) (Fin D) ℂ) {σ : ℝ} (hσ : 0 < σ)
    (u v : Fin D → CorrectGramSpace) (hgram : ∀ s s', ((σ : ℂ) ^ 2 • C) s s' = ⟪u s, v s'⟫_ℂ)
    {γ : ℝ} (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra D)
    (hWeven : ∀ U, (monomialBasis D).repr W U ≠ 0 → Even U.card)
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel ((σ : ℂ) ^ 2 • C) g g') ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * D)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis D).repr W S.1‖ * σ⁻¹ ^ S.1.card *
        (lam + max 1 γ) ^ S.1.card) * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ)
    (g : Fin (2 * D)) :
    ∑ V : Finset (Fin (2 * D)), ENNReal.ofReal (‖(monomialBasis D).coord V (siteLogSum C W)‖ *
        (if g ∈ V then σ⁻¹ ^ V.card * lam ^ V.card else 0)) ≤
      δ * (1 - 4 * (G * δ / ENNReal.ofReal a))⁻¹ := by
  set w : Finset (Fin (2 * D)) → ℝ := fun V => if g ∈ V then σ⁻¹ ^ V.card * lam ^ V.card else 0
    with hw
  have hw0 : ∀ V, 0 ≤ w V := fun V => by
    simp only [hw]; split_ifs
    · exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hσ.le) _) (pow_nonneg (by linarith) _)
    · exact le_rfl
  set c := siteLogCoefficient C W with hc
  have hterm : ∀ V, ENNReal.ofReal (‖(monomialBasis D).coord V (siteLogSum C W)‖ * w V) ≤
      ∑' n, ENNReal.ofReal (‖(monomialBasis D).coord V (c n)‖ * w V) := by
    intro V
    rw [siteLogSum, coord_basisTsum, ENNReal.ofReal_mul (norm_nonneg _)]
    calc _ ≤ (∑' n, ENNReal.ofReal ‖(monomialBasis D).coord V (c n)‖) * ENNReal.ofReal (w V) := by
          gcongr; exact ofReal_norm_tsum_le _
      _ = _ := by
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun n => (ENNReal.ofReal_mul (norm_nonneg _)).symm
  have hstep : ∀ r : ℕ, ∑ V : Finset (Fin (2 * D)),
      ENNReal.ofReal (‖(monomialBasis D).coord V (c (r + 1))‖ * w V) ≤
      δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r := by
    intro r
    have h := pinned_coord_cumulant_siteScale_le C hσ u v hgram hu hv W hWeven hlam ha hrow hδ r g
    have hfac : (0 : ℝ) < (r + 1).factorial := by positivity
    have heq : ∀ V, ENNReal.ofReal (‖(monomialBasis D).coord V (c (r + 1))‖ * w V) =
        ((r + 1).factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖(monomialBasis D).coord V
          (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub D W))‖ * w V) := by
      intro V
      rw [hc, siteLogCoefficient, map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast,
        mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hfac.le), ENNReal.ofReal_inv_of_pos hfac,
        ENNReal.ofReal_natCast]
    simp only [heq, ← Finset.mul_sum]
    calc _ ≤ ((r + 1).factorial : ℝ≥0∞)⁻¹ * (((r + 1).factorial : ℝ≥0∞) *
          (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r)) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),
            one_mul]
  calc _ ≤ ∑ V : Finset (Fin (2 * D)), ∑' n, ENNReal.ofReal (‖(monomialBasis D).coord V (c n)‖ * w V) :=
        Finset.sum_le_sum fun V _ => hterm V
    _ = ∑' n, ∑ V : Finset (Fin (2 * D)), ENNReal.ofReal (‖(monomialBasis D).coord V (c n)‖ * w V) :=
        (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ = ∑' r, ∑ V : Finset (Fin (2 * D)),
          ENNReal.ofReal (‖(monomialBasis D).coord V (c (r + 1))‖ * w V) := by
        rw [tsum_eq_zero_add' (f := fun n => ∑ V : Finset (Fin (2 * D)),
          ENNReal.ofReal (‖(monomialBasis D).coord V (c n)‖ * w V)) ENNReal.summable]
        have h0 : c 0 = 0 := siteLogCoefficient_zero C W
        simp only [h0, map_zero, norm_zero, zero_mul, ENNReal.ofReal_zero, Finset.sum_const_zero,
          zero_add]
    _ ≤ ∑' r : ℕ, δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r := ENNReal.tsum_le_tsum hstep
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open Filter TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- **The next effective potential from a site representation** (PROVEN; conditional helper, N2):
if the step-`J` exponent is the external image of a site element `Y` whose site log series is
coordinatewise absolutely summable, then the vacuum factor is `exp(coord_∅ S)` and
`V^{(J+1)} = ext(S - coord_∅ S)`, `S = Σ_n κ_n(Y)/n!` for the pulled-back covariance. -/
theorem pureLocalPotential_succ_eq_site {t : ℝ} {J : ℕ} {L : ℝ}
    (hV : scalarPart (P.pureLocalPotential c0 t J L) = 0) {D : ℕ}
    (B W : Fin D → Fin (irDim c0 L) → ℂ) (Y : Algebra D)
    (hrep : P.pureLocalStepExponent c0 t J L =
      substitute (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Y)))
    (hsum : ∀ V, Summable fun n => ‖(monomialBasis D).coord V
      (siteLogCoefficient (siteCov B W (P.pureLocalStepCovariance c0 t J L)) Y n)‖) :
    scalarPart (P.pureLocalStepArgument c0 t J L) = Complex.exp ((monomialBasis D).coord ∅
      (siteLogSum (siteCov B W (P.pureLocalStepCovariance c0 t J L)) Y)) ∧
    P.pureLocalPotential c0 t (J + 1) L = phiEmbed (ExteriorAlgebra.map (extSiteMap B W)
      (siteLogSum (siteCov B W (P.pureLocalStepCovariance c0 t J L)) Y -
        algebraMap ℂ (Algebra D) ((monomialBasis D).coord ∅
          (siteLogSum (siteCov B W (P.pureLocalStepCovariance c0 t J L)) Y)))) := by
  obtain ⟨hmode, heq⟩ := stepLogSum_eq_site (P.pureLocalStepCovariance c0 t J L) B W Y hsum
  rw [← hrep] at hmode heq
  obtain ⟨h1, h2⟩ := P.pureLocalPotential_succ_eq_connected_of_summable c0 hV hmode
  have hsc : ∀ Z : Algebra D, scalarPart (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Z)) =
      (monomialBasis D).coord ∅ Z := fun Z => by
    rw [scalarPart_phiEmbed, algebraMapInv_map, algebraMapInv_eq_coord_empty]
  rw [heq, hsc] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes]

end TiltedIsing.Impl.Reference.GMT20Parameters
