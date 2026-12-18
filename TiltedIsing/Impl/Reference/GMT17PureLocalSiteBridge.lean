-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteCluster
public import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
public import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import Mathlib.Tactic

/-!
# Site representations of a pure-local step (construction lemma)

Every step of
the pure-local recursion integrates `exp X`, `X = substitute V̂`, against the single-scale
covariance `diag g` on the mode generators. When `V̂` is the external image of an element `Y` of a
SITE algebra (`Algebra D`; e.g. position fields at the points of a sample grid, as in the first
step, `GMT17PureLocalProbeBridge`), the step's logarithmic coefficients are the external images of
the site cumulants of `Y(ξ + φ)` with the pulled-back covariance
`siteCov B W g (s, s') = Σ_a B s a g_a W s' a`. This is the colour-linear change of integrated
variables (`RG.referenceUV_covarianceCumulant_linear`) combined with the external naturality of
cumulants (`gaussianCovarianceJointCumulant_map_external`); the first-step instance is
`GMT20Parameters.pureLocalCumulant_zero_eq_probe`. With the general one-step bound of
`GMT17PureLocalSiteCluster` (GMT17 §6.1, arXiv:1406.7710; GMT20 §6.4.1, arXiv:1904.07526) this
reduces the vacuum clause of `PureLocalConstruction` at every step to a site bound.

## Statement (all helpers; no source statement is claimed here)

* `extSiteMap B W`: black site `s ↦ Σ_a B s a φ^-_a`, white site `s ↦ Σ_a W s a φ^+_a`.
* `splitAlg_substitute_phiEmbed_map` (PROVEN):
 `splitAlg (substitute (phiEmbed (map Q Y))) = map (F × Q) (diagSub Y)`,
 `Q = extSiteMap B W`, `F = firstStepGaussianLinearGeneratorMap B W`.
* `cumulant_split_site_eq` (PROVEN): `κ_{diag g}(map (F × Q) ∘ diagSub Y) = map Q κ_{siteCov B W g}(diagSub Y)`.
* `stepLogCoefficient_phiEmbed_map` (PROVEN):
 `stepLogCoefficient g (substitute (phiEmbed (map Q Y))) n = phiEmbed ((n!)⁻¹ • map Q κ_n)`.
* `vacuumLogCoefficient_phiEmbed_map` (PROVEN): the scalar coefficient is `(n!)⁻¹ coord_∅ κ_n`.
* `norm_coord_empty_cumulant_le` (PROVEN): `|coord_∅ κ_{r+1}(W)| ≤ 2d · r! · δ (4Gδ/a)^r` (real form of
 `sum_coord_cumulant_le`).
* `summable_vacuumLogCoefficient_of_site` (PROVEN, conditional helper; premises: Gram
 representation of `siteCov` with `‖u‖, ‖v‖ ≤ γ`, `Y` scalar-free and even, row bound `G`,
 rooted activity `δ` with weight `(1 + max 1 γ) e^{a}`, and `4Gδ/a < 1`): the scalar logarithmic
 coefficients are absolutely summable.
* `GMT20Parameters.SiteVacuumBound P c0 t J L` (internal interface Prop, NOT a source statement
 and NOT an input): the step-`J` exponent has such a site representation.
* `GMT20Parameters.pureLocal_vacuum_of_siteVacuumBound` (conditional helper): site bounds at every
 step for all large `L` give the vacuum clause of `PureLocalConstruction` at every step.
 -/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock

variable {D m : ℕ}

/-- The external site map: black site `s` ↦ `Σ_a B s a φ^-_a`, white site `s` ↦ `Σ_a W s a φ^+_a`. -/
noncomputable def extSiteMap (B W : Fin D → Fin m → ℂ) : GeneratorSpace D →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (2 * D))).constr ℂ fun j =>
    if h : j.val < D then
      ∑ a, B ⟨j.val, h⟩ a • phiGen (Pi.single (phiIdx a false) 1 : Gen m)
    else
      ∑ a, W ⟨j.val - D, by have := j.isLt; omega⟩ a • phiGen (Pi.single (phiIdx a true) 1 : Gen m)

theorem phiEmbedGen_phiGen_phiIdx (a : Fin m) (plus : Bool) :
    phiEmbedGen (phiGen (Pi.single (phiIdx a plus) 1 : Gen m)) = Pi.single (phiIdx a plus) 1 := by
  have hlt : (phiIdx a plus).val < 2 * m := by
    have := a.isLt; simp only [phiIdx]; split_ifs <;> omega
  rw [phiGen_single, phiEmbedGen_phiPart hlt]

/-- The generator identity behind the split of the substituted site image. -/
theorem split_shift_extSiteMap (B W : Fin D → Fin m → ℂ) :
    (LinearMap.prod xiGen phiGen) ∘ₗ shiftGen ∘ₗ phiEmbedGen ∘ₗ extSiteMap B W =
      ((firstStepGaussianLinearGeneratorMap B W).prodMap (extSiteMap B W)) ∘ₗ
        (LinearMap.prod LinearMap.id LinearMap.id) := by
  refine (Pi.basisFun ℂ (Fin (2 * D))).ext fun j => ?_
  have hx : ∀ (a : Fin m) (p : Bool), xiGen (shiftGen (Pi.single (phiIdx a p) 1 : Gen m)) =
      if p then whiteVector a else blackVector a := fun a p =>
    congrArg Prod.fst (GMT20Parameters.split_shift_phiIdx a p)
  have hp : ∀ (a : Fin m) (p : Bool), phiGen (shiftGen (Pi.single (phiIdx a p) 1 : Gen m)) =
      phiGen (Pi.single (phiIdx a p) 1 : Gen m) := fun a p =>
    congrArg Prod.snd (GMT20Parameters.split_shift_phiIdx a p)
  change (xiGen (shiftGen (phiEmbedGen (extSiteMap B W (Pi.basisFun ℂ _ j)))),
      phiGen (shiftGen (phiEmbedGen (extSiteMap B W (Pi.basisFun ℂ _ j))))) =
    (firstStepGaussianLinearGeneratorMap B W (Pi.basisFun ℂ _ j),
      extSiteMap B W (Pi.basisFun ℂ _ j))
  rw [extSiteMap, Module.Basis.constr_basis, firstStepGaussianLinearGeneratorMap,
    Module.Basis.constr_basis]
  by_cases h : j.val < D
  · simp only [h, dite_true, map_sum, map_smul, phiEmbedGen_phiGen_phiIdx, hx, hp,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [h, dite_false, map_sum, map_smul, phiEmbedGen_phiGen_phiIdx, hx, hp,
      ↓reduceIte]


/-- The pulled-back site covariance `C'(s, s') = Σ_a B s a g_a W s' a`. -/
noncomputable def siteCov (B W : Fin D → Fin m → ℂ) (g : Fin m → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => ∑ a, ∑ b, B i a * Matrix.diagonal g a b * W j b

/-- **The split substituted site image is the diagonal substitution** (PROVEN). -/
theorem splitAlg_substitute_phiEmbed_map (B W : Fin D → Fin m → ℂ) (Y : Algebra D) :
    splitAlg (substitute (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Y))) =
      ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap (extSiteMap B W))
        (diagSub D Y) := by
  have key : ((splitAlg.comp substitute).comp phiEmbed).comp
      (ExteriorAlgebra.map (extSiteMap B W)) =
      (ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
        (extSiteMap B W))).comp (diagSub D) := by
    unfold splitAlg substitute phiEmbed diagSub
    simp only [ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc]
    rw [split_shift_extSiteMap]
  exact AlgHom.congr_fun key Y

/-- **Site naturality of the step cumulant** (PROVEN): the cumulant of the split site image with
the diagonal covariance `g` is the external image of the site cumulant with `siteCov B W g`. -/
theorem cumulant_split_site_eq (g : Fin m → ℂ) (B W : Fin D → Fin m → ℂ) (Y : Algebra D) (n : ℕ) :
    gaussianCovarianceJointCumulant (Matrix.diagonal g) (fun _ : Fin n =>
      ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap (extSiteMap B W))
        (diagSub D Y)) =
    ExteriorAlgebra.map (extSiteMap B W)
      (gaussianCovarianceJointCumulant (siteCov B W g) (fun _ : Fin n => diagSub D Y)) := by
  have hsplit : ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
      (extSiteMap B W)) =
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prodMap
        (extSiteMap B W))).comp
        (ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
          (LinearMap.id : GeneratorSpace D →ₗ[ℂ] GeneratorSpace D))) := by
    rw [ExteriorAlgebra.map_comp_map, LinearMap.prodMap_comp, LinearMap.id_comp,
      LinearMap.comp_id]
  rw [hsplit]
  simp only [AlgHom.comp_apply]
  rw [gaussianCovarianceJointCumulant_map_external
    (X := fun _ : Fin n => ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace D →ₗ[ℂ] GeneratorSpace D)) (diagSub D Y)),
    referenceUV_covarianceCumulant_linear]
  rfl

/-- **The step logarithmic coefficients through a site representation** (PROVEN). -/
theorem stepLogCoefficient_phiEmbed_map (g : Fin m → ℂ) (B W : Fin D → Fin m → ℂ)
    (Y : Algebra D) (n : ℕ) :
    stepLogCoefficient g (substitute (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Y))) n =
      phiEmbed (((n.factorial : ℂ)⁻¹) • ExteriorAlgebra.map (extSiteMap B W)
        (gaussianCovarianceJointCumulant (siteCov B W g) (fun _ : Fin n => diagSub D Y))) := by
  rw [stepLogCoefficient_eq_cumulant, splitAlg_substitute_phiEmbed_map, cumulant_split_site_eq]

theorem algebraMapInv_map {D' : ℕ} (f : GeneratorSpace D →ₗ[ℂ] GeneratorSpace D')
    (z : Algebra D) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.map f z) = ExteriorAlgebra.algebraMapInv z := by
  have : (ExteriorAlgebra.algebraMapInv : Algebra D' →ₐ[ℂ] ℂ).comp (ExteriorAlgebra.map f) =
      ExteriorAlgebra.algebraMapInv :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by simp [ExteriorAlgebra.algebraMapInv])
  exact AlgHom.congr_fun this z

theorem algebraMapInv_eq_coord_empty (z : Algebra D) :
    ExteriorAlgebra.algebraMapInv z = (monomialBasis D).coord ∅ z := by
  have h : (ExteriorAlgebra.algebraMapInv : Algebra D →ₐ[ℂ] ℂ).toLinearMap =
      (monomialBasis D).coord ∅ := by
    refine (monomialBasis D).ext fun U => ?_
    rw [AlgHom.toLinearMap_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      monomialBasis_eq_ιMulti, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    by_cases hU : U = ∅
    · subst hU
      simp
    · have hc : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
      rw [Finsupp.single_eq_of_ne (Ne.symm hU), List.prod_ofFn]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hc⟩) (by simp [ExteriorAlgebra.algebraMapInv])
  exact LinearMap.congr_fun h z

/-- **The vacuum logarithmic coefficients through a site representation** (PROVEN):
the `n`-th scalar coefficient is `(n!)⁻¹` times the empty coordinate of the site cumulant. -/
theorem vacuumLogCoefficient_phiEmbed_map (g : Fin m → ℂ) (B W : Fin D → Fin m → ℂ)
    (Y : Algebra D) (n : ℕ) :
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (scalarPart ∘ₗ partialWick g) (substitute (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Y))))
      n = ((n.factorial : ℂ)⁻¹) * (monomialBasis D).coord ∅
        (gaussianCovarianceJointCumulant (siteCov B W g) (fun _ : Fin n => diagSub D Y)) := by
  rw [vacuumLogCoefficient_eq_cumulant, splitAlg_substitute_phiEmbed_map, cumulant_split_site_eq,
    algebraMapInv_map, algebraMapInv_eq_coord_empty]


/-! ### Vacuum summability from a site bound -/

/-- Real form of the unpinned cluster bound at the empty coordinate. -/
theorem norm_coord_empty_cumulant_le {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra d)
    (hW0 : (monomialBasis d).repr W ∅ = 0)
    (hWeven : ∀ U, (monomialBasis d).repr W U ≠ 0 → Even U.card)
    {G δ a : ℝ} (hG : 0 ≤ G) (hδ0 : 0 ≤ δ) (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g') ≤ ENNReal.ofReal G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * d)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis d).repr W S.1‖ * (1 + max 1 γ) ^ S.1.card) *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal δ) (r : ℕ) :
    ‖(monomialBasis d).coord ∅
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖ ≤
      (2 * d : ℕ) * r.factorial * (δ * (4 * (G * δ / a)) ^ r) := by
  have h := sum_coord_cumulant_le C u v hgram hu hv W hW0 hWeven ha hrow hδ r
  have h1 := (Finset.single_le_sum (f := fun V : Finset (Fin (2 * d)) =>
    ENNReal.ofReal ‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖)
    (fun _ _ => by positivity) (Finset.mem_univ ∅)).trans h
  have hR : ((2 * d : ℕ) : ℝ≥0∞) * ((r.factorial : ℝ≥0∞) *
      (ENNReal.ofReal δ * (4 * (ENNReal.ofReal G * ENNReal.ofReal δ / ENNReal.ofReal a)) ^ r)) =
      ENNReal.ofReal ((2 * d : ℕ) * r.factorial * (δ * (4 * (G * δ / a)) ^ r)) := by
    rw [← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_div_of_pos ha,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hδ0,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [hR] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- **Vacuum summability of one step from a site representation** (PROVEN; conditional
helper): if the exponent's potential is the external image of a scalar-free even site element `Y`
whose rooted activity `δ` and tree-line row bound `G` satisfy `4Gδ/a < 1`, then the scalar
logarithmic coefficients of the step are absolutely summable. -/
theorem summable_vacuumLogCoefficient_of_site (g : Fin m → ℂ) (B W : Fin D → Fin m → ℂ)
    (Y : Algebra D) (u v : Fin D → CorrectGramSpace)
    (hgram : ∀ s s', siteCov B W g s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (hY0 : (monomialBasis D).repr Y ∅ = 0)
    (hYeven : ∀ U, (monomialBasis D).repr Y U ≠ 0 → Even U.card)
    {G δ a : ℝ} (hG : 0 ≤ G) (hδ0 : 0 ≤ δ) (ha : 0 < a)
    (hrow : ∀ x, (∑' x', 2 * genKernel (siteCov B W g) x x') ≤ ENNReal.ofReal G)
    (hδ : ∀ x, (∑' S : {S : Finset (Fin (2 * D)) // x ∈ S},
      ENNReal.ofReal (‖(monomialBasis D).repr Y S.1‖ * (1 + max 1 γ) ^ S.1.card) *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal δ)
    (hq : 4 * (G * δ / a) < 1) :
    Summable fun n => ‖firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (scalarPart ∘ₗ partialWick g)
        (substitute (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Y)))) n‖ := by
  set q := 4 * (G * δ / a)
  have hq0 : 0 ≤ q := by positivity
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
    ((summable_geometric_of_lt_one hq0 hq).mul_left ((2 * D : ℕ) * δ))
  rw [vacuumLogCoefficient_phiEmbed_map, norm_mul, norm_inv, Complex.norm_natCast]
  have hb := norm_coord_empty_cumulant_le (siteCov B W g) u v hgram hu hv Y hY0 hYeven hG hδ0 ha
    hrow hδ r
  have hf : (0 : ℝ) < ((r + 1).factorial : ℝ) := by positivity
  calc ((r + 1).factorial : ℝ)⁻¹ * ‖(monomialBasis D).coord ∅
        (gaussianCovarianceJointCumulant (siteCov B W g) (fun _ : Fin (r + 1) => diagSub D Y))‖
      ≤ ((r + 1).factorial : ℝ)⁻¹ * ((2 * D : ℕ) * r.factorial * (δ * q ^ r)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (2 * D : ℕ) * δ * q ^ r := by
        rw [inv_mul_le_iff₀ hf]
        have hfr : (r.factorial : ℝ) ≤ (r + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
        have : 0 ≤ (2 * D : ℕ) * δ * q ^ r := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hfr this]


end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open Filter TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- A site representation of the exponent of step `J` at volume `L`, with a Gram representation of
the pulled-back covariance and a rooted activity small against the tree-line rows. An internal
interface (the cluster-bound hypothesis of the vacuum clause), not a source statement. -/
def SiteVacuumBound (t : ℝ) (J : ℕ) (L : ℝ) : Prop :=
  ∃ (D : ℕ) (B W : Fin D → Fin (irDim c0 L) → ℂ) (Y : Algebra D)
    (u v : Fin D → CorrectGramSpace) (γ G δ a : ℝ),
    P.pureLocalStepExponent c0 t J L =
        substitute (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Y)) ∧
      (∀ s s', siteCov B W (P.pureLocalStepCovariance c0 t J L) s s' = ⟪u s, v s'⟫_ℂ) ∧
      (∀ s, ‖u s‖ ≤ γ) ∧ (∀ s, ‖v s‖ ≤ γ) ∧
      (monomialBasis D).repr Y ∅ = 0 ∧
      (∀ U, (monomialBasis D).repr Y U ≠ 0 → Even U.card) ∧
      0 ≤ G ∧ 0 ≤ δ ∧ 0 < a ∧
      (∀ x, (∑' x', 2 * genKernel (siteCov B W (P.pureLocalStepCovariance c0 t J L)) x x') ≤
        ENNReal.ofReal G) ∧
      (∀ x, (∑' S : {S : Finset (Fin (2 * D)) // x ∈ S},
        ENNReal.ofReal (‖(monomialBasis D).repr Y S.1‖ * (1 + max 1 γ) ^ S.1.card) *
          rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal δ) ∧
      4 * (G * δ / a) < 1

/-- Conditional helper: a site bound at step `J` gives the absolute summability of the scalar
logarithmic coefficients of that step. -/
theorem summable_pureLocalVacuumLogCoefficient_of_siteVacuumBound {t : ℝ} {J : ℕ} {L : ℝ}
    (h : P.SiteVacuumBound c0 t J L) :
    Summable fun n => ‖P.pureLocalVacuumLogCoefficient c0 t J L n‖ := by
  obtain ⟨D, B, W, Y, u, v, γ, G, δ, a, hrep, hgram, hu, hv, hY0, hYeven, hG, hδ0, ha, hrow, hδ,
    hq⟩ := h
  unfold pureLocalVacuumLogCoefficient
  rw [hrep]
  exact summable_vacuumLogCoefficient_of_site _ B W Y u v hgram hu hv hY0 hYeven hG hδ0 ha hrow hδ hq

/-- **Vacuum clause of the construction lemma from site bounds** (conditional helper): if at every
step `J` a site bound holds for all large `L`, the vacuum factor of every step is eventually
nonzero. -/
theorem pureLocal_vacuum_of_siteVacuumBound {t : ℝ}
    (h : ∀ J, ∀ᶠ L in atTop, P.SiteVacuumBound c0 t J L) (J : ℕ) :
    ∀ᶠ L in atTop, scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0 :=
  P.pureLocal_vacuum_of_summable c0
    (fun J => (h J).mono fun _ hL => P.summable_pureLocalVacuumLogCoefficient_of_siteVacuumBound c0 hL)
    J

end TiltedIsing.Impl.Reference.GMT20Parameters
