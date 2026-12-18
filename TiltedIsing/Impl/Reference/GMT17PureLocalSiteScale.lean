-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteProbeScale
public import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
public import TiltedIsing.Impl.Reference.GMT17PureLocalPositionQuartic
import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import Mathlib.Tactic

/-!
# Scale units for the site cluster bound (construction lemma, item N1)

The per-occurrence factor of the tree bound
(`RG.firstTreeAllChoices_weighted_support_bound`) is `external + max 1 ‖u‖`; in the original
variables the Gram gain `‖u‖² ≲ 2^{-k}` of scale `k` is therefore lost. The source's power
counting (GMT17 §6.1, arXiv:1406.7710; GMT20 §6.4.1, arXiv:1904.07526: dimensionless kernels
in the units of the scale) is recovered by rescaling every site generator by `σ = 2^{k/2}`.

## Statement (helpers; no source statement is claimed here)

* `siteScale d σ` (definition): `S_σ = ExteriorAlgebra.map (σ • id)`.
* `coord_siteScale` (PROVEN): `coord_V (S_σ Y) = σ^{|V|} coord_V Y`.
* `cumulant_diagSub_siteScale` (PROVEN): for every covariance `C`, scalar `σ` and family `X`,
 `κ_C(diagSub ∘ S_σ ∘ X) = S_σ κ_{σ² C}(diagSub ∘ X)`. Proof: the external naturality
 `gaussianCovarianceJointCumulant_map_external` and the colour-linear change of integrated
 variables `RG.referenceUV_covarianceCumulant_linear` with `B = W = σ·1`.
* `pinned_coord_cumulant_siteScale_le` (PROVEN; premises those of `pinned_coord_cumulant_le` for
 the rescaled covariance `σ² C`, the input activity measured with the factor `σ⁻¹` per
 generator): `Σ_{V ∋ g} |coord_V κ_{r+1}(W)| σ^{-|V|} λ^{|V|} ≤ (r+1)! δ (4Gδ/a)^r`.
* `localQuartic_eq_siteQuartic` (PROVEN; premises `L ≠ 0`, `0 < N`, the grid resolves the
 infrared modes `4|n_i| < N`): `F = (L/N)² ext(Σ_j ψ^+_+ψ^-_+ψ^+_-ψ^-_-(x_j))`, with
 `ext = phiEmbed ∘ map (extSiteMap probeBlack probeWhite)`.
* `siteQuartic_rooted_le` (PROVEN): rooted activity of the site quartic with per-generator
 weight `ρ ≥ 0` is `≤ ρ⁴ e^{4u}`.
* `probeScale_quartic_powerCounting` (PROVEN; premise `0 < c₀`; `∃ ρ D` first, then
 `∀ z, ‖z‖ ≤ ρ → ∀ k L N`, with `0 < L`, `0 < N`, `L ≤ N π/c₀`): in the units `σ = 2^{k/2}`, the
 Gram vectors of `σ² G^{(k,z)}` have norm `≤ √Γ`, `Γ = 192 c₀/(π²√Δ)`, the rows are
 `≤ G_k = 4 (N/L)² D 4^k`, and the input `t (L/N)² Σ_j ψ⁴(x_j)` has rooted activity
 `≤ δ_k = |t| (L/N)² 4^{-k} (λ + max 1 √Γ)⁴ e^{4u}`. Hence `G_k δ_k = 4 D |t| (λ + max 1 √Γ)⁴ e^{4u}`
 is independent of `k`, `L`, `N`: the quartic input is uniformly small at every scale. The
 constants `ρ, D` depend only on `(P, c₀)`.
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock

variable {d : ℕ}

/-- The generator rescaling `S_σ`: every site generator, black and white, is multiplied by `σ`. -/
noncomputable def siteScale (d : ℕ) (σ : ℂ) : Algebra d →ₐ[ℂ] Algebra d :=
  ExteriorAlgebra.map (σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))

theorem siteScale_monomialBasis (σ : ℂ) (T : Finset (Fin (2 * d))) :
    siteScale d σ (monomialBasis d T) = σ ^ T.card • monomialBasis d T := by
  rw [monomialBasis_eq_ιMulti, siteScale, ExteriorAlgebra.map_apply_ιMulti]
  have h : ((σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) ∘
      fun k => (Pi.single (T.orderEmbOfFin rfl k) 1 : GeneratorSpace d)) =
      fun k => (fun _ => σ) k • (Pi.single (T.orderEmbOfFin rfl k) 1 : GeneratorSpace d) := by
    funext k; simp
  rw [h, AlternatingMap.map_smul_univ]
  simp

theorem coord_siteScale (σ : ℂ) (V : Finset (Fin (2 * d))) (Y : Algebra d) :
    (monomialBasis d).coord V (siteScale d σ Y) = σ ^ V.card * (monomialBasis d).coord V Y := by
  have h : ((monomialBasis d).coord V).comp (siteScale d σ).toLinearMap =
      (σ ^ V.card) • (monomialBasis d).coord V := by
    refine (monomialBasis d).ext fun T => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, siteScale_monomialBasis,
      LinearMap.smul_apply, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      smul_eq_mul, Finsupp.single_apply]
    split_ifs with hT
    · subst hT; ring
    · simp
  have := LinearMap.congr_fun h Y
  simpa using this

theorem firstStepGaussianLinearGeneratorMap_diag (σ : ℂ) :
    firstStepGaussianLinearGeneratorMap (fun i k : Fin d => if i = k then σ else 0)
      (fun i k : Fin d => if i = k then σ else 0) =
      σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) := by
  refine (Pi.basisFun ℂ (Fin (2 * d))).ext fun j => ?_
  by_cases hj : j.val < d
  · have he : (Pi.basisFun ℂ (Fin (2 * d))) j = blackVector (⟨j.val, hj⟩ : Fin d) := by
      rw [Pi.basisFun_apply]; unfold blackVector; congr 1
    rw [he, firstStepGaussianLinearGeneratorMap_black]
    simp [Finset.sum_ite_eq]
  · have he : (Pi.basisFun ℂ (Fin (2 * d))) j =
        whiteVector (⟨j.val - d, by have := j.isLt; omega⟩ : Fin d) := by
      rw [Pi.basisFun_apply]; unfold whiteVector; congr 1; ext; simp; omega
    rw [he, firstStepGaussianLinearGeneratorMap_white]
    simp [Finset.sum_ite_eq]

theorem diagSub_siteScale (σ : ℂ) (Y : Algebra d) :
    diagSub d (siteScale d σ Y) =
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prodMap
        (σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)))
        (ExteriorAlgebra.map ((σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)).prodMap
          (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) (diagSub d Y)) := by
  have key : (diagSub d).comp (siteScale d σ) =
      ((ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prodMap
        (σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)))).comp
        (ExteriorAlgebra.map ((σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)).prodMap
          (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)))).comp (diagSub d) := by
    unfold diagSub siteScale
    simp only [ExteriorAlgebra.map_comp_map]
    congr 1
  exact AlgHom.congr_fun key Y

/-- **Scaling naturality of the step cumulant** (PROVEN): `κ_C(S_σ W) = S_σ κ_{σ²C}(W)`, from the
external naturality and the colour-linear change of integrated variables `ξ ↦ σ ξ`. -/
theorem cumulant_diagSub_siteScale (C : Matrix (Fin d) (Fin d) ℂ) (σ : ℂ) {V : Type*}
    [Fintype V] [LinearOrder V] (X : V → Algebra d) :
    gaussianCovarianceJointCumulant C (fun i => diagSub d (siteScale d σ (X i))) =
      siteScale d σ (gaussianCovarianceJointCumulant (σ ^ 2 • C) (fun i => diagSub d (X i))) := by
  have h1 : (fun i => diagSub d (siteScale d σ (X i))) = fun i =>
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prodMap
        (σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)))
        (ExteriorAlgebra.map ((σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)).prodMap
          (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) (diagSub d (X i))) :=
    funext fun i => diagSub_siteScale σ (X i)
  have h2 : gaussianCovarianceJointCumulant C (fun i =>
      ExteriorAlgebra.map ((σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)).prodMap
        (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) (diagSub d (X i))) =
      gaussianCovarianceJointCumulant (σ ^ 2 • C) (fun i => diagSub d (X i)) := by
    have h := referenceUV_covarianceCumulant_linear C (fun i k : Fin d => if i = k then σ else 0)
      (fun i k : Fin d => if i = k then σ else 0) (fun i => diagSub d (X i))
    rw [firstStepGaussianLinearGeneratorMap_diag] at h
    rw [h]
    congr 1
    ext i j
    simp [Finset.sum_ite_eq, Matrix.smul_apply]
    ring
  rw [h1, gaussianCovarianceJointCumulant_map_external C
    (σ • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)), h2]
  rfl

theorem siteScale_siteScale (σ τ : ℂ) (Y : Algebra d) :
    siteScale d σ (siteScale d τ Y) = siteScale d (σ * τ) Y := by
  have key : (siteScale d σ).comp (siteScale d τ) = siteScale d (σ * τ) := by
    unfold siteScale
    rw [ExteriorAlgebra.map_comp_map]
    congr 1
    ext x; simp [mul_smul]
  exact AlgHom.congr_fun key Y

theorem repr_siteScale (σ : ℂ) (Y : Algebra d) (S : Finset (Fin (2 * d))) :
    (monomialBasis d).repr (siteScale d σ Y) S = σ ^ S.card * (monomialBasis d).repr Y S := by
  have := coord_siteScale σ S Y
  simpa [Module.Basis.coord_apply] using this

/-- **The pinned cluster bound in scale units** (PROVEN): with a rescaling `σ > 0`, the input is
measured with the per-generator factor `σ⁻¹` against the rescaled covariance `σ² C`, and the
output carries the same factor. -/
theorem pinned_coord_cumulant_siteScale_le (C : Matrix (Fin d) (Fin d) ℂ) {σ : ℝ} (hσ : 0 < σ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', ((σ : ℂ) ^ 2 • C) s s' = ⟪u s, v s'⟫_ℂ)
    {γ : ℝ} (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra d)
    (hWeven : ∀ U, (monomialBasis d).repr W U ≠ 0 → Even U.card)
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel ((σ : ℂ) ^ 2 • C) g g') ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * d)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis d).repr W S.1‖ * σ⁻¹ ^ S.1.card *
        (lam + max 1 γ) ^ S.1.card) * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ)
    (r : ℕ) (g : Fin (2 * d)) :
    ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal (‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖ *
        (if g ∈ V then σ⁻¹ ^ V.card * lam ^ V.card else 0)) ≤
      ((r + 1).factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) := by
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  set W' := siteScale d ((σ : ℂ)⁻¹) W with hW'
  have hWW : W = siteScale d (σ : ℂ) W' := by
    rw [hW', siteScale_siteScale, mul_inv_cancel₀ hσ0]
    unfold siteScale
    rw [one_smul, ExteriorAlgebra.map_id]
    rfl
  have hrepr : ∀ S, ‖(monomialBasis d).repr W' S‖ = σ⁻¹ ^ S.card * ‖(monomialBasis d).repr W S‖ := by
    intro S
    rw [hW', repr_siteScale, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hσ]
  have hmain := pinned_coord_cumulant_le ((σ : ℂ) ^ 2 • C) u v hgram hu hv W'
    (fun U hU => hWeven U (by
      intro h0; apply hU; rw [hW', repr_siteScale, h0, mul_zero]))
    hlam ha hrow (fun g => by
      refine le_trans (le_of_eq ?_) (hδ g)
      refine tsum_congr fun S => ?_
      rw [hrepr]; congr 2; ring) r g
  refine le_trans (le_of_eq ?_) hmain
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [hWW]
  rw [cumulant_diagSub_siteScale C (σ : ℂ) (fun _ : Fin (r + 1) => W'), coord_siteScale]
  congr 1
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]
  split_ifs
  · rw [inv_pow]; field_simp
  · simp


theorem extSiteMap_black {D m : ℕ} (B W : Fin D → Fin m → ℂ) (p : Fin D) :
    extSiteMap B W (blackVector p) =
      ∑ a, B p a • phiGen (Pi.single (phiIdx a false) 1 : Gen m) := by
  have he : blackVector p = (Pi.basisFun ℂ (Fin (2 * D))) (p.castLE (by omega)) := by
    rw [Pi.basisFun_apply]; rfl
  rw [he, extSiteMap, Module.Basis.constr_basis]
  simp only [Fin.val_castLE, p.isLt, dite_true]

theorem extSiteMap_white {D m : ℕ} (B W : Fin D → Fin m → ℂ) (p : Fin D) :
    extSiteMap B W (whiteVector p) =
      ∑ a, W p a • phiGen (Pi.single (phiIdx a true) 1 : Gen m) := by
  have he : whiteVector p = (Pi.basisFun ℂ (Fin (2 * D))) ⟨D + p.val, by omega⟩ := by
    rw [Pi.basisFun_apply]; rfl
  rw [he, extSiteMap, Module.Basis.constr_basis]
  have h1 : ¬ (D + p.val < D) := by omega
  simp [h1]

theorem prod_ι_single_eq_sign_smul {d : ℕ} (T : Finset (Fin (2 * d))) (n : ℕ) (hT : T.card = n)
    (f : Fin n → Fin (2 * d)) (hf : Function.Injective f) (hfT : ∀ ℓ, f ℓ ∈ T) :
    ∃ s : ℤˣ, (List.ofFn fun ℓ => ExteriorAlgebra.ι ℂ (Pi.single (f ℓ) 1 : GeneratorSpace d)).prod =
      ((s : ℤ) : ℂ) • monomialBasis d T := by
  subst hT
  set e := T.orderIsoOfFin rfl
  let π0 : Fin T.card → Fin T.card := fun ℓ => e.symm ⟨f ℓ, hfT ℓ⟩
  have hπ0 : Function.Injective π0 := by
    intro x y h
    apply hf
    have := congrArg (fun k => (e k : Fin (2 * d))) h
    simpa [π0] using this
  let π : Equiv.Perm (Fin T.card) := Equiv.ofBijective π0 (Finite.injective_iff_bijective.mp hπ0)
  have hfπ : ∀ ℓ, f ℓ = T.orderEmbOfFin rfl (π ℓ) := by
    intro ℓ
    simp only [π, π0, e, Equiv.ofBijective_apply]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  refine ⟨Equiv.Perm.sign π, ?_⟩
  rw [← ExteriorAlgebra.ιMulti_apply, monomialBasis_eq_ιMulti]
  have hv : (fun ℓ => (Pi.single (f ℓ) 1 : GeneratorSpace d)) =
      (fun k => (Pi.single (T.orderEmbOfFin rfl k) 1 : GeneratorSpace d)) ∘ π := by
    funext ℓ; simp [hfπ ℓ]
  rw [hv, AlternatingMap.map_perm, Units.smul_def, Int.cast_smul_eq_zsmul]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The site generator of leg `ℓ` of `ψ^+_+ ψ^-_+ ψ^+_- ψ^-_-` at the sample point `j`. -/
noncomputable def legGen (N : ℕ) (ℓ : Fin 4) (j : Fin N × Fin N) : Fin (2 * probeDim N) :=
  if legPlus ℓ then ⟨probeDim N + (probeEquiv N (j, legChir ℓ)).val, by
      have := (probeEquiv N (j, legChir ℓ)).isLt; omega⟩
  else (probeEquiv N (j, legChir ℓ)).castLE (by omega)

theorem legProbe_eq (L : ℝ) (N : ℕ) (ℓ : Fin 4) (j : Fin N × Fin N) :
    legProbe L N ℓ j = Pi.single (legGen N ℓ j) 1 := by
  unfold legProbe legGen
  split_ifs <;> rfl

theorem genSite_legGen (N : ℕ) (ℓ : Fin 4) (j : Fin N × Fin N) :
    genSite (legGen N ℓ j) = probeEquiv N (j, legChir ℓ) := by
  unfold legGen genSite
  split_ifs with h1 h2 h2
  · simp at h2
  · ext; simp
  · ext; simp
  · simp at h2

theorem genBlack_legGen (N : ℕ) (ℓ : Fin 4) (j : Fin N × Fin N) :
    genBlack (legGen N ℓ j) = !legPlus ℓ := by
  unfold legGen genBlack
  cases legPlus ℓ <;> simp

theorem legGen_injective (N : ℕ) (j : Fin N × Fin N) : Function.Injective (legGen N · j) := by
  intro ℓ ℓ' h
  have hs := congrArg genSite h
  simp only [genSite_legGen] at hs
  have hc : legChir ℓ = legChir ℓ' := congrArg Prod.snd ((probeEquiv N).injective hs)
  have hb : legPlus ℓ = legPlus ℓ' := by
    have := congrArg genBlack h
    simp only [genBlack_legGen] at this
    simpa using this
  revert hc hb
  fin_cases ℓ <;> fin_cases ℓ' <;> simp [legChir, legPlus]

/-- The site quartic `Σ_j ψ^+_+ ψ^-_+ ψ^+_- ψ^-_-(x_j)` in the probe-site algebra. -/
noncomputable def siteQuartic (N : ℕ) : Algebra (probeDim N) :=
  ∑ j : Fin N × Fin N, (List.ofFn fun ℓ : Fin 4 =>
    ExteriorAlgebra.ι ℂ (Pi.single (legGen N ℓ j) 1 : GeneratorSpace (probeDim N))).prod

theorem phiEmbedGen_extSiteMap_legGen (L : ℝ) (N : ℕ) (ℓ : Fin 4) (j : Fin N × Fin N) :
    phiEmbedGen (extSiteMap (probeBlack c0 L N) (probeWhite c0 L N)
      (Pi.single (legGen N ℓ j) 1)) = fieldVec c0 L N (legPlus ℓ) (legChir ℓ) j := by
  have hre : ∀ (v : Fin (irDim c0 L) → Gen (irDim c0 L)) (c : Fin (irDim c0 L) → ℂ),
      ∑ k, c k • v k = ∑ A : IRPair c0 L, c (irEquiv c0 L A) • v (irEquiv c0 L A) :=
    fun v c => (Equiv.sum_comp (irEquiv c0 L) (fun k => c k • v k)).symm
  rw [← legProbe_eq L]
  unfold legProbe fieldVec
  cases hp : legPlus ℓ
  · simp only [Bool.false_eq_true, ite_false, extSiteMap_black, map_sum, map_smul,
      phiEmbedGen_phiGen_phiIdx]
    rw [hre, Fintype.sum_prod_type]
    simp only [probeBlack, Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single (legChir ℓ)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ite_true, extSiteMap_white, map_sum, map_smul, phiEmbedGen_phiGen_phiIdx]
    rw [hre, Fintype.sum_prod_type]
    simp only [probeWhite, Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single (legChir ℓ)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **The site quartic represents the local quartic** (PROVEN): if the grid resolves the infrared
modes, `F = (L/N)² · ext(Σ_j ψ^+_+ψ^-_+ψ^+_-ψ^-_-(x_j))`. -/
theorem localQuartic_eq_siteQuartic (L : ℝ) (hL : L ≠ 0) (N : ℕ) (hN0 : 0 < N)
    (hN : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) :
    localQuartic c0 L = ((L : ℂ) / N) ^ 2 •
      phiEmbed (ExteriorAlgebra.map (extSiteMap (probeBlack c0 L N) (probeWhite c0 L N))
        (siteQuartic N)) := by
  rw [localQuartic_eq_sampled c0 L hL N hN0 hN, siteQuartic]
  congr 1
  simp only [map_sum, map_list_prod, List.map_ofFn, Function.comp_def, ExteriorAlgebra.map_apply_ι,
    phiEmbed, phiEmbedGen_extSiteMap_legGen]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    positionField_eq_ι, mul_assoc]
  rfl

theorem mem_legGen_image_unique (N : ℕ) (g : Fin (2 * probeDim N)) (j j' : Fin N × Fin N)
    (hj : g ∈ Finset.univ.image (legGen N · j)) (hj' : g ∈ Finset.univ.image (legGen N · j')) :
    j = j' := by
  obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨ℓ', -, h⟩ := Finset.mem_image.mp hj'
  have hs := congrArg genSite h
  simp only [genSite_legGen] at hs
  exact (congrArg Prod.fst ((probeEquiv N).injective hs)).symm

/-- **Rooted activity of the site quartic** (PROVEN): every site generator lies in exactly one
quartic monomial, with coefficient `±1`; with a per-generator weight `ρ`, the rooted activity is
at most `ρ⁴ e^{4u}`. -/
theorem siteQuartic_rooted_le (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (u : ℝ≥0∞) (g : Fin (2 * probeDim N)) :
    (∑' S : {S : Finset (Fin (2 * probeDim N)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis (probeDim N)).repr (siteQuartic N) S.1‖ * ρ ^ S.1.card) *
        rootedTreeExpWeight u S.1) ≤
      ENNReal.ofReal (ρ ^ 4) * rootedTreeExpWeight u (Finset.univ : Finset (Fin 4)) := by
  classical
  set T : Fin N × Fin N → Finset (Fin (2 * probeDim N)) :=
    fun j => Finset.univ.image (legGen N · j) with hT
  have hTc : ∀ j, (T j).card = 4 := fun j => by
    simp only [hT]; rw [Finset.card_image_of_injective _ (legGen_injective N j)]; simp
  have hex := fun j => prod_ι_single_eq_sign_smul (T j) 4 (hTc j) (legGen N · j)
    (legGen_injective N j) (fun ℓ => Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))
  choose s hs using hex
  have hQ : siteQuartic N = ∑ j, (((s j : ℤ) : ℂ)) • monomialBasis (probeDim N) (T j) := by
    unfold siteQuartic; exact Finset.sum_congr rfl fun j _ => hs j
  have hrepr : ∀ S, ‖(monomialBasis (probeDim N)).repr (siteQuartic N) S‖ ≤
      ∑ j, if T j = S then (1 : ℝ) else 0 := by
    intro S
    rw [hQ, map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · rcases Int.units_eq_one_or (s j) with h | h <;> simp [h]
    · simp
  set w4 := rootedTreeExpWeight u (Finset.univ : Finset (Fin 4))
  have hw : ∀ j, rootedTreeExpWeight u (T j) = w4 := fun j => by
    simp only [w4, rootedTreeExpWeight, hTc, Finset.card_univ, Fintype.card_fin]
  set c := ENNReal.ofReal (ρ ^ 4) * w4
  have hterm : ∀ S : {S : Finset (Fin (2 * probeDim N)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis (probeDim N)).repr (siteQuartic N) S.1‖ * ρ ^ S.1.card) *
        rootedTreeExpWeight u S.1 ≤ ∑ j, if T j = S.1 then c else 0 := by
    intro S
    calc _ ≤ ENNReal.ofReal ((∑ j, if T j = S.1 then (1 : ℝ) else 0) * ρ ^ S.1.card) *
          rootedTreeExpWeight u S.1 := by
          gcongr
          exact hrepr S.1
      _ = ∑ j, if T j = S.1 then c else 0 := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with h
          · rw [one_mul, ← h, hTc, hw]
          · simp
  rw [tsum_fintype]
  calc _ ≤ ∑ S : {S : Finset (Fin (2 * probeDim N)) // g ∈ S}, ∑ j, if T j = S.1 then c else 0 :=
        Finset.sum_le_sum fun S _ => hterm S
    _ = ∑ j, ∑ S : {S : Finset (Fin (2 * probeDim N)) // g ∈ S}, if T j = S.1 then c else 0 :=
        Finset.sum_comm
    _ = ∑ j, if g ∈ T j then c else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hg
        · rw [Finset.sum_eq_single ⟨T j, hg⟩]
          · simp
          · intro S _ hS
            exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h.symm) hS
          · intro h; exact absurd (Finset.mem_univ _) h
        · refine Finset.sum_eq_zero fun S _ => ?_
          exact ite_eq_right_iff.mpr fun h => absurd (h ▸ S.2) hg
    _ ≤ c := by
        rw [← Finset.sum_filter]
        calc _ = ((Finset.univ.filter fun j => g ∈ T j).card : ℝ≥0∞) * c := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * c := by
              gcongr
              exact_mod_cast Finset.card_le_one.mpr fun j hj j' hj' =>
                mem_legGen_image_unique N g j j' (Finset.mem_filter.mp hj).2
                  (Finset.mem_filter.mp hj').2
          _ = c := one_mul c

/-- **Power counting of the quartic input at scale `k`** (PROVEN): in the scale units
`σ = 2^{k/2}` (`S_σ`, `cumulant_diagSub_siteScale`), uniformly in `k`, `L`, the grid and
`‖z‖ ≤ ρ`: the rescaled probe covariance `σ² G^{(k,z)}` has a Gram representation with vectors of
norm `≤ √Γ`, `Γ = 192 c₀/(π²√Δ)`; its tree-line rows are `≤ G_k = 4 (N/L)² D 4^k`; the input
`t (L/N)² Σ_j ψ⁴(x_j)` has rescaled rooted activity `≤ δ_k = |t| (L/N)² 4^{-k} (λ + max 1 √Γ)⁴
e^{4a}`; and `G_k δ_k = 4 D |t| (λ + max 1 √Γ)⁴ e^{4a}` does not depend on `k`, `L` or `N`. -/
theorem probeScale_quartic_powerCounting (hc : 0 < c0) :
    ∃ ρ Dc : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ Dc ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (L : ℝ), 0 < L →
      ∀ N : ℕ, 0 < N → L ≤ N * (Real.pi / c0) →
      (∀ s s', ((Real.sqrt (2 ^ k) : ℂ) ^ 2 • P.probeCovarianceScale c0 L N k z) s s' =
        ⟪(Real.sqrt (2 ^ k) : ℂ) • P.probeGramUScale c0 L N k z s,
          (Real.sqrt (2 ^ k) : ℂ) • P.probeGramVScale c0 L N k z s'⟫_ℂ) ∧
      (∀ s, ‖(Real.sqrt (2 ^ k) : ℂ) • P.probeGramUScale c0 L N k z s‖ ≤
        Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc))) ∧
      (∀ s, ‖(Real.sqrt (2 ^ k) : ℂ) • P.probeGramVScale c0 L N k z s‖ ≤
        Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc))) ∧
      (∀ g, (∑' g', 2 * genKernel ((Real.sqrt (2 ^ k) : ℂ) ^ 2 •
          P.probeCovarianceScale c0 L N k z) g g') ≤
        ENNReal.ofReal (4 * ((N / L) ^ 2 * (Dc * 4 ^ k)))) ∧
      ∀ (t lam : ℝ) (u : ℝ≥0∞), 0 ≤ lam → ∀ g,
        (∑' S : {S : Finset (Fin (2 * probeDim N)) // g ∈ S},
          ENNReal.ofReal (‖(monomialBasis (probeDim N)).repr
              (((t : ℂ) * ((L : ℂ) / N) ^ 2) • siteQuartic N) S.1‖ *
            (Real.sqrt (2 ^ k))⁻¹ ^ S.1.card *
            (lam + max 1 (Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc)))) ^ S.1.card) *
          rootedTreeExpWeight u S.1) ≤
        ENNReal.ofReal (|t| * (L / N) ^ 2 / 4 ^ k *
            (lam + max 1 (Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc)))) ^ 4) *
          rootedTreeExpWeight u (Finset.univ : Finset (Fin 4)) := by
  obtain ⟨ρ, Dc, hρ, hρ2, hD, hrow⟩ := P.probeScale_genKernel_row_le c0 hc
  refine ⟨ρ, Dc, hρ, hρ2, hD, fun z hz k L hL N hN hsp => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s s'
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← P.probeCovarianceScale_eq_inner c0 hL.ne' hN k z s s', Matrix.smul_apply, smul_eq_mul]
    ring
  · intro s
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hu := P.norm_probeGramUScale_sq_le c0 hc hL k (hz.trans hρ2) s
    calc Real.sqrt (2 ^ k) * ‖P.probeGramUScale c0 L N k z s‖ ≤
          Real.sqrt (2 ^ k) * Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k) :=
          mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hu) (Real.sqrt_nonneg _)
      _ = _ := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp
  · intro s
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hv := P.norm_probeGramVScale_sq_le c0 hc hL k (hz.trans hρ2) s
    calc Real.sqrt (2 ^ k) * ‖P.probeGramVScale c0 L N k z s‖ ≤
          Real.sqrt (2 ^ k) * Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k) :=
          mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hv) (Real.sqrt_nonneg _)
      _ = _ := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp
  · intro g
    have hk : ∀ g g', genKernel ((Real.sqrt (2 ^ k) : ℂ) ^ 2 • P.probeCovarianceScale c0 L N k z)
        g g' = ENNReal.ofReal (2 ^ k) * genKernel (P.probeCovarianceScale c0 L N k z) g g' := by
      intro g g'
      unfold genKernel
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ k)]
      rw [← mul_add, ENNReal.ofReal_mul (by positivity)]
    simp only [hk]
    calc (∑' g', 2 * (ENNReal.ofReal (2 ^ k) *
            genKernel (P.probeCovarianceScale c0 L N k z) g g')) =
          ENNReal.ofReal (2 ^ k) * ∑' g', 2 * genKernel (P.probeCovarianceScale c0 L N k z) g g' := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun g' => mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal (2 ^ k) * ENNReal.ofReal (4 * ((N / L) ^ 2 * (Dc * 2 ^ k))) :=
          by gcongr; exact hrow z hz k L hL N hN hsp g
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          ring
  · intro t lam u hlam g
    have hM : 0 ≤ lam + max 1 (Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc))) :=
      add_nonneg hlam (le_trans zero_le_one (le_max_left _ _))
    have hρ' : 0 ≤ (Real.sqrt (2 ^ k))⁻¹ *
        (lam + max 1 (Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc)))) :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM
    have key := siteQuartic_rooted_le N hρ' u g
    have hnorm : ‖(t : ℂ) * ((L : ℂ) / N) ^ 2‖ = |t| * (L / N) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hL, Complex.norm_natCast]
    calc _ = ENNReal.ofReal (|t| * (L / N) ^ 2) * ∑' S : {S : Finset (Fin (2 * probeDim N)) // g ∈ S},
          ENNReal.ofReal (‖(monomialBasis (probeDim N)).repr (siteQuartic N) S.1‖ *
            ((Real.sqrt (2 ^ k))⁻¹ *
              (lam + max 1 (Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc))))) ^ S.1.card) *
            rootedTreeExpWeight u S.1 := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun S => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, hnorm, mul_pow]
          ring
      _ ≤ ENNReal.ofReal (|t| * (L / N) ^ 2) * (ENNReal.ofReal (((Real.sqrt (2 ^ k))⁻¹ *
            (lam + max 1 (Real.sqrt (192 * c0 / (Real.pi ^ 2 * P.sqrtDisc))))) ^ 4) *
            rootedTreeExpWeight u (Finset.univ : Finset (Fin 4))) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have h4 : (Real.sqrt (2 ^ k)) ^ 4 = 4 ^ k := by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity), ← pow_mul,
              show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
          rw [mul_pow, inv_pow, h4]
          ring

end TiltedIsing.Impl.Reference.GMT20Parameters
