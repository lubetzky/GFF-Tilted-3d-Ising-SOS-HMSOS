-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardModulation
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardSymmetry
public import TiltedIsing.Impl.RG.DiracParityGaussian
import Mathlib.Tactic

/-! # The one-density expectation of the Ward model vanishes coefficientwise

GMT20 (4.3), (4.6)–(4.12). Every Taylor coefficient of the one-density insertion of the finite
Ward model is zero: `E(ρ_a(p) Vⁿ) = 0` for every chirality `a`, every transfer `p` and every
`n`, where `E` is the finite Gaussian expectation and `V` the unit-coupling interaction
`Σ_p L² v̂(p) ρ_true(p) ρ_false(-p)`.

* `p ≠ 0` (momentum conservation): the pair scaling by `e_σ(k)` on every mode (both
  chiralities) preserves the diagonal Gaussian (`gaussianExpectation_pairScaling`), fixes `V`
  and multiplies `ρ_a(p)` by `e_σ(p)`; at `σ = p`, `e_σ(p) = e^{|p|²} ≠ 1`.
* `p = 0` (momentum reversal): the relabeling `ψ_k ↦ i ψ_{-1-k}` of black and white generators
  (physical momentum `q ↦ -q`) preserves the Gaussian because the covariance is odd
  (`D_ω(-q) = -D_ω(q)`, radial cutoff; `diracParity_gaussian_reflection`), sends `ρ_a(p)` to
  `-ρ_a(-p)` and fixes `V` (even potential). A term with `n` vertices and one density
  therefore equals its negative.

The vanishing of the two one-source series (`gmt20WardTwoSourceSeries_singleton_eq_zero`) is
the input of the pressure insertion identity (`SharpTwoEdgeWardPressure`).
-/

@[expose] public section

open Classical PowerSeries
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-! ### Coefficients of the two-source series -/

/-- The `n`-th coefficient of the Ward two-source series: `(Z²)ⁿ E(Y_A Vⁿ)/n!`. -/
theorem gmt20WardTwoSourceSeries_coeff (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2)) (n : ℕ) :
    coeff n (gmt20WardTwoSourceSeries P L hL N J A) =
      (n.factorial : ℂ)⁻¹ * ((P.wavefunction.val : ℂ) ^ 2) ^ n *
        gaussianExpectation (gmt20WardGaussianKernel P L hL N)
          (gmt20WardGaussianKernel_det_ne_zero P L hL N)
          ((((∏ i ∈ A, referenceTwoSourceEvenInsertions L hL N J i :
              Grassmann.Algebra.even _)) : Grassmann.Algebra _) *
            referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L) ^ n) := by
  simp only [gmt20WardTwoSourceSeries, LinkedCluster.momentSeries, coeff_mk,
    twoSourceEvenMoment, gaussianExpectationLinearMap_apply]
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, mul_assoc]
  rfl

/-! ### Momentum conservation, coefficientwise -/

/-- Mode weights `e_σ(k)` on every retained mode, of both chiralities. -/
noncomputable def referenceDensityTranslationWeight (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) : ℂ :=
  referenceDensityMomentumCharacter σ (referenceDensityTorusDecode L hL N i).2.1

theorem referenceDensityTranslation_densityFourier (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ)
    (ω : Bool) (p : ℤ × ℤ) :
    grassmannPairScaling (referenceDensityTranslationWeight L hL N σ)
        (referenceDensityTorusDensityFourier L hL N ω p) =
      referenceDensityMomentumCharacter σ p • referenceDensityTorusDensityFourier L hL N ω p := by
  unfold referenceDensityTorusDensityFourier bilinearForm
  simp only [map_sum, map_smul, grassmannPairScaling_pair, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold referenceDensityTorusDensityMatrix
  dsimp only
  split_ifs with h
  · obtain ⟨-, -, hp⟩ := h
    have hμ : referenceDensityTranslationWeight L hL N σ i *
        (referenceDensityTranslationWeight L hL N σ j)⁻¹ =
          referenceDensityMomentumCharacter σ p := by
      unfold referenceDensityTranslationWeight referenceDensityMomentumCharacter
      rw [← hp, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hμ]
    ring
  · simp

theorem referenceDensityMomentumCharacter_mul_neg (σ : ℝ × ℝ) (q : ℤ × ℤ) :
    referenceDensityMomentumCharacter σ q * referenceDensityMomentumCharacter σ (-q) = 1 := by
  unfold referenceDensityMomentumCharacter
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  push_cast
  ring

theorem referenceDensityTranslation_interaction (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ)
    (g : ℂ) (vHat : ℤ × ℤ → ℂ) :
    grassmannPairScaling (referenceDensityTranslationWeight L hL N σ)
        (referenceDensityTorusInteraction L hL N g vHat) =
      referenceDensityTorusInteraction L hL N g vHat := by
  unfold referenceDensityTorusInteraction
  simp only [map_sum, map_smul, map_mul, referenceDensityTranslation_densityFourier,
    smul_mul_smul_comm, referenceDensityMomentumCharacter_mul_neg, one_smul]

private theorem gmt20WardGaussianKernel_inv_diagonal (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) : ∃ c, (gmt20WardGaussianKernel P L hL N)⁻¹ = Matrix.diagonal c :=
  ⟨_, by unfold gmt20WardGaussianKernel; exact Matrix.inv_diagonal _⟩

/-- The one-density moment `E(ρ_a(p) Vⁿ)` vanishes for `p ≠ 0`. -/
theorem gmt20WardMoment_densityFourier_eq_zero_of_ne (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (a : Bool) (p : ℤ × ℤ) (hp : p ≠ 0) (n : ℕ) :
    gaussianExpectation (gmt20WardGaussianKernel P L hL N)
        (gmt20WardGaussianKernel_det_ne_zero P L hL N)
        (referenceDensityTorusDensityFourier L hL N a p *
          referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L) ^ n) = 0 := by
  obtain ⟨c, hc⟩ := gmt20WardGaussianKernel_inv_diagonal P L hL N
  set σ : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))
  set V := referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L)
  have hx := mul_mem_pairHomogeneous (referenceDensityTorusDensityFourier_mem L hL N a p)
    (pow_mem_pairHomogeneous (referenceDensityTorusInteraction_mem L hL N 1
      (gmt20WardPotentialSample P L)) n)
  have h := gaussianExpectation_pairScaling _ (gmt20WardGaussianKernel_det_ne_zero P L hL N) c hc
    (referenceDensityTranslationWeight L hL N σ)
    (fun i => referenceDensityMomentumCharacter_ne_zero _ _) hx
  rw [map_mul, map_pow, referenceDensityTranslation_densityFourier,
    referenceDensityTranslation_interaction, smul_mul_assoc,
    ← gaussianExpectationLinearMap_apply, map_smul, gaussianExpectationLinearMap_apply,
    smul_eq_mul] at h
  have hne : referenceDensityMomentumCharacter σ p ≠ 1 := by
    intro h1
    have hn := referenceDensityMomentumCharacter_norm σ p
    rw [h1, norm_one] at hn
    have hpos : 0 < (p.1 : ℝ) * p.1 + (p.2 : ℝ) * p.2 := by
      rcases p with ⟨p1, p2⟩
      have : p1 ≠ 0 ∨ p2 ≠ 0 := by
        by_cases h1 : p1 = 0
        · exact Or.inr fun h2 => hp (Prod.ext h1 h2)
        · exact Or.inl h1
      rcases this with h1 | h1
      · have : (0 : ℝ) < (p1 : ℝ) * p1 := mul_self_pos.mpr (by exact_mod_cast h1)
        nlinarith [mul_self_nonneg (p2 : ℝ)]
      · have : (0 : ℝ) < (p2 : ℝ) * p2 := mul_self_pos.mpr (by exact_mod_cast h1)
        nlinarith [mul_self_nonneg (p1 : ℝ)]
    have := Real.add_one_le_exp ((p.1 : ℝ) * p.1 + (p.2 : ℝ) * p.2)
    linarith
  have h2 : (referenceDensityMomentumCharacter σ p - 1) *
      gaussianExpectation (gmt20WardGaussianKernel P L hL N)
        (gmt20WardGaussianKernel_det_ne_zero P L hL N)
        (referenceDensityTorusDensityFourier L hL N a p * V ^ n) = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

/-! ### Momentum reversal -/

/-- Momentum reversal of an antiperiodic mode label: `k ↦ -1 - k` (physical `q ↦ -q`). -/
def referenceDensityModeReversal (k : ℤ × ℤ) : ℤ × ℤ := (-1 - k.1, -1 - k.2)

theorem referenceDensityModeReversal_involutive :
    Function.Involutive referenceDensityModeReversal := by
  intro k
  simp [referenceDensityModeReversal]

theorem referenceDensityPhysicalModeMomentum_reversal (L : ℝ) (k : ℤ × ℤ) :
    referenceDensityPhysicalModeMomentum L (referenceDensityModeReversal k) =
      -referenceDensityPhysicalModeMomentum L k := by
  unfold referenceDensityPhysicalModeMomentum referenceDensityModeCoordinate
    referenceDensityModeReversal
  ext <;> simp <;> ring

theorem referenceDensityCutoffMultiplier_reversal (L : ℝ) (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityCutoffMultiplier L N (referenceDensityModeReversal k) =
      referenceDensityCutoffMultiplier L N k := by
  unfold referenceDensityCutoffMultiplier
  rw [referenceDensityPhysicalModeMomentum_reversal, smul_neg, honeycombShellCutoff_even]

/-- Momentum reversal of a retained mode. -/
def referenceDensityRetainedReversal (L : ℝ) (hL : 0 < L) (N : ℕ)
    (k : ReferenceDensityRetainedMode L hL N) : ReferenceDensityRetainedMode L hL N :=
  ⟨referenceDensityModeReversal k.1, by
    change referenceDensityCutoffMultiplier L N _ ≠ 0
    rw [referenceDensityCutoffMultiplier_reversal]
    exact k.2⟩

theorem referenceDensityTorusMomentum_reversal (L : ℝ) (k : ℤ × ℤ) :
    referenceDensityTorusMomentum L (referenceDensityModeReversal k) =
      -referenceDensityTorusMomentum L k := by
  unfold referenceDensityTorusMomentum
  rw [referenceDensityPhysicalModeMomentum_reversal]
  simp only [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]
  ring

theorem referenceDensityDiracDispersion_neg (ω : Bool) (z : ℂ) :
    referenceDensityDiracDispersion ω (-z) = -referenceDensityDiracDispersion ω z := by
  unfold referenceDensityDiracDispersion
  cases ω <;> simp <;> ring

theorem gmt20WardModeCovariance_reversal (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω : Bool) (k : ReferenceDensityRetainedMode L hL N) :
    gmt20WardModeCovariance P L hL N (ω, referenceDensityRetainedReversal L hL N k) =
      -gmt20WardModeCovariance P L hL N (ω, k) := by
  unfold gmt20WardModeCovariance referenceDensityPropagatorMultiplier
  simp only [referenceDensityRetainedReversal]
  rw [referenceDensityCutoffMultiplier_reversal, referenceDensityTorusMomentum_reversal,
    referenceDensityDiracDispersion_neg, div_neg, mul_neg]

/-- Momentum reversal on the finite Grassmann labels (chirality kept). -/
noncomputable def referenceDensityFieldReversal (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  referenceDensityTorusFieldModeEquiv L hL N ((referenceDensityTorusDecode L hL N i).1,
    referenceDensityRetainedReversal L hL N (referenceDensityTorusDecode L hL N i).2)

theorem referenceDensityTorusDecode_fieldReversal (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    referenceDensityTorusDecode L hL N (referenceDensityFieldReversal L hL N i) =
      ((referenceDensityTorusDecode L hL N i).1,
        referenceDensityRetainedReversal L hL N (referenceDensityTorusDecode L hL N i).2) := by
  unfold referenceDensityTorusDecode referenceDensityFieldReversal
  exact (referenceDensityTorusFieldModeEquiv L hL N).symm_apply_apply _

theorem referenceDensityFieldReversal_involutive (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Function.Involutive (referenceDensityFieldReversal L hL N) := by
  intro i
  apply (referenceDensityTorusFieldModeEquiv L hL N).symm.injective
  change referenceDensityTorusDecode L hL N _ = referenceDensityTorusDecode L hL N i
  rw [referenceDensityTorusDecode_fieldReversal, referenceDensityTorusDecode_fieldReversal]
  exact Prod.ext rfl (Subtype.ext (referenceDensityModeReversal_involutive _))

private theorem gmt20WardModeCovariance_ne_zero' (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (i : ReferenceDensityTorusFieldMode L hL N) :
    gmt20WardModeCovariance P L hL N i ≠ 0 := by
  have hZ := P.wavefunction.property
  have hΔ := Real.sqrt_pos.mpr P.discriminant.property
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (referenceDensityPropagatorMultiplier_ne_zero L hL N i.1 i.2)

theorem gmt20WardGaussianKernel_inv_eq (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) : (gmt20WardGaussianKernel P L hL N)⁻¹ =
      Matrix.diagonal (fun i => gmt20WardModeCovariance P L hL N
        (referenceDensityTorusDecode L hL N i)) := by
  apply Matrix.inv_eq_left_inv
  unfold gmt20WardGaussianKernel
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  funext i
  exact mul_inv_cancel₀ (gmt20WardModeCovariance_ne_zero' P L hL N _)

/-- The reversal map on the generator space: `ψ_i ↦ i ψ_{r(i)}` for both colours. -/
noncomputable abbrev referenceDensityReversalMap (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₐ[ℂ]
      Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I (referenceDensityFieldReversal L hL N)
    (referenceDensityFieldReversal L hL N))

/-- **The Gaussian expectation is invariant under momentum reversal** (odd covariance). -/
theorem gmt20WardGaussian_reversal (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (F : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    gaussianExpectation (gmt20WardGaussianKernel P L hL N)
        (gmt20WardGaussianKernel_det_ne_zero P L hL N) (referenceDensityReversalMap L hL N F) =
      gaussianExpectation (gmt20WardGaussianKernel P L hL N)
        (gmt20WardGaussianKernel_det_ne_zero P L hL N) F := by
  set r := referenceDensityFieldReversal L hL N
  have hinj : Function.Injective r := (referenceDensityFieldReversal_involutive L hL N).injective
  have hodd : ∀ i j, (gmt20WardGaussianKernel P L hL N)⁻¹.transpose (r i) (r j) =
      -(gmt20WardGaussianKernel P L hL N)⁻¹.transpose i j := by
    intro i j
    rw [gmt20WardGaussianKernel_inv_eq, Matrix.diagonal_transpose]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
        referenceDensityTorusDecode_fieldReversal, gmt20WardModeCovariance_reversal]
    · rw [Matrix.diagonal_apply_ne _ (hinj.ne hij), Matrix.diagonal_apply_ne _ hij, neg_zero]
  have h := diracParity_gaussian_reflection _ r hodd F
  rw [gaussianCovarianceFunctional_eq_gaussianExpectation _
    (gmt20WardGaussianKernel_det_ne_zero P L hL N), gaussianExpectationLinearMap_apply,
    gaussianExpectationLinearMap_apply] at h
  exact h

theorem referenceDensityReversalMap_psiB (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    referenceDensityReversalMap L hL N (psiB i) =
      Complex.I • psiB (referenceDensityFieldReversal L hL N i) := by
  change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℂ (blackVector i)) = _
  rw [ExteriorAlgebra.map_apply_ι, diracScalarGeneratorMap, LinearMap.smul_apply,
    gaussianGeneratorMap_black, map_smul]
  rfl

theorem referenceDensityReversalMap_psiW (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    referenceDensityReversalMap L hL N (psiW i) =
      Complex.I • psiW (referenceDensityFieldReversal L hL N i) := by
  change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℂ (whiteVector i)) = _
  rw [ExteriorAlgebra.map_apply_ι, diracScalarGeneratorMap, LinearMap.smul_apply,
    gaussianGeneratorMap_white, map_smul]
  rfl

theorem referenceDensityReversalMap_pair (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i j : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    referenceDensityReversalMap L hL N (pair i j) =
      -pair (referenceDensityFieldReversal L hL N i) (referenceDensityFieldReversal L hL N j) := by
  unfold pair
  rw [map_mul, referenceDensityReversalMap_psiB, referenceDensityReversalMap_psiW,
    smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]

theorem referenceDensityTorusDensityMatrix_reversal (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) (i j : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    referenceDensityTorusDensityMatrix L hL N ω (-p) (referenceDensityFieldReversal L hL N i)
        (referenceDensityFieldReversal L hL N j) =
      referenceDensityTorusDensityMatrix L hL N ω p i j := by
  unfold referenceDensityTorusDensityMatrix
  dsimp only
  rw [referenceDensityTorusDecode_fieldReversal, referenceDensityTorusDecode_fieldReversal]
  simp only [referenceDensityRetainedReversal, referenceDensityModeReversal]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [Prod.ext_iff] at h3 ⊢
    simp only [Prod.fst_neg, Prod.snd_neg] at h3
    constructor <;> omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [Prod.ext_iff] at h3 ⊢
    simp only [Prod.fst_neg, Prod.snd_neg]
    constructor <;> omega

/-- **Reversal of a density mode**: `ρ_ω(p) ↦ -ρ_ω(-p)`. -/
theorem referenceDensityReversalMap_densityFourier (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) :
    referenceDensityReversalMap L hL N (referenceDensityTorusDensityFourier L hL N ω p) =
      -referenceDensityTorusDensityFourier L hL N ω (-p) := by
  set r := referenceDensityFieldReversal L hL N
  set e := (referenceDensityFieldReversal_involutive L hL N).toPerm
  unfold referenceDensityTorusDensityFourier bilinearForm
  simp only [map_sum, map_smul, referenceDensityReversalMap_pair, smul_neg,
    Finset.sum_neg_distrib]
  congr 1
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  change referenceDensityTorusDensityMatrix L hL N ω (-p) (r i) (r j) • pair (r i) (r j) = _
  rw [referenceDensityTorusDensityMatrix_reversal]

theorem neg_mem_referenceDensityTorusDifferenceSet (L : ℝ) (hL : 0 < L) (N : ℕ) {p : ℤ × ℤ}
    (hp : p ∈ referenceDensityTorusDifferenceSet L hL N) :
    -p ∈ referenceDensityTorusDifferenceSet L hL N := by
  obtain ⟨ij, -, rfl⟩ := Finset.mem_image.mp hp
  refine Finset.mem_image.mpr ⟨(ij.2, ij.1), Finset.mem_univ _, ?_⟩
  ext <;> simp

/-- **Reversal fixes the interaction** (the sampled potential is even). -/
theorem referenceDensityReversalMap_interaction (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (g : ℂ) :
    referenceDensityReversalMap L hL N
        (referenceDensityTorusInteraction L hL N g (gmt20WardPotentialSample P L)) =
      referenceDensityTorusInteraction L hL N g (gmt20WardPotentialSample P L) := by
  unfold referenceDensityTorusInteraction
  simp only [map_sum, map_smul, map_mul, referenceDensityReversalMap_densityFourier,
    neg_mul_neg, neg_neg]
  refine Finset.sum_nbij' (fun p => -p) (fun p => -p)
    (fun p hp => neg_mem_referenceDensityTorusDifferenceSet L hL N hp)
    (fun p hp => neg_mem_referenceDensityTorusDifferenceSet L hL N hp)
    (fun p _ => neg_neg p) (fun p _ => neg_neg p) fun p _ => ?_
  rw [gmt20WardPotentialSample_neg, neg_neg]

/-- The one-density moment `E(ρ_a(0) Vⁿ)` vanishes (momentum reversal). -/
theorem gmt20WardMoment_densityFourier_zero_eq_zero (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (a : Bool) (n : ℕ) :
    gaussianExpectation (gmt20WardGaussianKernel P L hL N)
        (gmt20WardGaussianKernel_det_ne_zero P L hL N)
        (referenceDensityTorusDensityFourier L hL N a 0 *
          referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L) ^ n) = 0 := by
  have h := gmt20WardGaussian_reversal P L hL N
    (referenceDensityTorusDensityFourier L hL N a 0 *
      referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L) ^ n)
  rw [map_mul, map_pow, referenceDensityReversalMap_densityFourier,
    referenceDensityReversalMap_interaction, neg_zero, neg_mul,
    ← gaussianExpectationLinearMap_apply, map_neg, gaussianExpectationLinearMap_apply] at h
  linear_combination -h / 2

/-- **The one-density moments vanish**: `E(ρ_a(p) Vⁿ) = 0` for all `a, p, n`. -/
theorem gmt20WardMoment_densityFourier_eq_zero (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (a : Bool) (p : ℤ × ℤ) (n : ℕ) :
    gaussianExpectation (gmt20WardGaussianKernel P L hL N)
        (gmt20WardGaussianKernel_det_ne_zero P L hL N)
        (referenceDensityTorusDensityFourier L hL N a p *
          referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L) ^ n) = 0 := by
  by_cases hp : p = 0
  · subst hp
    exact gmt20WardMoment_densityFourier_zero_eq_zero P L hL N a n
  · exact gmt20WardMoment_densityFourier_eq_zero_of_ne P L hL N a p hp n

/-- **The one-source series vanish** for single-mode sources: every Taylor coefficient of the
unnormalized one-density insertion is zero. -/
theorem gmt20WardTwoSourceSeries_singleton_eq_zero (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (J : Fin 2 → ReferenceDensityTorusSource) (i : Fin 2) (a : Bool)
    (p : ℤ × ℤ) (hJ : J i = {⟨a, p, 1⟩}) :
    gmt20WardTwoSourceSeries P L hL N J {i} = 0 := by
  ext n
  rw [gmt20WardTwoSourceSeries_coeff, map_zero, Finset.prod_singleton]
  have hx : ((referenceTwoSourceEvenInsertions L hL N J i : Grassmann.Algebra.even _) :
      Grassmann.Algebra _) = referenceDensityTorusDensityFourier L hL N a p := by
    change referenceDensityTorusSourceInsertion L hL N (J i) = _
    rw [hJ, referenceDensityTorusSourceInsertion, Finset.sum_singleton, one_smul]
  rw [hx, gmt20WardMoment_densityFourier_eq_zero, mul_zero]

end TiltedIsing.Impl.RG

/-!
## Statements

### `gmt20WardMoment_densityFourier_eq_zero` (PROVED; no premise)
* Source: GMT20 (4.3) (diagonal Fourier covariance `g_ω(k) = χ_N(k)/D_ω(k)`, odd in `k`), (4.11)
  (even potential), on the antiperiodic torus. Lean: for all `P, L > 0, N, a, p, n`,
  `E_{L,N}(ρ_a(p) · Vⁿ) = 0`, `V = referenceDensityTorusInteraction L hL N 1 (v̂ sampled)`.
* `p ≠ 0`: momentum conservation (`gaussianExpectation_pairScaling` with weights `e_p(k)`).
  `p = 0`: reversal `k ↦ -1-k` (`gmt20WardGaussian_reversal`, from
  `diracParity_gaussian_reflection`), `ρ_a(0) ↦ -ρ_a(0)`, `V ↦ V`.

### `gmt20WardTwoSourceSeries_singleton_eq_zero` (PROVED; no premise beyond `J i` single-mode)
* `gmt20WardTwoSourceSeries P L hL N J {i} = 0` whenever `J i = {⟨a, p, 1⟩}`.
-/
