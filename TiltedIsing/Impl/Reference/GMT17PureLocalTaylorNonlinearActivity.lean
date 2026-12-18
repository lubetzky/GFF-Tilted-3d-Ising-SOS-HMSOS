-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatialLog
import TiltedIsing.Impl.Reference.GMT17PureLocalBBFValence
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterTree

/-! # Quadratic activity bound before the Taylor subtraction

The valence reserve is chosen once for all scales. The inverse cell
area of the tree lines cancels the cell area of the pinned interaction.
Consequently the nonlinear connected tail is quadratic in its
dimensionless input activity, uniformly in the terminal scale.
-/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- Generator positions in the torus measured in the current scale units. -/
@[expose] noncomputable def taylorJetPosition (L : ℝ) (N k : ℕ) (g : Fin (2 * taylorJetDim N)) :
    AddCircle (L / (2 : ℝ)^k) × AddCircle (L / (2 : ℝ)^k) :=
  scaleTorusPoint L N k ((taylorJetEquiv N).symm (genSite g)).1.1

/-- The weighted site activity is proportional to the rescaled area of
one grid cell. The hypothesis is on the chosen coefficient representative. -/
@[expose] def TaylorJetRootedBound (L : ℝ) (N k : ℕ) (κ ρ : ℝ)
    (W : Algebra (taylorJetDim N)) (δ : ℝ) : Prop :=
  ∀ g, (∑' S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S},
    ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr W S.1‖ * ρ^S.1.card) *
      ENNReal.ofReal (referenceUV_steinerWeight κ (S.1.image (taylorJetPosition L N k)))) ≤
    ENNReal.ofReal (δ * ((L / N) / 2^k)^2)

private theorem ofReal_tail_majorant_le (A D δ a : ℝ) (hA : 0 < A) (hD : 0 < D)
    (hδ : 0 ≤ δ) (ha : 0 < a) (hδs : 4 * (D * δ / a) ≤ 1 / 2) :
    ENNReal.ofReal (δ * A) *
        (4 * (ENNReal.ofReal (D / A) * ENNReal.ofReal (δ * A) / ENNReal.ofReal a)) *
        (1 - 4 * (ENNReal.ofReal (D / A) * ENNReal.ofReal (δ * A) / ENNReal.ofReal a))⁻¹ ≤
      ENNReal.ofReal (A * (8 * D / a) * δ^2) := by
  let q := 4 * (D * δ / a)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqeq : (4 * (ENNReal.ofReal (D / A) * ENNReal.ofReal (δ * A) / ENNReal.ofReal a)) =
      ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ D / A), ← ENNReal.ofReal_div_of_pos ha,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    dsimp [q]
    field_simp
  rw [hqeq]
  have hden : 0 < 1 - q := by dsimp [q]; linarith
  have hden' : 1 / 2 ≤ 1 - q := by dsimp [q]; linarith
  have hinv : (1 - ENNReal.ofReal q)⁻¹ ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq, ← ENNReal.ofReal_inv_of_pos hden]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_eq_one_div, div_le_iff₀ hden]
    linarith
  calc
    _ ≤ ENNReal.ofReal (δ * A) * ENNReal.ofReal q * ENNReal.ofReal 2 :=
      mul_le_mul' le_rfl hinv
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ δ * A),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ δ * A * q)]
      congr 1
      dsimp [q]
      ring

/-- A rooted activity bound with a given weight on the monomial support. -/
@[expose] def TaylorJetWeightedRootedBound (L : ℝ) (N k : ℕ) (ρ : ℝ)
    (sw : Finset (Fin (2 * taylorJetDim N)) → ℝ≥0∞)
    (W : Algebra (taylorJetDim N)) (δ : ℝ) : Prop :=
  ∀ g, (∑' S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S},
    ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr W S.1‖ * ρ^S.1.card) * sw S.1) ≤
    ENNReal.ofReal (δ * ((L / N) / 2^k)^2)

/-- The count and Gram estimates for the connected tail apply to every
monotone support weight that glues under the bounded tree-line weight.
The input valence base can be chosen above a common threshold. -/
theorem taylorJetNonlinearActivity_le_of_weightedRootedBound (hc : 0 < c0) :
    ∃ κ ρmin : ℝ, 0 < κ ∧ 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
      ∃ a ε K : ℝ, 0 < a ∧ 0 < ε ∧ 0 < K ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi / c0) →
        ∀ sw : Finset (Fin (2 * taylorJetDim N)) → ℝ≥0∞,
        (∀ V S, V.Nonempty → V ⊆ S → sw V ≤ sw S) →
        (∀ (r : ℕ) (τ : Fin (r + 1) → Finset (Fin (2 * taylorJetDim N)))
          (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
          (x y : Fin r → Fin (2 * taylorJetDim N)),
          (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) → (∀ j, y j ∈ τ j.succ) →
          sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) *
            ∏ j, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
              (taylorJetPosition L N k (x j)) (taylorJetPosition L N k (y j)))) →
        ∀ W : Algebra (taylorJetDim N),
        (∀ S, (monomialBasis (taylorJetDim N)).repr W S ≠ 0 → Even S.card) →
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε → TaylorJetWeightedRootedBound L N k ρ sw W δ →
        TaylorJetWeightedRootedBound L N k (7 * ρ / 8) sw
          (basisTsum (monomialBasis (taylorJetDim N))
            (fun r => siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z) W (r + 2)))
          (K * δ^2) := by
  classical
  obtain ⟨κ, D, hκ, hD, hrow⟩ := P.normalizedTaylorJetCov_steiner_row_le c0 hc
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let ρmin := 16 * max 1 γ
  have hρmin : 1 ≤ ρmin := by dsimp [ρmin]; linarith [le_max_left 1 γ]
  refine ⟨κ, ρmin, hκ, hρmin, ?_⟩
  intro ρ hρ
  obtain ⟨a, ha, hlam, _, hreserve⟩ := dyadicValenceReserve γ ρ hρ
  let ε := a / (8 * D)
  let K := 8 * D / a
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨a, ε, K, ha, hε, hK, ?_⟩
  intro z hz k L hL N hN hm sw hmono hglue W hWeven δ hδ hδsmall hactivity g
  let A := ((L / N) / (2 : ℝ)^k)^2
  let C := P.normalizedTaylorJetCov c0 L N k z
  let pos := taylorJetPosition L N k
  let ω := fun g g' => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (pos g) (pos g'))
  have hA : 0 < A := by dsimp [A]; positivity
  have hline (g : Fin (2 * taylorJetDim N)) :
      (∑' g', 2 * genKernel C g g' * ω g g') ≤ ENNReal.ofReal (D / A) := by
    refine (hrow z hz k hL hN hm g).trans (le_of_eq ?_)
    congr 1
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hk : ((2 : ℝ)^k) ≠ 0 := by positivity
    dsimp [A]
    field_simp [hL.ne', hn, hk]
  have hmass (g : Fin (2 * taylorJetDim N)) :
      (∑' S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S},
        ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr W S.1‖ *
          (7 * ρ / 8 + max 1 γ)^S.1.card) * sw S.1 *
            rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal (δ * A) := by
    refine (ENNReal.tsum_le_tsum fun S => ?_).trans (hactivity g)
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]
    have hres := hreserve S.1
    calc
      _ = (ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr W S.1‖ * sw S.1) *
          (ENNReal.ofReal ((7 * ρ / 8 + max 1 γ) ^ S.1.card) *
            rootedTreeExpWeight (ENNReal.ofReal a) S.1) := by ac_rfl
      _ ≤ _ := by
        simpa only [mul_right_comm, mul_assoc] using
          mul_le_mul' (a := ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr W S.1‖ * sw S.1)
            le_rfl hres
  have htail := siteLogTail_pinned_spatial_le C
    (P.normalizedTaylorJetGram c0 L N k z false) (P.normalizedTaylorJetGram c0 L N k z true)
    (P.normalizedTaylorJetCov_eq_inner c0 hL.ne' N k z)
    (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz false)
    (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz true)
    W hWeven sw ω hmono hglue hlam ha hline hmass 1 g
  have hsmall : 4 * (D * δ / a) ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * D)).mp hδsmall
    rw [← mul_div_assoc, div_le_iff₀ ha]
    linarith
  let Y := basisTsum (monomialBasis (taylorJetDim N))
    (fun r => siteLogCoefficient C W (r + 2))
  let f (V : Finset (Fin (2 * taylorJetDim N))) :=
    ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr Y V‖ * (7 * ρ / 8)^V.card) * sw V
  have heq :
      (∑ V : Finset (Fin (2 * taylorJetDim N)),
        ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).coord V Y‖ *
          (if g ∈ V then (7 * ρ / 8)^V.card else 0)) * sw V) =
      ∑ V ∈ Finset.univ.filter (fun V => g ∈ V), f V := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun V _ => ?_
    by_cases h : g ∈ V <;> simp [f, h, Module.Basis.coord_apply]
  have hbound := ofReal_tail_majorant_le A D δ a hA hD hδ ha hsmall
  have htail' := htail.trans (by simpa only [pow_one] using hbound)
  change (∑' V : {V : Finset (Fin (2 * taylorJetDim N)) // g ∈ V}, f V.1) ≤
    ENNReal.ofReal (K * δ^2 * A)
  rw [tsum_fintype]
  rw [← Finset.sum_subtype (p := fun V : Finset (Fin (2 * taylorJetDim N)) => g ∈ V)
    (Finset.univ.filter (fun V => g ∈ V)) (by simp) f, ← heq]
  have he : A * (8 * D / a) * δ^2 = K * δ^2 * A := by dsimp [K]; ring
  simpa only [Y, Nat.add_assoc, Nat.reduceAdd, he] using htail'

/-- The connected series starting at order two has uniform quadratic
activity on the full derivative carrier under a small rooted input. -/
theorem taylorJetNonlinearActivity_le_of_rootedBound (hc : 0 < c0) :
    ∃ κ ρ a ε K : ℝ, 0 < κ ∧ 1 ≤ ρ ∧ 0 < a ∧ 0 < ε ∧ 0 < K ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi / c0) → ∀ W : Algebra (taylorJetDim N),
        (∀ S, (monomialBasis (taylorJetDim N)).repr W S ≠ 0 → Even S.card) →
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε → TaylorJetRootedBound L N k κ ρ W δ →
        TaylorJetRootedBound L N k κ (7 * ρ / 8)
          (basisTsum (monomialBasis (taylorJetDim N))
            (fun r => siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z) W (r + 2)))
          (K * δ^2) := by
  classical
  obtain ⟨κ, ρ, hκ, hρ, h⟩ := P.taylorJetNonlinearActivity_le_of_weightedRootedBound c0 hc
  obtain ⟨a, ε, K, ha, hε, hK, hb⟩ := h ρ le_rfl
  refine ⟨κ, ρ, a, ε, K, hκ, hρ, ha, hε, hK, ?_⟩
  intro z hz k L hL N hN hm W hWeven δ hδ hδsmall hactivity
  let pos := taylorJetPosition L N k
  let sw := fun S : Finset (Fin (2 * taylorJetDim N)) =>
    ENNReal.ofReal (referenceUV_steinerWeight κ (S.image pos))
  let ω := fun g g' => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (pos g) (pos g'))
  have hmono (V S : Finset (Fin (2 * taylorJetDim N))) (hV : V.Nonempty) (hVS : V ⊆ S) :
      sw V ≤ sw S :=
    ENNReal.ofReal_le_ofReal (referenceUV_steinerWeight_mono κ hκ.le
      (Finset.Nonempty.image (Finset.Nonempty.mono hVS hV) pos) (Finset.image_subset_image hVS))
  have hglue (r : ℕ) (τ : Fin (r + 1) → Finset (Fin (2 * taylorJetDim N)))
      (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2 * taylorJetDim N))
      (hx : ∀ j, x j ∈ τ (firstTreeLabelledParent T j))
      (hy : ∀ j, y j ∈ τ j.succ) :
      sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) * ∏ j, ω (x j) (y j) := by
    have h := labelledTree_steinerWeight_le κ hκ.le T (fun i => (τ i).image pos)
      (fun j => pos (x j)) (fun j => pos (y j))
      (fun j => Finset.mem_image_of_mem pos (hx j)) (fun j => Finset.mem_image_of_mem pos (hy j))
    dsimp only [sw, ω]
    rw [Finset.biUnion_image]
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => by
      unfold referenceUV_steinerWeight; positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerWeight; positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerEdgeWeight; positivity)]
  exact hb z hz k hL hN hm sw hmono hglue W hWeven δ hδ hδsmall hactivity

/-- Diameter norm for a single monomial in current scale units. -/
@[expose] noncomputable def taylorJetDiameterWeight (L : ℝ) (N k : ℕ) (κ : ℝ)
    (S : Finset (Fin (2 * taylorJetDim N))) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (κ * Real.sqrt (Metric.diam
    (↑(S.image (taylorJetPosition L N k)) :
      Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))))

/-- Uniform quadratic connected-tail bound in the diameter norm used by
the Taylor subtraction. Its spatial rate can be made smaller to match
the available reserve of the sampling cutoff. -/
theorem taylorJetNonlinearDiameterActivity_le_of_rootedBound (hc : 0 < c0) :
    ∃ κmax ρmin : ℝ, 0 < κmax ∧ 1 ≤ ρmin ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ ≥ ρmin, ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi / c0) → ∀ W : Algebra (taylorJetDim N),
        (∀ S, (monomialBasis (taylorJetDim N)).repr W S ≠ 0 → Even S.card) →
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε →
        TaylorJetWeightedRootedBound L N k ρ (taylorJetDiameterWeight L N k κ) W δ →
        TaylorJetWeightedRootedBound L N k (7 * ρ / 8) (taylorJetDiameterWeight L N k κ)
          (basisTsum (monomialBasis (taylorJetDim N))
            (fun r => siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z) W (r + 2)))
          (K * δ^2) := by
  classical
  obtain ⟨κ₀, ρmin, hκ₀, hρmin, h⟩ := P.taylorJetNonlinearActivity_le_of_weightedRootedBound c0 hc
  refine ⟨2 * κ₀, ρmin, by positivity, hρmin, ?_⟩
  intro κ hκ ρ hρ
  obtain ⟨a, ε, K, ha, hε, hK, hb⟩ := h ρ hρ
  refine ⟨ε, K, hε, hK, ?_⟩
  intro z hz k L hL N hN hm W hWeven δ hδ hδsmall hδW
  apply hb z hz k hL hN hm (taylorJetDiameterWeight L N k κ) _ _ W hWeven δ hδ hδsmall hδW
  · intro V S _ hVS
    unfold taylorJetDiameterWeight
    have hsub := Metric.diam_mono (Finset.coe_subset.mpr (Finset.image_subset_image hVS))
      (S.image (taylorJetPosition L N k)).finite_toSet.isBounded
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) hκ.1.le))
  · intro r τ T x y hx hy
    let pos := taylorJetPosition L N k
    have hh := labelledTree_diameterWeight_le κ 1 hκ.1.le zero_le_one T
      (fun i => (τ i).image pos) (pos ∘ x) (pos ∘ y)
      (fun i => Finset.mem_image_of_mem pos (hx i))
      (fun i => Finset.mem_image_of_mem pos (hy i))
    simp only [one_mul, Function.comp_apply] at hh
    unfold taylorJetDiameterWeight
    rw [Finset.biUnion_image]
    refine (ENNReal.ofReal_le_ofReal hh).trans ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    refine mul_le_mul' le_rfl (Finset.prod_le_prod' fun j _ => ?_)
    apply ENNReal.ofReal_le_ofReal
    unfold referenceUV_steinerEdgeWeight
    calc
      _ ≤ Real.exp (2 * κ₀ * Real.sqrt (dist (pos (x j)) (pos (y j)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ.2 (Real.sqrt_nonneg _))
      _ ≤ _ :=
        le_mul_of_one_le_left (Real.exp_nonneg _)
          (one_le_pow₀ (by linarith [dist_nonneg (x := pos (x j)) (y := pos (y j))]))

end TiltedIsing.Impl.Reference.GMT20Parameters
