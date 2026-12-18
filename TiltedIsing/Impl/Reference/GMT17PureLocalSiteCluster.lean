-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesAllChoices
public import TiltedIsing.Impl.RG.FirstTreesSupportSeries
import TiltedIsing.Impl.RG.FiniteTorusPrescribedEvenBridge
import Mathlib.Tactic

/-!
# The one-step cluster bound for a general even input (construction lemma)

The setting is abstract: a site algebra `Algebra d` (black generators `g < d`, white
generators `d + s`), a covariance `C` on the `d` sites with a Gram representation
`C s s' = ⟪u s, v s'⟫`, and an input `W ∈ Algebra d`. The step substitutes `φ ↦ ξ + φ`
(`diagSub`) and integrates `ξ` with covariance `C`; its logarithmic coefficients are the joint
cumulants `κ_{r+1}(W) = E^T_C(W(ξ+φ); …; W(ξ+φ))` divided by `(r+1)!` (GMT17 (6.52),
arXiv:1406.7710; `stepLogCoefficient_eq_cumulant`).

The proof is the source's tree bound (GMT17 §6.1; GMT20 §6.4.1, arXiv:1904.07526; the
Battle–Brydges–Federbush tree formula with the Gram–Hadamard bound, as in BM04 §2,
arXiv:cond-mat/0303319): the project's `RG.firstTreeAllChoices_weighted_support_bound` for one
tuple of monomials, the multilinear expansion over tuples, and the rooted support-series bound
`RG.firstTreeLabelledSupportOrder_bound`. The tree-bound positions are the GENERATORS, so the
vertex supports are the monomials themselves and the tree-line kernel is the symmetrized covariance
`genKernel C g g' = |C(s,s')| + |C(s',s)|` of their sites.

## Statement (all helpers; no source statement is claimed here)

* `sum_coord_cumulant_tuple_le` (PROVEN): for even monomials `U₀, …, U_r`,
 `Σ_V |coord_V κ(U)| ≤ (1 + max 1 γ)^{Σ|U_i|} · Σ_trees Π_lines Σ_{g∈U_parent, g'∈U_child} 2 genKernel`.
* `sum_coord_cumulant_tuple_pinned_le` (PROVEN): the same with the output weight
 `[g ∈ V] Λ λ^{|V|-1}` (`1 ≤ λ ≤ Λ`) at the per-occurrence cost `Λ + max 1 γ` (occurrences of `g`)
 or `λ + max 1 γ` (all others).
* `coord_cumulant_eq_zero_of_not_mem` (PROVEN): an output monomial containing a generator that
 occurs in no input monomial has coefficient `0` (from the pinned bound with `Λ → ∞`).
* `cumulant_diagSub_eq_sum` (PROVEN): multilinear expansion of `κ_{r+1}(W)` over tuples.
* `sum_coord_cumulant_le` (PROVEN; premises: Gram representation with `‖u‖, ‖v‖ ≤ γ`, `W` even
 with zero scalar part, row bound `∀ g, Σ_{g'} 2 genKernel C g g' ≤ G`, rooted activity
 `∀ g, Σ_{S ∋ g} |W_S| (1 + max 1 γ)^{|S|} e^{a|S|} ≤ δ`, `a > 0`):
 `Σ_V |coord_V κ_{r+1}(W)| ≤ 2d · r! · δ (4Gδ/a)^r`.
* `pinned_coord_cumulant_le` (PROVEN; same premises with weight `λ + max 1 γ`, `1 ≤ λ`, no premise
 on the scalar part): for every generator `g`,
 `Σ_{V ∋ g} |coord_V κ_{r+1}(W)| λ^{|V|} ≤ (r+1)! · δ (4Gδ/a)^r`.
 The output therefore has rooted activity bounded uniformly in the number of sites: the bound
 depends only on `G`, `δ`, `a`, `λ`, `γ`, never on `d`.
* `cumulant_tuple_comp_perm` (PROVEN): the joint cumulant of even substituted monomials is
 invariant under permutations (proof reproduced from `RG.referenceUV_gaussianCovarianceJointCumulant_equiv`).

Constants: every bound is explicit; no constant depends on `d` except the prefactor `2d` of the
unpinned total `sum_coord_cumulant_le`.
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {d : ℕ}

/-- Occurrence family of a tuple of monomials. -/
noncomputable def tupleFamily {r : ℕ} (U : Fin (r + 1) → Finset (Fin (2 * d))) :
    GaussianOccurrenceFamily (Fin (r + 1)) (∑ i, (U i).card) where
  words i := List.ofFn fun ℓ : Fin (U i).card => finSigmaFinEquiv ⟨i, ℓ⟩
  owner o := (finSigmaFinEquiv.symm o).1
  support i a ha := by
    obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp ha
    simp
  partition := by
    have hnd : (((Finset.univ : Finset (Fin (r + 1))).sort (· ≤ ·)).map
        fun i => List.ofFn fun ℓ : Fin (U i).card => finSigmaFinEquiv ⟨i, ℓ⟩).flatten.Nodup := by
      refine List.nodup_flatten.mpr ⟨fun l hl => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
        refine List.nodup_ofFn.mpr fun ℓ ℓ' h => ?_
        have := finSigmaFinEquiv.injective h
        simpa using this
      · refine List.pairwise_map.mpr ((Finset.sort_nodup _ _).imp fun {i j} hne => ?_)
        intro a ha hb
        obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp ha
        obtain ⟨ℓ', h⟩ := List.mem_ofFn.mp hb
        have := congrArg Sigma.fst (finSigmaFinEquiv.injective h)
        exact hne this.symm
    rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)]
    intro x
    simp only [List.mem_finRange, iff_true, List.mem_flatten, List.mem_map, Finset.mem_sort,
      Finset.mem_univ, true_and]
    refine ⟨_, ⟨(finSigmaFinEquiv.symm x).1, rfl⟩, List.mem_ofFn.mpr ⟨(finSigmaFinEquiv.symm x).2, ?_⟩⟩
    simp

/-- The generator at position `ℓ` of the monomial `U i`. -/
noncomputable def sigmaGen {r : ℕ} (U : Fin (r + 1) → Finset (Fin (2 * d)))
    (p : (i : Fin (r + 1)) × Fin (U i).card) : Fin (2 * d) :=
  (U p.1).orderEmbOfFin rfl p.2

/-- The generator carried by an occurrence. -/
noncomputable def tupleGen {r : ℕ} (U : Fin (r + 1) → Finset (Fin (2 * d)))
    (o : Fin (∑ i, (U i).card)) : Fin (2 * d) :=
  sigmaGen U (finSigmaFinEquiv.symm o)

theorem tupleGen_finSigma {r : ℕ} (U : Fin (r + 1) → Finset (Fin (2 * d))) (i : Fin (r + 1))
    (ℓ : Fin (U i).card) :
    tupleGen U (finSigmaFinEquiv (n := fun i => (U i).card) ⟨i, ℓ⟩) =
      (U i).orderEmbOfFin rfl ℓ := by
  unfold tupleGen
  rw [Equiv.symm_apply_apply]
  rfl

theorem tupleFamily_owner {r : ℕ} (U : Fin (r + 1) → Finset (Fin (2 * d))) (o) :
    (tupleFamily U).owner o = (finSigmaFinEquiv.symm o).1 := rfl

/-- The diagonal substitution `φ ↦ ξ + φ`. -/
noncomputable def diagSub (d : ℕ) : Algebra d →ₐ[ℂ] GaussianExternalAlgebra d d :=
  ExteriorAlgebra.map (LinearMap.prod LinearMap.id LinearMap.id)

theorem monomialBasis_eq_ιMulti (T : Finset (Fin (2 * d))) :
    monomialBasis d T = ExteriorAlgebra.ιMulti ℂ T.card
      (fun k => (Pi.single (T.orderEmbOfFin rfl k) 1 : GeneratorSpace d)) := by
  change (Pi.basisFun ℂ (Fin (2 * d))).ExteriorAlgebra T = _
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2 * d))) rfl,
    ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  change ExteriorAlgebra.ιMulti ℂ T.card (Pi.basisFun ℂ (Fin (2 * d)) ∘ T.orderEmbOfFin rfl) = _
  congr 1
  funext k
  simp only [Function.comp_apply, Pi.basisFun_apply]

/-- The occurrence vectors `ξ_g + φ_g`. -/
noncomputable def tupleVec {r : ℕ} (U : Fin (r + 1) → Finset (Fin (2 * d)))
    (o : Fin (∑ i, (U i).card)) : GeneratorSpace d × GeneratorSpace d :=
  (Pi.single (tupleGen U o) 1, Pi.single (tupleGen U o) 1)

theorem tupleFamily_insertion {r : ℕ} (U : Fin (r + 1) → Finset (Fin (2 * d))) (i : Fin (r + 1)) :
    (tupleFamily U).insertion (tupleVec U) i = diagSub d (monomialBasis d (U i)) := by
  rw [monomialBasis_eq_ιMulti, diagSub, ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.ιMulti_apply]
  simp only [GaussianOccurrenceFamily.insertion, tupleFamily, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.mpr (funext fun ℓ => ?_)
  simp only [Function.comp_apply, tupleVec, tupleGen_finSigma, LinearMap.prod_apply]
  rfl


theorem tupleFamily_insertion_fun {r : ℕ} (U : Fin (r + 1) → Finset (Fin (2 * d))) :
    (tupleFamily U).insertion (tupleVec U) = fun i => diagSub d (monomialBasis d (U i)) :=
  funext (tupleFamily_insertion U)

/-! ### Generators, sites and colours -/

/-- The site of a generator: black generators are `g < d`, white ones `d + s`. -/
def genSite (g : Fin (2 * d)) : Fin d :=
  if h : g.val < d then ⟨g.val, h⟩ else ⟨g.val - d, by have := g.isLt; omega⟩

/-- `true` for the black generators. -/
def genBlack (g : Fin (2 * d)) : Bool := decide (g.val < d)

theorem fastVector_eq (g : Fin (2 * d)) :
    (if genBlack g then blackVector (genSite g) else whiteVector (genSite g) :
      GeneratorSpace d) = Pi.single g 1 := by
  by_cases h : g.val < d
  · have hb : genBlack g = true := by simp [genBlack, h]
    simp only [hb, ↓reduceIte, blackVector]
    congr 1
    ext
    simp [genSite, h]
  · have hb : genBlack g = false := by simp [genBlack, h]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, whiteVector]
    congr 1
    ext
    simp only [genSite, h, dite_false]
    omega

/-- The symmetrized covariance kernel on generators. -/
noncomputable def genKernel (C : Matrix (Fin d) (Fin d) ℂ) (g g' : Fin (2 * d)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖C (genSite g) (genSite g')‖ + ‖C (genSite g') (genSite g)‖)

theorem tupleOcc_ext {r : ℕ} (U : Fin (r + 1) → Finset (Fin (2 * d)))
    {j j' : Fin (∑ i, (U i).card)}
    (h : ((tupleFamily U).owner j, tupleGen U j) = ((tupleFamily U).owner j', tupleGen U j')) :
    j = j' := by
  obtain ⟨⟨i, ℓ⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => (U i).card)).surjective j
  obtain ⟨⟨i', ℓ'⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => (U i).card)).surjective j'
  simp only [tupleFamily_owner, Equiv.symm_apply_apply, tupleGen_finSigma, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [((U i).orderEmbOfFin rfl).injective h2]


/-! ### The tree bound for one tuple of monomials -/

/-- **BBF/Gram bound for one tuple of monomials** (PROVEN). -/
theorem sum_coord_cumulant_tuple_le {r : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (U : Fin (r + 1) → Finset (Fin (2 * d))) (heven : ∀ i, Even (U i).card) :
    ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal ‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i))))‖ ≤
    ENNReal.ofReal ((1 + max 1 γ) ^ (∑ i, (U i).card)) *
      ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g')
          (U (firstTreeLabelledParent T j)) (U j.succ) := by
  have hmain := firstTreeAllChoices_weighted_support_bound (C := C)
    (family := tupleFamily U) (colour := fun o => genBlack (tupleGen U o))
    (b := fun o => genSite (tupleGen U o)) (w := fun o => genSite (tupleGen U o))
    (e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace d))
    (u := fun o => u (genSite (tupleGen U o))) (v := fun o => v (genSite (tupleGen U o)))
    (heven := fun i => by simp only [tupleFamily, List.length_ofFn]; exact heven i)
    (hgram := fun i j _ _ => hgram _ _)
    (position := tupleGen U) (support := U) (k := genKernel C)
    (hsymm := fun g g' => by unfold genKernel; rw [add_comm])
    (hb := fun j _ j' _ h => tupleOcc_ext U h) (hw := fun j _ j' _ h => tupleOcc_ext U h)
    (hpos := fun j => Finset.orderEmbOfFin_mem _ _ _)
    (hC := fun i j _ _ => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _)))
    (weight := fun _ => 1) (hweight := fun _ => zero_le_one)
    (leg := fun _ _ => 1) (external := fun _ => 1) (he := fun _ => zero_le_one)
    (hcover := fun _ _ _ => by simp)
    (hleg := fun j => by
      rw [Finset.sum_eq_single (tupleGen U j) (fun x _ hx => by simp [hx])
        (by simp)]
      simp)
    (hlegnonneg := fun j => Finset.sum_nonneg fun _ _ => by positivity)
  have hvec : firstTreeOriginalFastVectors (d := d) (fun o => genBlack (tupleGen U o))
      (fun o => genSite (tupleGen U o)) (fun o => genSite (tupleGen U o)) +
        (fun j => ((0 : GeneratorSpace d), (Pi.single (tupleGen U j) 1 : GeneratorSpace d))) =
      tupleVec U := by
    funext o
    simp only [Pi.add_apply, firstTreeOriginalFastVectors, tupleVec, Prod.mk_add_mk, add_zero,
      zero_add, fastVector_eq]
  rw [hvec] at hmain
  rw [tupleFamily_insertion_fun] at hmain
  simp only [mul_one] at hmain
  refine hmain.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  calc _ ≤ ∏ _o : Fin (∑ i, (U i).card), (1 + max 1 γ) := by
        refine Finset.prod_le_prod₀ (fun o _ => ?_) (fun o _ => ?_)
        · split_ifs <;> positivity
        · split_ifs
          · exact add_le_add_right (max_le_max le_rfl (hu _)) _
          · exact add_le_add_right (max_le_max le_rfl (hv _)) _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Multilinear expansion -/

/-- The joint cumulant of `r + 1` copies of the substituted `W`, expanded over monomials. -/
theorem cumulant_diagSub_eq_sum (C : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) (W : Algebra d) :
    gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W) =
      ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)),
        (∏ i, (monomialBasis d).repr W (τ i)) •
          gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (τ i))) := by
  let M := (gaussianJointCumulantVertexMultilinear (V := Fin (r + 1)) (n := d + d) (d := d)
    (Dimers.windowGaussianKernel C.transpose)
    (Dimers.windowGaussianKernel_det_ne_zero C.transpose)).compLinearMap
      (fun _ => (gaussianOccurrenceLift (n := d) (d := d)).toLinearMap)
  have hM (X : Fin (r + 1) → GaussianExternalAlgebra d d) :
      gaussianCovarianceJointCumulant C X = M X := by
    simp only [M, MultilinearMap.compLinearMap_apply, gaussianJointCumulantVertexMultilinear_apply,
      gaussianCovarianceJointCumulant, AlgHom.toLinearMap_apply]
  have hW : diagSub d W =
      ∑ U, (monomialBasis d).repr W U • diagSub d (monomialBasis d U) := by
    conv_lhs => rw [← (monomialBasis d).sum_repr W]
    rw [map_sum]
    simp only [map_smul]
  rw [hM, hW, M.map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [M.map_smul_univ, hM]


/-! ### Summation over all tuples of monomials -/

/-- Rooted tree sum over all tuples of supports (the support series bound). -/
theorem rootSum_le {r : ℕ} (k : Fin (2 * d) → Fin (2 * d) → ℝ≥0∞)
    (b : Finset (Fin (2 * d)) → ℝ≥0∞) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', k g g') ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * d)) // g ∈ S},
      b S.1 * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ) (g : Fin (2 * d)) :
    ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)), (if g ∈ τ 0 then ∏ i, b (τ i) else 0) *
      ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge k (τ (firstTreeLabelledParent T j)) (τ j.succ) ≤
    (r.factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) := by
  have h := firstTreeLabelledSupportOrder_bound r b k a ha G δ hrow hδ g
  rw [ENNReal.div_le_iff (by simp [Nat.factorial_ne_zero]) (by simp)] at h
  simp only [tsum_fintype] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (mul_comm _ _)))
  simp only [Finset.mul_sum, firstTreeParentSupportTerm]
  rw [Finset.sum_comm]
  convert rfl


/-- **One-step cluster bound for a general even input** (PROVEN): the joint cumulant of `r + 1`
copies of the substituted `W` has absolute coordinate sum at most
`2d · r! · δ (4 G δ / a)^r`, where `G` bounds the row sums of the tree-line kernel and `δ` the
rooted activity of `W` with per-generator weight `(1 + max 1 γ) e^{a}`. -/
theorem sum_coord_cumulant_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra d)
    (hW0 : (monomialBasis d).repr W ∅ = 0)
    (hWeven : ∀ U, (monomialBasis d).repr W U ≠ 0 → Even U.card)
    {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g') ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * d)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis d).repr W S.1‖ * (1 + max 1 γ) ^ S.1.card) *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ) (r : ℕ) :
    ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal ‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖ ≤
      (2 * d : ℕ) * ((r.factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r)) := by
  classical
  set w := (monomialBasis d).repr W with hw_def
  set b : Finset (Fin (2 * d)) → ℝ≥0∞ := fun S =>
    ENNReal.ofReal (‖w S‖ * (1 + max 1 γ) ^ S.card) with hb_def
  set k : Fin (2 * d) → Fin (2 * d) → ℝ≥0∞ := fun g g' => 2 * genKernel C g g' with hk_def
  set κ : (Fin (r + 1) → Finset (Fin (2 * d))) → Algebra d := fun τ =>
    gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (τ i))) with hκ_def
  set trees : (Fin (r + 1) → Finset (Fin (2 * d))) → ℝ≥0∞ := fun τ =>
    ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge k (τ (firstTreeLabelledParent T j)) (τ j.succ)
    with htrees_def
  have hstep : ∀ τ : Fin (r + 1) → Finset (Fin (2 * d)),
      ∑ V : Finset (Fin (2 * d)),
        ENNReal.ofReal (‖∏ i, w (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖) ≤
      (∏ i, b (τ i)) * trees τ := by
    intro τ
    by_cases hz : ∃ i, w (τ i) = 0
    · obtain ⟨i, hi⟩ := hz
      have h0 : ∏ i, w (τ i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [h0]
    · push Not at hz
      have h1 := sum_coord_cumulant_tuple_le C u v hgram hu hv τ (fun i => hWeven _ (hz i))
      simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
      rw [← Finset.mul_sum]
      calc _ ≤ ENNReal.ofReal ‖∏ i, w (τ i)‖ *
            (ENNReal.ofReal ((1 + max 1 γ) ^ (∑ i, (τ i).card)) * trees τ) :=
            mul_le_mul' le_rfl h1
        _ = (∏ i, b (τ i)) * trees τ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), hb_def]
          congr 1
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
          congr 1
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, norm_prod]
  have hroot : ∀ g : Fin (2 * d),
      ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)),
        (if g ∈ τ 0 then ∏ i, b (τ i) else 0) * trees τ ≤
      (r.factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) :=
    fun g => rootSum_le k b ha hrow hδ g
  rw [cumulant_diagSub_eq_sum]
  calc _ ≤ ∑ V : Finset (Fin (2 * d)), ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)),
        ENNReal.ofReal (‖∏ i, w (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖) := by
        refine Finset.sum_le_sum fun V _ => ?_
        rw [map_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans (le_of_eq ?_))
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [map_smul, smul_eq_mul, norm_mul]
    _ = ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)), ∑ V : Finset (Fin (2 * d)),
        ENNReal.ofReal (‖∏ i, w (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖) := Finset.sum_comm
    _ ≤ ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)), (∏ i, b (τ i)) * trees τ :=
        Finset.sum_le_sum fun τ _ => hstep τ
    _ ≤ ∑ g : Fin (2 * d), ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)),
        (if g ∈ τ 0 then ∏ i, b (τ i) else 0) * trees τ := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h0 : τ 0 = ∅
        · have hb0 : b (τ 0) = 0 := by
            simp only [hb_def, h0, hW0, norm_zero, zero_mul, ENNReal.ofReal_zero]
          rw [Finset.prod_eq_zero (Finset.mem_univ 0) hb0, zero_mul]
          positivity
        · obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          calc (∏ i, b (τ i)) * trees τ =
                (if g ∈ τ 0 then ∏ i, b (τ i) else 0) * trees τ := by simp only [hg, ↓reduceIte]
            _ ≤ _ := Finset.single_le_sum
                (f := fun g' => (if g' ∈ τ 0 then ∏ i, b (τ i) else 0) * trees τ)
                (fun _ _ => by positivity) (Finset.mem_univ g)
    _ ≤ ∑ _g : Fin (2 * d),
        (r.factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) :=
        Finset.sum_le_sum fun g _ => hroot g
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


/-! ### Pinned outputs -/

/-- A product of factors `≥ λ ≥ 1`, one of which equals `Λ` at every slot hitting `g`. -/
theorem pinWeight_le_prod {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α) (g : α)
    {lam Lam : ℝ} (hlam : 1 ≤ lam) (hLam : lam ≤ Lam) :
    (if g ∈ Finset.univ.image f then Lam * lam ^ ((Finset.univ.image f).card - 1) else 0) ≤
      ∏ i, (if f i = g then Lam else lam) := by
  have hpos : ∀ i, lam ≤ (if f i = g then Lam else lam) := fun i => by split_ifs <;> linarith
  split_ifs with hg
  · obtain ⟨i0, -, hi0⟩ := Finset.mem_image.mp hg
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    simp only [hi0, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc lam ^ ((Finset.univ.image f).card - 1) ≤ lam ^ ((Finset.univ.erase i0).card) := by
          refine pow_le_pow_right₀ hlam ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := f)
          rw [Finset.card_univ, Fintype.card_fin] at this
          omega
      _ = ∏ _i ∈ Finset.univ.erase i0, lam := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => by linarith) fun i _ => hpos i
  · exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

/-- **Pinned BBF/Gram bound for one tuple** (PROVEN): output monomials containing `g` weighted by
`Λ λ^{|V|-1}`, at the per-occurrence cost `Λ + max 1 γ` (occurrences of `g`) or `λ + max 1 γ`. -/
theorem sum_coord_cumulant_tuple_pinned_le {r : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (U : Fin (r + 1) → Finset (Fin (2 * d))) (heven : ∀ i, Even (U i).card) (g : Fin (2 * d))
    {lam Lam : ℝ} (hlam : 1 ≤ lam) (hLam : lam ≤ Lam) :
    ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal (‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i))))‖ *
        (if g ∈ V then Lam * lam ^ (V.card - 1) else 0)) ≤
    ENNReal.ofReal (∏ o, ((if tupleGen U o = g then Lam else lam) + max 1 γ)) *
      ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g')
          (U (firstTreeLabelledParent T j)) (U j.succ) := by
  have hmain := firstTreeAllChoices_weighted_support_bound (C := C)
    (family := tupleFamily U) (colour := fun o => genBlack (tupleGen U o))
    (b := fun o => genSite (tupleGen U o)) (w := fun o => genSite (tupleGen U o))
    (e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace d))
    (u := fun o => u (genSite (tupleGen U o))) (v := fun o => v (genSite (tupleGen U o)))
    (heven := fun i => by simp only [tupleFamily, List.length_ofFn]; exact heven i)
    (hgram := fun i j _ _ => hgram _ _)
    (position := tupleGen U) (support := U) (k := genKernel C)
    (hsymm := fun g g' => by unfold genKernel; rw [add_comm])
    (hb := fun j _ j' _ h => tupleOcc_ext U h) (hw := fun j _ j' _ h => tupleOcc_ext U h)
    (hpos := fun j => Finset.orderEmbOfFin_mem _ _ _)
    (hC := fun i j _ _ => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _)))
    (weight := fun V => if g ∈ V then Lam * lam ^ (V.card - 1) else 0)
    (hweight := fun V => by
      have : 0 ≤ Lam := by linarith
      have : 0 ≤ lam := by linarith
      split_ifs <;> positivity)
    (leg := fun _ x => if x = g then Lam else lam)
    (external := fun o => if tupleGen U o = g then Lam else lam)
    (he := fun _ => by split_ifs <;> linarith)
    (hcover := fun _ _ f => pinWeight_le_prod f g hlam hLam)
    (hleg := fun j => by
      rw [Finset.sum_eq_single (tupleGen U j) (fun x _ hx => by simp [hx]) (by simp)]
      simp)
    (hlegnonneg := fun j => Finset.sum_nonneg fun _ _ => by
      apply mul_nonneg (norm_nonneg _); split_ifs <;> linarith)
  have hvec : firstTreeOriginalFastVectors (d := d) (fun o => genBlack (tupleGen U o))
      (fun o => genSite (tupleGen U o)) (fun o => genSite (tupleGen U o)) +
        (fun j => ((0 : GeneratorSpace d), (Pi.single (tupleGen U j) 1 : GeneratorSpace d))) =
      tupleVec U := by
    funext o
    simp only [Pi.add_apply, firstTreeOriginalFastVectors, tupleVec, Prod.mk_add_mk, add_zero,
      zero_add, fastVector_eq]
  rw [hvec, tupleFamily_insertion_fun] at hmain
  refine hmain.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  refine Finset.prod_le_prod₀ (fun o _ => ?_) (fun o _ => ?_)
  · have h1 : 0 ≤ (if tupleGen U o = g then Lam else lam) := by split_ifs <;> linarith
    refine add_nonneg h1 ?_
    split_ifs <;> positivity
  · refine add_le_add_right ?_ _
    split_ifs
    exacts [max_le_max le_rfl (hu _), max_le_max le_rfl (hv _)]

theorem tupleGen_mem {r : ℕ} (U : Fin (r + 1) → Finset (Fin (2 * d))) (o : Fin (∑ i, (U i).card)) :
    tupleGen U o ∈ U ((tupleFamily U).owner o) :=
  Finset.orderEmbOfFin_mem _ _ _

/-- The tree sum is finite. -/
theorem treeSum_ne_top {r : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (U : Fin (r + 1) → Finset (Fin (2 * d))) :
    (∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g')
          (U (firstTreeLabelledParent T j)) (U j.succ)) ≠ ⊤ := by
  refine ENNReal.sum_ne_top.mpr fun T _ => ENNReal.prod_ne_top fun j _ => ?_
  unfold firstTreeSupportEdge
  refine ENNReal.sum_ne_top.mpr fun x _ => ENNReal.sum_ne_top.mpr fun y _ => ?_
  exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top

/-- **Support of a cumulant** (PROVEN): no output monomial of the joint cumulant of the substituted
monomials contains a generator that occurs in none of them. -/
theorem coord_cumulant_eq_zero_of_not_mem {r : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (U : Fin (r + 1) → Finset (Fin (2 * d))) (heven : ∀ i, Even (U i).card) {g : Fin (2 * d)}
    (hg : ∀ i, g ∉ U i) {V : Finset (Fin (2 * d))} (hV : g ∈ V) :
    (monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i)))) = 0 := by
  set K := ENNReal.ofReal (∏ o : Fin (∑ i, (U i).card), ((1 : ℝ) + max 1 γ)) *
      ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g')
          (U (firstTreeLabelledParent T j)) (U j.succ)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (treeSum_ne_top C U)
  have hocc : ∀ o, tupleGen U o ≠ g := fun o h => hg _ (h ▸ tupleGen_mem U o)
  have hbound : ∀ Lam : ℝ, 1 ≤ Lam → ENNReal.ofReal (‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i))))‖ * Lam) ≤
      K := by
    intro Lam hLam
    have h := sum_coord_cumulant_tuple_pinned_le C u v hgram hu hv U heven g le_rfl hLam
    simp only [hocc, ↓reduceIte] at h
    refine le_trans ?_ h
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_univ V))
    simp only [hV, ↓reduceIte]
    congr 1
    rw [one_pow, mul_one]
  by_contra hne
  have hc : 0 < ‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i))))‖ :=
    norm_pos_iff.mpr hne
  set c := ‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i))))‖
  have h1 := hbound (max 1 ((K.toReal + 1) / c)) (le_max_left _ _)
  have h2 : K.toReal + 1 ≤ c * max 1 ((K.toReal + 1) / c) := by
    calc K.toReal + 1 = c * ((K.toReal + 1) / c) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
  have h3 : ENNReal.ofReal (K.toReal + 1) ≤ K := (ENNReal.ofReal_le_ofReal h2).trans h1
  have := (ENNReal.ofReal_le_iff_le_toReal hK).mp h3
  linarith


/-! ### Rooted summation, symmetry and the pinned summed bound -/

/-- Relabelling commuting insertions leaves the joint cumulant unchanged. The proof is that of
`RG.referenceUV_gaussianCovarianceJointCumulant_equiv` (`RG/ReferenceUVTorusSourceRelabeling`),
reproduced here to avoid importing the reference-UV chain. -/
theorem cumulant_comp_equiv_of_commute
    {n d : ℕ} {V U : Type*} [Fintype V] [LinearOrder V] [Fintype U] [LinearOrder U]
    (C : Matrix (Fin n) (Fin n) ℂ) (X : U → GaussianExternalAlgebra n d)
    (hX : ∀ i j, Commute (X i) (X j)) (e : V ≃ U) :
    gaussianCovarianceJointCumulant C (X ∘ e) = gaussianCovarianceJointCumulant C X := by
  classical
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment]
  rw [Fintype.card_congr e]
  refine Finset.sum_congr rfl fun s _ => congrArg (fun z : Algebra d => _ • z) ?_
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin s)))
  intro a
  change (if Function.Surjective a then _ else 0) =
    (if Function.Surjective (a ∘ e.symm) then _ else 0)
  have hs : Function.Surjective (a ∘ e.symm) ↔ Function.Surjective a :=
    ⟨fun h => Function.Surjective.of_comp h, fun h => h.comp e.symm.surjective⟩
  by_cases ha : Function.Surjective a
  · rw [ite_eq_left ha, ite_eq_left (hs.mpr ha)]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    apply congrArg (externalCovarianceFunctional C)
    let A := Finset.univ.filter fun i => a i = j
    let B := Finset.univ.filter fun i => a (e.symm i) = j
    change ((A.sort (· ≤ ·)).map (X ∘ e)).prod = ((B.sort (· ≤ ·)).map X).prod
    rw [← List.map_map]
    have hp : ((A.sort (· ≤ ·)).map e).Perm (B.sort (· ≤ ·)) := by
      apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map e.injective)
        (Finset.sort_nodup _ _)).mpr
      intro i
      simp [A, B, List.mem_map, ← e.eq_symm_apply]
    apply (hp.map X).prod_eq'
    apply List.pairwise_iff_get.mpr
    intro i j _
    obtain ⟨a, _, ha⟩ := List.mem_map.mp (List.get_mem (l := List.map X _) i)
    obtain ⟨b, _, hb⟩ := List.mem_map.mp (List.get_mem (l := List.map X _) j)
    rw [← ha, ← hb]
    exact hX a b
  · rw [ite_eq_right ha, ite_eq_right (fun h => ha (hs.mp h))]

theorem diagSub_monomial_commute {U : Finset (Fin (2 * d))} (hU : Even U.card)
    (F : GaussianExternalAlgebra d d) : Commute (diagSub d (monomialBasis d U)) F := by
  rw [monomialBasis_eq_ιMulti U, diagSub, ExteriorAlgebra.map_apply_ιMulti]
  exact completeEvenVertex_commute _ hU _

/-- Permutation symmetry of the joint cumulant of even substituted monomials. -/
theorem cumulant_tuple_comp_perm {r : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (U : Fin (r + 1) → Finset (Fin (2 * d))) (heven : ∀ i, Even (U i).card)
    (e : Equiv.Perm (Fin (r + 1))) :
    gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U (e i)))) =
      gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i))) :=
  cumulant_comp_equiv_of_commute C
    (fun i => diagSub d (monomialBasis d (U i))) (fun i _ => diagSub_monomial_commute (heven i) _) e

/-- **Pinned one-step cluster bound for a general even input** (PROVEN): the output monomials of
the joint cumulant of `r + 1` copies of the substituted `W` that contain a fixed generator `g`,
weighted by `λ^{|V|}`, sum to at most `(r+1)! δ (4 G δ / a)^r`, where `δ` is the rooted activity
of `W` with per-generator weight `(λ + max 1 γ) e^{a}` and `G` bounds the tree-line rows. -/
theorem pinned_coord_cumulant_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra d)
    (hWeven : ∀ U, (monomialBasis d).repr W U ≠ 0 → Even U.card)
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g') ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * d)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis d).repr W S.1‖ * (lam + max 1 γ) ^ S.1.card) *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ) (r : ℕ) (g : Fin (2 * d)) :
    ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal (‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖ *
        (if g ∈ V then lam ^ V.card else 0)) ≤
      ((r + 1).factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) := by
  classical
  set w := (monomialBasis d).repr W with hw_def
  set wt : Finset (Fin (2 * d)) → ℝ := fun V => if g ∈ V then lam ^ V.card else 0 with hwt
  have hwt0 : ∀ V, 0 ≤ wt V := fun V => by
    simp only [hwt]; split_ifs
    · exact pow_nonneg (by linarith) _
    · exact le_rfl
  set b : Finset (Fin (2 * d)) → ℝ≥0∞ := fun S =>
    ENNReal.ofReal (‖w S‖ * (lam + max 1 γ) ^ S.card) with hb_def
  set κ : (Fin (r + 1) → Finset (Fin (2 * d))) → Algebra d := fun τ =>
    gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (τ i))) with hκ_def
  set trees : (Fin (r + 1) → Finset (Fin (2 * d))) → ℝ≥0∞ := fun τ =>
    ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge (fun g g' => 2 * genKernel C g g')
        (τ (firstTreeLabelledParent T j)) (τ j.succ) with htrees_def
  set f : (Fin (r + 1) → Finset (Fin (2 * d))) → ℝ≥0∞ := fun τ =>
    ∑ V : Finset (Fin (2 * d)),
      ENNReal.ofReal (‖∏ i, w (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖ * wt V) with hf_def
  -- the coefficient product vanishes unless every part is even
  have hzero : ∀ τ : Fin (r + 1) → Finset (Fin (2 * d)), ¬ (∀ i, Even (τ i).card) →
      ∏ i, w (τ i) = 0 := by
    intro τ hτ
    push Not at hτ
    obtain ⟨i, hi⟩ := hτ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by_contra fun h => hi (hWeven _ h))
  -- (1) triangle inequality
  have h1 : ∑ V : Finset (Fin (2 * d)), ENNReal.ofReal (‖(monomialBasis d).coord V
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub d W))‖ * wt V) ≤
      ∑ τ, f τ := by
    rw [cumulant_diagSub_eq_sum, hf_def]
    simp only
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun V _ => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by have := hwt0 V; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hwt0 V)
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun τ _ => ?_))
    rw [map_smul, smul_eq_mul, norm_mul]
  -- (2) only tuples meeting `g` contribute
  have h2 : ∀ τ, f τ ≤ ∑ i, (if g ∈ τ i then f τ else 0) := by
    intro τ
    by_cases hg : ∃ i, g ∈ τ i
    · obtain ⟨i, hi⟩ := hg
      calc f τ = (if g ∈ τ i then f τ else 0) := by simp only [hi, ↓reduceIte]
        _ ≤ _ := Finset.single_le_sum (f := fun i => if g ∈ τ i then f τ else 0)
            (fun _ _ => by positivity) (Finset.mem_univ i)
    · push Not at hg
      have hf0 : f τ = 0 := by
        rw [hf_def]
        refine Finset.sum_eq_zero fun V _ => ?_
        by_cases hev : ∀ i, Even (τ i).card
        · by_cases hV : g ∈ V
          · rw [coord_cumulant_eq_zero_of_not_mem C u v hgram hu hv τ hev hg hV]
            simp
          · simp [hwt, hV]
        · simp [hzero τ hev]
      rw [hf0]
      positivity
  -- (3) symmetry: every vertex may be taken as the root
  have h3 : ∀ i, ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)), (if g ∈ τ i then f τ else 0) =
      ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)), (if g ∈ τ 0 then f τ else 0) := by
    intro i
    have hfp : ∀ τ : Fin (r + 1) → Finset (Fin (2 * d)),
        f (τ ∘ Equiv.swap 0 i) = f τ := by
      intro τ
      by_cases hev : ∀ j, Even (τ j).card
      · have hκ : κ (τ ∘ Equiv.swap 0 i) = κ τ :=
          cumulant_tuple_comp_perm C τ hev (Equiv.swap 0 i)
        have hw : ∏ j, w ((τ ∘ Equiv.swap 0 i) j) = ∏ j, w (τ j) :=
          Equiv.prod_comp (Equiv.swap (0 : Fin (r + 1)) i) (fun j => w (τ j))
        simp only [hf_def, hκ, hw]
      · have hev' : ¬ ∀ j, Even ((τ ∘ Equiv.swap 0 i) j).card := fun h =>
          hev fun j => by simpa using h (Equiv.swap 0 i j)
        simp only [hf_def, hzero τ hev, hzero _ hev', norm_zero, zero_mul, ENNReal.ofReal_zero]
    refine Fintype.sum_equiv ((Equiv.swap 0 i).arrowCongr (Equiv.refl _)) _ _ fun τ => ?_
    have he : (Equiv.swap (0 : Fin (r + 1)) i).arrowCongr (Equiv.refl (Finset (Fin (2 * d)))) τ =
        τ ∘ Equiv.swap 0 i := by
      funext j
      simp [Equiv.arrowCongr_apply, Equiv.symm_swap]
    rw [he, hfp]
    simp only [Function.comp_apply, Equiv.swap_apply_left]
  -- (4) the pinned tuple bound at the root
  have h4 : ∀ τ : Fin (r + 1) → Finset (Fin (2 * d)),
      (if g ∈ τ 0 then f τ else 0) ≤ (if g ∈ τ 0 then ∏ i, b (τ i) else 0) * trees τ := by
    intro τ
    by_cases hg0 : g ∈ τ 0
    · simp only [hg0, ↓reduceIte]
      by_cases hev : ∀ j, Even (τ j).card
      · have hp := sum_coord_cumulant_tuple_pinned_le C u v hgram hu hv τ hev g hlam le_rfl
        simp only [ite_self] at hp
        have hwt' : ∀ V, (if g ∈ V then lam * lam ^ (V.card - 1) else 0) = wt V := by
          intro V
          simp only [hwt]
          split_ifs with hV
          · rw [← pow_succ', Nat.sub_add_cancel (Finset.card_pos.mpr ⟨g, hV⟩)]
          · rfl
        simp only [hwt'] at hp
        have hsplit : ∀ V : Finset (Fin (2 * d)),
            ENNReal.ofReal (‖∏ i, w (τ i)‖ * ‖(monomialBasis d).coord V (κ τ)‖ * wt V) =
              ENNReal.ofReal ‖∏ i, w (τ i)‖ *
                ENNReal.ofReal (‖(monomialBasis d).coord V (κ τ)‖ * wt V) := fun V => by
          rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
        rw [hf_def]
        simp only [hsplit]
        rw [← Finset.mul_sum]
        calc _ ≤ ENNReal.ofReal ‖∏ i, w (τ i)‖ *
              (ENNReal.ofReal (∏ _o : Fin (∑ i, (τ i).card), (lam + max 1 γ)) * trees τ) :=
              mul_le_mul' le_rfl hp
          _ = (∏ i, b (τ i)) * trees τ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), hb_def]
            congr 1
            rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
              have : 0 ≤ lam + max 1 γ := by
                have := le_max_left 1 γ; linarith
              positivity)]
            congr 1
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, norm_prod]
      · have : f τ = 0 := by
          rw [hf_def]
          simp [hzero τ hev]
        rw [this]
        positivity
    · simp only [hg0, ↓reduceIte, zero_mul, le_refl]
  calc _ ≤ ∑ τ, f τ := h1
    _ ≤ ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)), ∑ i, (if g ∈ τ i then f τ else 0) :=
        Finset.sum_le_sum fun τ _ => h2 τ
    _ = ∑ i : Fin (r + 1), ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)),
        (if g ∈ τ 0 then f τ else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => h3 i
    _ ≤ ∑ _i : Fin (r + 1), ∑ τ : Fin (r + 1) → Finset (Fin (2 * d)),
        (if g ∈ τ 0 then ∏ i, b (τ i) else 0) * trees τ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ => h4 τ
    _ ≤ ∑ _i : Fin (r + 1), (r.factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) :=
        Finset.sum_le_sum fun i _ => rootSum_le _ b ha hrow hδ g
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        norm_cast

end TiltedIsing.Impl.Reference.SiteCluster
