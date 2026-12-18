-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedSummand
public import TiltedIsing.Impl.RG.TorusFirstStepImageGramBudget
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Rows
public import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Tactic

/-! # Weights of marked images: the cycle inequality

Geometric input of the finite-size comparison of `lem:finite-size-source-kernels`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The source lifts the contraction tree from a fixed root; if the
total length of the lifted tree is at least `λ_N/4` the reserved spatial weights of the
tree lines pay `e^{-c√(N s)}`, otherwise every nonprincipal image of a residual line has
length at least `3λ_N/4`. We use the following form of this dichotomy, which needs no
case split. For input lifts `Z`, a residual line from patch `v` to patch `u` and a
NONZERO period `γ`, the cycle formed by the residual image and the tree path from `u`
to `v` closes with the period `γ`, so the systole `λ_N` gives
`√λ_N ≤ √|R(Z u − Z v) + γ| + Σ_l 2 √|γ_l|`, where `γ_l` are the tree-line images
(`torusFirstStep_markedWeight_le`). Hence `rate ≤ Wl · wgt` with the line weight
`Wl = Π_l e^{2c√|γ_l|}` and the residual weight `wgt = e^{c√|R(Z u − Z v) + γ|}`
whenever `rate ≤ e^{c√λ_N}`. The residual weight is the spatial weight of the residual
line image RELATIVE to the lifts, so its weighted image rows are bounded uniformly in
`Z` (`torusFirstStep_projectedFastImage_liftWeightedRow`).

Ingredients: the subadditivity of `√` (`real_sqrt_sum_le_sum_sqrt`), the root-path
bound in a Wick spanning tree (`wickSpanningTree_rootPathBound`, along the labelled
parents), the systole `torusFirstStep_systole_momentumNorm` and the weighted rows of the
fast kernel images `torusFirstStep_fastPairImage_weightedRow`.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge

/-! ### The Euclidean length of a lattice displacement -/

/-- The Euclidean length of a lattice displacement (the argument of
`firstIntegrationSpatialWeight`). -/
@[expose] noncomputable def torusFirstStepHexNorm (x : HexCoord) : ℝ :=
  momentumNorm ((x.1 : ℝ), (x.2 : ℝ))

theorem torusFirstStepHexNorm_nonneg (x : HexCoord) : 0 ≤ torusFirstStepHexNorm x :=
  momentumNorm_nonneg _

theorem torusFirstStepHexNorm_add_le (x y : HexCoord) :
    torusFirstStepHexNorm (x + y) ≤ torusFirstStepHexNorm x + torusFirstStepHexNorm y := by
  unfold torusFirstStepHexNorm
  simpa only [Prod.fst_add, Prod.snd_add, Int.cast_add, Prod.mk_add_mk] using
    firstIntegration_momentumNorm_add_le ((x.1 : ℝ), (x.2 : ℝ)) ((y.1 : ℝ), (y.2 : ℝ))

theorem torusFirstStepHexNorm_neg (x : HexCoord) :
    torusFirstStepHexNorm (-x) = torusFirstStepHexNorm x := by
  simp [torusFirstStepHexNorm, momentumNorm]

theorem torusFirstStepHexNorm_zero : torusFirstStepHexNorm 0 = 0 := by
  simp [torusFirstStepHexNorm, momentumNorm]

theorem torusFirstStepHexNorm_modeCoordinates (x : HexCoord) :
    torusFirstStepHexNorm (torusFirstStepModeCoordinates x) = torusFirstStepHexNorm x := by
  change momentumNorm (((x.1 : ℤ) : ℝ), ((-x.2 : ℤ) : ℝ)) = momentumNorm ((x.1 : ℝ), (x.2 : ℝ))
  simp [momentumNorm]

theorem firstIntegrationSpatialWeight_eq_exp_hexNorm (a : ℝ) (x : HexCoord) :
    firstIntegrationSpatialWeight a x = Real.exp (a * Real.sqrt (torusFirstStepHexNorm x)) :=
  rfl

theorem firstIntegrationSpatialWeight_neg (a : ℝ) (x : HexCoord) :
    firstIntegrationSpatialWeight a (-x) = firstIntegrationSpatialWeight a x := by
  rw [firstIntegrationSpatialWeight_eq_exp_hexNorm, firstIntegrationSpatialWeight_eq_exp_hexNorm,
    torusFirstStepHexNorm_neg]

theorem firstIntegrationSpatialWeight_mono {a b : ℝ} (hab : a ≤ b) (x : HexCoord) :
    firstIntegrationSpatialWeight a x ≤ firstIntegrationSpatialWeight b x := by
  rw [firstIntegrationSpatialWeight_eq_exp_hexNorm, firstIntegrationSpatialWeight_eq_exp_hexNorm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))

theorem firstIntegrationSpatialWeight_pos (a : ℝ) (x : HexCoord) :
    0 < firstIntegrationSpatialWeight a x := Real.exp_pos _

theorem one_le_firstIntegrationSpatialWeight {a : ℝ} (ha : 0 ≤ a) (x : HexCoord) :
    1 ≤ firstIntegrationSpatialWeight a x :=
  Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))

/-! ### Subadditivity of the square root -/

theorem real_sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem real_sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (real_sqrt_add_le_add_sqrt (hf i) (Finset.sum_nonneg fun j _ => hf j)).trans
      (add_le_add le_rfl ih)

/-! ### Root paths in a Wick spanning tree -/

/-- **Root-path bound.** For a Wick spanning tree `S` with line endpoints `src, dst`
(any orientation of the edges of `S`), and any subadditive, symmetric, nonnegative
`ν`, the displacement of the lift of every vertex from the lift of the root is bounded
by the sum over the tree lines of the line displacements. Proof: induction on the graph
distance to the root along the labelled parents (`firstTreeLabelledParent_spec`); the
parent edge of a child is a tree line (`firstTreeChildLine_spec`), and distinct children
give distinct lines (`firstTreeChildLineEquiv`). -/
theorem wickSpanningTree_rootPathBound {r : ℕ} {G : Type*} [AddCommGroup G] (ν : G → ℝ)
    (hν0 : ∀ x, 0 ≤ ν x) (hνz : ν 0 = 0) (hadd : ∀ x y, ν (x + y) ≤ ν x + ν y)
    (hneg : ∀ x, ν (-x) = ν x)
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (Z : Fin (r + 1) → G) (u : Fin (r + 1)) :
    ν (Z u - Z 0) ≤ ∑ l, ν (Z (src l) - Z (dst l)) := by
  have hconn : (firstTreeWickGraph S).Connected := (wickSpanningTrees_isTree hS).connected
  let dist0 : Fin (r + 1) → ℕ := fun v => (firstTreeWickGraph S).dist 0 v
  let par := firstTreeLabelledParent ⟨S, hS⟩
  let d : Fin r → ℝ := fun i => ν (Z i.succ - Z (par i))
  have hd (i : Fin r) : d i = ν (Z (src (firstTreeChildLineEquiv S hS i)) -
      Z (dst (firstTreeChildLineEquiv S hS i))) := by
    rw [firstTreeChildLineEquiv_apply]
    have hl := hends (firstTreeChildLine S hS i)
    rw [firstTreeChildLine_spec S hS i] at hl
    rcases Sym2.eq_iff.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, ← hneg, neg_sub]
  have hsum : ∑ i, d i = ∑ l, ν (Z (src l) - Z (dst l)) := by
    rw [← (firstTreeChildLineEquiv S hS).sum_comp]
    exact Finset.sum_congr rfl fun i _ => hd i
  let A : ℕ → Finset (Fin r) := fun k => Finset.univ.filter (fun i : Fin r => dist0 i.succ ≤ k)
  have key : ∀ k : ℕ, ∀ v : Fin (r + 1), dist0 v ≤ k → ν (Z v - Z 0) ≤ ∑ i ∈ A k, d i := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hv0 : v = 0 := ((hconn.dist_eq_zero_iff).mp (Nat.le_zero.mp hv)).symm
      rw [hv0, sub_self, hνz]
      exact Finset.sum_nonneg fun i _ => hν0 _
    | succ k ih =>
      intro v hv
      have hsub : A k ⊆ A (k + 1) := fun i hi => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      have hmono : ∑ i ∈ A k, d i ≤ ∑ i ∈ A (k + 1), d i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hν0 _)
      rcases Nat.lt_or_ge (dist0 v) (k + 1) with h | h
      · exact (ih v (by omega)).trans hmono
      · have hk : dist0 v = k + 1 := by omega
        have hv0 : v ≠ 0 := by
          intro h0
          rw [h0] at hk
          simp [dist0] at hk
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hv0
        have hp := (firstTreeLabelledParent_spec ⟨S, hS⟩ i).2
        have hpk : dist0 (par i) = k := by
          have h' : dist0 (par i) + 1 = dist0 i.succ := hp
          omega
        have hi : i ∉ A k := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hins : insert i (A k) ⊆ A (k + 1) := by
          refine Finset.insert_subset ?_ hsub
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        calc ν (Z i.succ - Z 0) = ν ((Z i.succ - Z (par i)) + (Z (par i) - Z 0)) := by
              congr 1
              abel
          _ ≤ d i + ν (Z (par i) - Z 0) := hadd _ _
          _ ≤ d i + ∑ j ∈ A k, d j := add_le_add le_rfl (ih _ hpk.le)
          _ = ∑ j ∈ insert i (A k), d j := (Finset.sum_insert hi).symm
          _ ≤ ∑ j ∈ A (k + 1), d j :=
            Finset.sum_le_sum_of_subset_of_nonneg hins (fun j _ _ => hν0 _)
  calc ν (Z u - Z 0) ≤ ∑ i ∈ A (dist0 u), d i := key _ u le_rfl
    _ ≤ ∑ i, d i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => hν0 _)
    _ = _ := hsum

/-- **Two-vertex path bound.** Under the hypotheses of `wickSpanningTree_rootPathBound`,
`ν (Z u − Z v) ≤ 2 Σ_l ν (Z (src l) − Z (dst l))`. -/
theorem wickSpanningTree_pathBound {r : ℕ} {G : Type*} [AddCommGroup G] (ν : G → ℝ)
    (hν0 : ∀ x, 0 ≤ ν x) (hνz : ν 0 = 0) (hadd : ∀ x y, ν (x + y) ≤ ν x + ν y)
    (hneg : ∀ x, ν (-x) = ν x)
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (Z : Fin (r + 1) → G) (u v : Fin (r + 1)) :
    ν (Z u - Z v) ≤ 2 * ∑ l, ν (Z (src l) - Z (dst l)) := by
  have hu := wickSpanningTree_rootPathBound ν hν0 hνz hadd hneg S hS src dst hends Z u
  have hv := wickSpanningTree_rootPathBound ν hν0 hνz hadd hneg S hS src dst hends Z v
  calc ν (Z u - Z v) = ν ((Z u - Z 0) + -(Z v - Z 0)) := by
        congr 1
        abel
    _ ≤ ν (Z u - Z 0) + ν (Z v - Z 0) := (hadd _ _).trans_eq (by rw [hneg])
    _ ≤ _ := by linarith

/-! ### The cycle inequality -/

/-- **Systole in mode coordinates.** Every nonzero period of the mode lattice has length
at least `n / (6 C)` (`torusFirstStep_systole_momentumNorm`). -/
theorem torusFirstStep_modeSystole {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
    (T.scale : ℝ) / (6 * F.shapeConstant) ≤ torusFirstStepHexNorm γ.val := by
  obtain ⟨p, hp, hpγ⟩ := AddSubgroup.mem_map.mp γ.property
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply hγ
    apply Subtype.ext
    rw [← hpγ]
    simp
  have h := torusFirstStep_systole_momentumNorm F hT p hp hp0
  rw [← hpγ]
  change _ ≤ torusFirstStepHexNorm (torusFirstStepModeCoordinates p)
  rw [torusFirstStepHexNorm_modeCoordinates]
  exact h

/-- **The cycle inequality (marked images).** For input lifts `Z`, tree lines with
endpoints `src, dst` of a Wick spanning tree, two vertices `u, v` and a NONZERO period
`γ` of the mode lattice, any `rate ≤ e^{c √(n/(6C))}` satisfies
`rate ≤ (Π_l e^{2c√|γ_l|}) · e^{c√|R(Z u − Z v) + γ|}`, where `γ_l` is the mode image of
`Z (src l) − Z (dst l)`. (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: a nonprincipal image closes a cycle with
the lifted tree; its period has length at least the systole.) -/
theorem torusFirstStep_markedWeight_le {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ F.tori) {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (c rate : ℝ) (hc : 0 ≤ c)
    (hrate : rate ≤ Real.exp (c * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) (u v : Fin (r + 1))
    (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
    rate ≤ (∏ l, firstIntegrationSpatialWeight (2 * c)
        (torusFirstStep_periodModeEquiv T (Z (src l) - Z (dst l))).val) *
      firstIntegrationSpatialWeight c
        (torusFirstStepModeCoordinates ((Z u).val - (Z v).val) + γ.val) := by
  let ν : rgPeriodLattice T.basis → ℝ := fun x => torusFirstStepHexNorm x.val
  have hpath := wickSpanningTree_pathBound ν (fun x => torusFirstStepHexNorm_nonneg _)
    torusFirstStepHexNorm_zero (fun x y => torusFirstStepHexNorm_add_le x.val y.val)
    (fun x => torusFirstStepHexNorm_neg x.val) S hS src dst hends Z u v
  have hsys := torusFirstStep_modeSystole F hT γ hγ
  let ζ := torusFirstStepModeCoordinates ((Z u).val - (Z v).val) + γ.val
  let σl : Fin S.toList.length → ℝ := fun l => ν (Z (src l) - Z (dst l))
  have hσ0 : ∀ l, 0 ≤ σl l := fun l => torusFirstStepHexNorm_nonneg _
  -- the closing period is `ζ − R(Z u − Z v)`
  have hγζ : torusFirstStepHexNorm γ.val ≤ torusFirstStepHexNorm ζ + 2 * ∑ l, σl l := by
    have he : γ.val = ζ + -torusFirstStepModeCoordinates ((Z u).val - (Z v).val) := by
      simp only [ζ]
      abel
    have h1 := torusFirstStepHexNorm_add_le ζ (-torusFirstStepModeCoordinates ((Z u).val - (Z v).val))
    rw [torusFirstStepHexNorm_neg, torusFirstStepHexNorm_modeCoordinates] at h1
    have h2 : torusFirstStepHexNorm ((Z u).val - (Z v).val) ≤ 2 * ∑ l, σl l := hpath
    rw [he]
    linarith
  have hsq : Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)) ≤
      Real.sqrt (torusFirstStepHexNorm ζ) + ∑ l, 2 * Real.sqrt (σl l) := by
    have hA : 0 ≤ torusFirstStepHexNorm ζ := torusFirstStepHexNorm_nonneg _
    have hB : 0 ≤ ∑ l, σl l := Finset.sum_nonneg fun l _ => hσ0 l
    calc Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))
        ≤ Real.sqrt (torusFirstStepHexNorm ζ + 2 * ∑ l, σl l) :=
          Real.sqrt_le_sqrt (hsys.trans hγζ)
      _ ≤ Real.sqrt (torusFirstStepHexNorm ζ) + Real.sqrt (2 * ∑ l, σl l) :=
          real_sqrt_add_le_add_sqrt hA (by positivity)
      _ ≤ Real.sqrt (torusFirstStepHexNorm ζ) + 2 * ∑ l, Real.sqrt (σl l) := by
          refine add_le_add le_rfl ?_
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have h2 : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          have h3 := real_sqrt_sum_le_sum_sqrt Finset.univ σl hσ0
          have h4 : 0 ≤ Real.sqrt (∑ l, σl l) := Real.sqrt_nonneg _
          have h5 : 0 ≤ ∑ l, Real.sqrt (σl l) := Finset.sum_nonneg fun l _ => Real.sqrt_nonneg _
          nlinarith
      _ = _ := by rw [Finset.mul_sum]
  have hprod : (∏ l, firstIntegrationSpatialWeight (2 * c)
        (torusFirstStep_periodModeEquiv T (Z (src l) - Z (dst l))).val) =
      Real.exp (∑ l, c * (2 * Real.sqrt (σl l))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [firstIntegrationSpatialWeight_eq_exp_hexNorm]
    change Real.exp (2 * c * Real.sqrt (torusFirstStepHexNorm
      (torusFirstStepModeCoordinates (Z (src l) - Z (dst l)).val))) = _
    rw [torusFirstStepHexNorm_modeCoordinates]
    congr 1
    ring
  rw [hprod, firstIntegrationSpatialWeight_eq_exp_hexNorm, ← Real.exp_add]
  refine hrate.trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left hsq hc
  change c * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)) ≤
    c * ∑ l, 2 * Real.sqrt (σl l) + c * Real.sqrt (torusFirstStepHexNorm ζ)
  linarith

/-! ### Weighted image rows relative to the lifts -/

/-- **Lift-relative weighted image rows of the selected fast lines.** For an exponent
`c ≤ aW` of a weighted row bound `hW` of the fast pair images (the conclusion of
`torusFirstStep_fastPairImage_weightedRow` at the exponent `aW`), the image row of the
selected fast line from column `b` to row `a` at the lift `z`, weighted by the spatial
weight of the image RELATIVE to the lifts, `e^{c √|R(z_{i} − z_{j}) + γ|}`, is bounded
uniformly in `z`. -/
theorem torusFirstStep_projectedFastImage_liftWeightedRow (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (aW c Wn : ℝ) (hc : 0 ≤ c) (hca : c ≤ aW)
    (hW : ∀ b w : HexCoord,
      Summable (fun γ : torusFirstStepModePeriodLattice T =>
        firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w - b) + γ.val) *
          ‖torusFirstStepFastPairImage T D y b w γ‖) ∧
      ∑' γ : torusFirstStepModePeriodLattice T,
        firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w - b) + γ.val) *
          ‖torusFirstStepFastPairImage T D y b w γ‖ ≤ Wn)
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (a b : Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1)))) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let i := firstTreePatchEnum n a
    let j := firstTreePatchEnum n b
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let wt (γ : torusFirstStepModePeriodLattice T) := firstIntegrationSpatialWeight c
      (torusFirstStepModeCoordinates ((z i.1).val - (z j.1).val) + γ.val)
    Summable (fun γ => wt γ * ‖torusFirstStepProjectedFastImage T L M D y p hi z a b γ‖) ∧
    ∑' γ, wt γ * ‖torusFirstStepProjectedFastImage T L M D y p hi z a b γ‖ ≤
      ∑ l, ‖K j.1 l j.2‖ * (firstIntegrationSpatialWeight c
        (torusFirstStepModeCoordinates ((Sc i.1).white i.2 - (Sc j.1).black l)) * Wn) := by
  intro n i j Sc K wt
  have hwt0 (γ : torusFirstStepModePeriodLattice T) : 0 ≤ wt γ :=
    (firstIntegrationSpatialWeight_pos _ _).le
  let w' : HexCoord := (Sc i.1).white i.2 + (z i.1).val
  let b' (l : Fin (n j.1)) : HexCoord := (Sc j.1).black l + (z j.1).val
  let f (l : Fin (n j.1)) (γ : torusFirstStepModePeriodLattice T) : ℂ :=
    (wt γ : ℂ) * (K j.1 l j.2 * torusFirstStepFastPairImage T D y (b' l) w' γ)
  have hrow (l : Fin (n j.1)) : Summable (fun γ => ‖f l γ‖) ∧
      ∑' γ, ‖f l γ‖ ≤ ‖K j.1 l j.2‖ * (firstIntegrationSpatialWeight c
        (torusFirstStepModeCoordinates ((Sc i.1).white i.2 - (Sc j.1).black l)) * Wn) := by
    let s0 := firstIntegrationSpatialWeight c
      (torusFirstStepModeCoordinates ((Sc i.1).white i.2 - (Sc j.1).black l))
    obtain ⟨hs, hle⟩ := hW (b' l) w'
    have hpt (γ : torusFirstStepModePeriodLattice T) : ‖f l γ‖ ≤ ‖K j.1 l j.2‖ * s0 *
        (firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w' - b' l) + γ.val) *
          ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖) := by
      have hsplit : torusFirstStepModeCoordinates ((z i.1).val - (z j.1).val) + γ.val =
          (torusFirstStepModeCoordinates (w' - b' l) + γ.val) +
            -torusFirstStepModeCoordinates ((Sc i.1).white i.2 - (Sc j.1).black l) := by
        simp only [w', b', map_sub, map_add]
        abel
      have hw : wt γ ≤ firstIntegrationSpatialWeight aW
          (torusFirstStepModeCoordinates (w' - b' l) + γ.val) * s0 := by
        change firstIntegrationSpatialWeight c
          (torusFirstStepModeCoordinates ((z i.1).val - (z j.1).val) + γ.val) ≤ _
        rw [hsplit]
        refine (firstIntegrationSpatialWeight_add_le c hc _ _).trans ?_
        rw [firstIntegrationSpatialWeight_neg]
        exact mul_le_mul_of_nonneg_right (firstIntegrationSpatialWeight_mono hca _)
          (firstIntegrationSpatialWeight_pos _ _).le
      have hn : ‖f l γ‖ = wt γ * (‖K j.1 l j.2‖ *
          ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖) := by
        simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwt0 γ)]
      rw [hn]
      have hK : 0 ≤ ‖K j.1 l j.2‖ * ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc wt γ * (‖K j.1 l j.2‖ * ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖)
          ≤ (firstIntegrationSpatialWeight aW
              (torusFirstStepModeCoordinates (w' - b' l) + γ.val) * s0) *
            (‖K j.1 l j.2‖ * ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖) :=
            mul_le_mul_of_nonneg_right hw hK
        _ = _ := by ring
    have hs' := hs.mul_left (‖K j.1 l j.2‖ * s0)
    refine ⟨hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hpt, ?_⟩
    calc ∑' γ, ‖f l γ‖ ≤ ∑' γ, ‖K j.1 l j.2‖ * s0 *
          (firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w' - b' l) + γ.val) *
            ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖) :=
          (hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hpt).tsum_le_tsum hpt hs'
      _ = ‖K j.1 l j.2‖ * s0 * ∑' γ,
          (firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w' - b' l) + γ.val) *
            ‖torusFirstStepFastPairImage T D y (b' l) w' γ‖) := tsum_mul_left
      _ ≤ ‖K j.1 l j.2‖ * s0 * Wn :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (norm_nonneg _)
            (firstIntegrationSpatialWeight_pos _ _).le)
      _ = _ := by ring
  have H := summable_norm_finsetSum_of_rows f _ hrow
  have heq (γ : torusFirstStepModePeriodLattice T) :
      wt γ * ‖torusFirstStepProjectedFastImage T L M D y p hi z a b γ‖ = ‖∑ l, f l γ‖ := by
    simp only [f, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hwt0 γ)]
    rfl
  simp only [heq]
  exact H

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStepHexNorm` and its lemmas — the Euclidean length `momentumNorm` of a
  lattice displacement: nonnegative, subadditive, symmetric, invariant under the mode
  coordinates; `firstIntegrationSpatialWeight a x = e^{a √|x|}` (`rfl`), symmetric,
  monotone in `a`, `≥ 1` for `a ≥ 0`.
* `real_sqrt_add_le_add_sqrt`, `real_sqrt_sum_le_sum_sqrt` — `√(Σ f) ≤ Σ √f` for `f ≥ 0`.
* `wickSpanningTree_rootPathBound`, `wickSpanningTree_pathBound` — for a Wick spanning
  tree on `r + 1` vertices with line endpoints `src, dst` (`hends`: each line is an edge
  of the tree, either orientation), lifts `Z` in an additive group and a nonnegative,
  subadditive, symmetric `ν` with `ν 0 = 0`: `ν (Z u − Z 0) ≤ Σ_l ν (Z src − Z dst)` and
  `ν (Z u − Z v) ≤ 2 Σ_l ν (Z src − Z dst)`. No constants.
* `torusFirstStep_modeSystole` — for `T ∈ F.tori`, every nonzero mode period has length
  `≥ n/(6C)`.
* `torusFirstStep_markedWeight_le` — data `F, T ∈ F.tori`, tree `S` with `src, dst`,
  `c ≥ 0`, `rate ≤ e^{c√(n/(6C))}`, lifts `Z`, vertices `u, v`, a nonzero mode period
  `γ`. Conclusion: `rate ≤ Π_l e^{2c√|γ_l|} · e^{c√|R(Z u − Z v) + γ|}` with `γ_l` the
  mode image of `Z src − Z dst`. Constants: the factor `2` (from `√(2X) ≤ 2√X` and
  the two root paths).
* `torusFirstStep_projectedFastImage_liftWeightedRow` — data: torus, patches, an
  exponent `0 ≤ c ≤ aW` and a weighted pair-row bound `hW` at `aW` with bound `Wn`
  (supplied by `torusFirstStep_fastPairImage_weightedRow`). Conclusion, for every lift
  `z` and slots `a, b`: the image row of the selected fast line weighted by
  `e^{c√|R(z_i − z_j) + γ|}` is summable with sum
  `≤ Σ_l ‖K_{j} l‖ · e^{c√|R(w_a − b_l)|} · Wn` (independent of `z`).
-/
