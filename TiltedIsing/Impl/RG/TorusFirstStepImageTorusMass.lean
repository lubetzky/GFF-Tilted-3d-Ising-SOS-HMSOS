-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusReserve
public import TiltedIsing.Impl.RG.TorusFirstStepImageActualTorusRow
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSupportCounting
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # The torus side of the comparison contract: regular/exceptional split and MI-3

The gauged torus row of the comparison contract
`TorusFirstStepCommonBBFImageIdentification` is the sum, over the actual
source-free input tuples, of the tuple coefficients at the support of the row
(`torusFirstStep_imageTorusRow_eq_actualSiteTupleSeries`). This file splits it
into the tuples whose torus patterns are all smaller than the common linear
threshold `a · n` (the regular part) and the others (the exceptional part), and
bounds the exceptional part, summed over all ordered rows and all external
degrees, by the reserved rooted mass of the torus first step
(`torusFirstTrees_fullFootprintRootedMass_exceptional_le`, the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The bound uses only the reserved rooted mass of the node, which also gives
the summability of every row series.

It also records the bounded-shape bound on the systole parameter
(Definition 4.3 [`def:rg-admissible`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: `λ_N ≥ c N` and the shortest nonzero period is at
most the first period column, of length at most `C n`).
-/

public section
open scoped BigOperators Classical ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-! ### The systole parameter on a bounded-shape torus -/

/-- **Bounded shape bounds the first period column.** On a torus of an
admissible family, the first period column `(a, c)` has Euclidean length at
most `C n`, with `C` the shape constant (Definition 4.3 [`def:rg-admissible`]). -/
theorem rgTorusShape_periodColumn_le {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) :
    Real.sqrt ((T.basis.a : ℝ) ^ 2 + (T.basis.c : ℝ) ^ 2) ≤
      F.shapeConstant * ((T.scale : ℕ) : ℝ) := by
  have h := F.bounded_shape T hT
  unfold rgTorusShapeNorm rgMatrixFrobenius at h
  set n : ℝ := ((T.scale : ℕ) : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast T.scale.pos
  have h1 : Real.sqrt (((T.basis.a : ℝ) / n) ^ 2 + ((T.basis.c : ℝ) / n) ^ 2) ≤
      Real.sqrt (((T.basis.a : ℝ) / n) ^ 2 + ((T.basis.b : ℝ) / n) ^ 2 +
        ((T.basis.c : ℝ) / n) ^ 2 + ((T.basis.d : ℝ) / n) ^ 2) :=
    Real.sqrt_le_sqrt (by
      nlinarith [sq_nonneg ((T.basis.b : ℝ) / n), sq_nonneg ((T.basis.d : ℝ) / n)])
  have h2 := Real.sqrt_nonneg ((n * T.basis.i₁₁) ^ 2 + (n * T.basis.i₁₂) ^ 2 +
    (n * T.basis.i₂₁) ^ 2 + (n * T.basis.i₂₂) ^ 2)
  have h3 : Real.sqrt (((T.basis.a : ℝ) / n) ^ 2 + ((T.basis.c : ℝ) / n) ^ 2) =
      Real.sqrt ((T.basis.a : ℝ) ^ 2 + (T.basis.c : ℝ) ^ 2) / n := by
    rw [div_pow, div_pow, ← add_div, Real.sqrt_div' _ (sq_nonneg n), Real.sqrt_sq hn.le]
  have h4 : Real.sqrt ((T.basis.a : ℝ) ^ 2 + (T.basis.c : ℝ) ^ 2) / n ≤ F.shapeConstant := by
    rw [← h3]; linarith
  rwa [div_le_iff₀ hn] at h4

/-- **The systole parameter is at most linear in the scale.** Any length
parameter `N` bounded by the length of the first period column (in particular
the shortest nonzero period length `λ_N` of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) is at most `C n` on a
torus of an admissible family. This is the hypothesis `N ≤ C n` of
`torusFirstStep_windingRate_mul_sizeReserve_le`. -/
theorem torusFirstStep_systoleParameter_le {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (N : ℝ)
    (hN : N ≤ Real.sqrt ((T.basis.a : ℝ) ^ 2 + (T.basis.c : ℝ) ^ 2)) :
    N ≤ F.shapeConstant * ((T.scale : ℕ) : ℝ) :=
  hN.trans (rgTorusShape_periodColumn_le F hT)

/-! ### Generators of an ordered row and the ordering count -/

/-- The exterior generator indices of the legs of an ordered row: the root at
the origin and the other legs at their quotient positions, with their colours. -/
@[expose] noncomputable def torusFirstStepImageRowGenerator (T : RGTorusShape) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    Fin (n + 2) → Fin (2 * torusFirstStepSiteCount T) :=
  fun i => torusFirstStepImageSiteIndex T
    (Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2 i) (q.1 i)

/-- The generators of a row are the site indices of its legs. -/
theorem torusFirstStepImageRowGenerator_eq_symm (T : RGTorusShape) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) (i : Fin (n + 2)) :
    torusFirstStepImageRowGenerator T n q i = (torusFirstStepImageSiteEquiv T).symm
      (Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2 i, q.1 i) := rfl

/-- Distinct rows have distinct generator tuples. -/
theorem torusFirstStepImageRowGenerator_injective (T : RGTorusShape) (n : ℕ) :
    Function.Injective (torusFirstStepImageRowGenerator T n) := by
  intro q q' h
  have hi (i : Fin (n + 2)) := (torusFirstStepImageSiteEquiv T).symm.injective
    (by simpa only [torusFirstStepImageRowGenerator_eq_symm] using congrFun h i)
  apply Prod.ext
  · funext i
    exact congrArg Prod.snd (hi i)
  · funext j
    have h' := congrArg Prod.fst (hi j.succ)
    simpa only [Fin.cons_succ] using h'

/-- The root leg of a row is the generator of the origin with the root colour. -/
theorem torusFirstStepImageRowGenerator_zero (T : RGTorusShape) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    torusFirstStepImageRowGenerator T n q 0 = (torusFirstStepImageSiteEquiv T).symm (0, q.1 0) := by
  rw [torusFirstStepImageRowGenerator_eq_symm, Fin.cons_zero]

/-- **The ordering count (glue (ii)).** Summing a function of the support
over the ordered rows with distinct legs counts every support of size `n + 2`
at most `(n + 2)!` times for each colour of the root leg at the origin. -/
theorem torusFirstStep_rowGenerator_tsum_le (T : RGTorusShape) (n : ℕ)
    (G : Finset (Fin (2 * torusFirstStepSiteCount T)) → ℝ≥0∞) :
    (∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
      if Function.Injective (torusFirstStepImageRowGenerator T n q) then
        G (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) else 0) ≤
      ((n + 2).factorial : ℝ≥0∞) * ∑ b : Bool,
        ∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)), if U.card = n + 2 then
          (if (torusFirstStepImageSiteEquiv T).symm (0, b) ∈ U then G U else 0) else 0 := by
  let out := torusFirstStepImageSiteEquiv T
  let gen := torusFirstStepImageRowGenerator T n
  let H (v : Fin (n + 2) → Fin (2 * torusFirstStepSiteCount T)) : ℝ≥0∞ := ∑ b : Bool,
    if Function.Injective v then
      (if out.symm (0, b) ∈ Finset.univ.image v then G (Finset.univ.image v) else 0) else 0
  have h1 (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
      (if Function.Injective (gen q) then G (Finset.univ.image (gen q)) else 0) ≤ H (gen q) := by
    by_cases hi : Function.Injective (gen q)
    · have hm : out.symm (0, q.1 0) ∈ Finset.univ.image (gen q) :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, torusFirstStepImageRowGenerator_zero T n q⟩
      calc (if Function.Injective (gen q) then G (Finset.univ.image (gen q)) else 0)
          = (if Function.Injective (gen q) then
              (if out.symm (0, q.1 0) ∈ Finset.univ.image (gen q) then
                G (Finset.univ.image (gen q)) else 0) else 0) := by
            simp only [hi, hm, ite_true]
        _ ≤ H (gen q) := Finset.single_le_sum (f := fun b : Bool =>
            if Function.Injective (gen q) then
              (if out.symm (0, b) ∈ Finset.univ.image (gen q) then G (Finset.univ.image (gen q))
                else 0) else 0) (fun _ _ => zero_le) (Finset.mem_univ (q.1 0))
    · simp only [hi, ite_false]
      exact zero_le
  have hswap : (∑' v, H v) = ∑ b : Bool, ∑' v : Fin (n + 2) → Fin (2 * torusFirstStepSiteCount T),
      if Function.Injective v then
        (if out.symm (0, b) ∈ Finset.univ.image v then G (Finset.univ.image v) else 0) else 0 :=
    Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
  calc _ ≤ ∑' q, H (gen q) := ENNReal.tsum_le_tsum h1
    _ ≤ ∑' v, H v := ENNReal.tsum_comp_le_tsum_of_injective
        (torusFirstStepImageRowGenerator_injective T n) H
    _ = _ := by
      rw [hswap, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      have h := initialEndpoint_injectiveTuple_tsum (X := Fin (2 * torusFirstStepSiteCount T))
        (n + 2) (fun S => if out.symm (0, b) ∈ S then G S else 0)
      convert h using 3 with v
      split_ifs <;> first | rfl | (congr 1; ext; simp) | simp_all

/-! ### Unit phases of the gauged torus row -/

/-- The local gauge has unit modulus. -/
theorem torusFirstStepLocalGauge_norm (y : Fin 3 → ℂ) (v : HexVertex) :
    ‖torusFirstStepLocalGauge y v‖ = 1 := by
  have hm : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    rw [Complex.norm_exp]
    simp
  unfold torusFirstStepLocalGauge
  split_ifs
  · rw [norm_mul, hm, torusFirstStepOrientationCharacter_norm, one_mul]
  · rw [norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]

/-- The phase of the gauged torus row at an ordered row: the gauged-row
factor of `torusFirstStepImageGaugedTorusRow_eq`, the twist gauge of the raw
row, and the exterior ordering sign of the row. -/
@[expose] noncomputable def torusFirstStepImageTorusRowPhase (T : RGTorusShape) (y : Fin 3 → ℂ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) : ℂ :=
  let x := Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2
  let v := torusFirstStepImageRowGenerator T n q
  let U := Finset.univ.image v
  let sign := (monomialBasis (torusFirstStepSiteCount T)).coord U
    (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (v i) 1))
  let gauge := ∏ i, torusFirstStepLocalGauge y
    (infraredTorusImageEquiv (rgPeriodLattice T.basis) (x i, 0), q.1 i)
  ((∏ i, torusFirstStepImageColourSign (q.1 i)) *
    (torusFirstStepLocalGauge y (0, q.1 0) *
      (torusFirstStepLocalGauge y
        (infraredTorusImageEquiv (rgPeriodLattice T.basis) (0, 0), q.1 0))⁻¹)) *
    (gauge * sign)

/-- The row phase has modulus at most one, and vanishes on a row with a
repeated generator. -/
theorem torusFirstStepImageTorusRowPhase_norm_le (T : RGTorusShape) (y : Fin 3 → ℂ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    ‖torusFirstStepImageTorusRowPhase T y n q‖ ≤
      if Function.Injective (torusFirstStepImageRowGenerator T n q) then 1 else 0 := by
  have hcol (b : Bool) : ‖torusFirstStepImageColourSign b‖ = 1 := by
    cases b <;> simp [torusFirstStepImageColourSign]
  set v := torusFirstStepImageRowGenerator T n q
  have hsign : ‖(monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image v)
      (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (v i) 1))‖ ≤
      if Function.Injective v then 1 else 0 := by
    have hb : (fun i => (Pi.single (v i) 1 : Fin (2 * torusFirstStepSiteCount T) → ℂ)) =
        (Pi.basisFun ℂ (Fin (2 * torusFirstStepSiteCount T))) ∘ v := by
      funext i
      simp [Pi.basisFun_apply]
    by_cases hi : Function.Injective v
    · rw [if_pos hi]
      have h := firstTreeExternalBasisWord_coord_norm (d := torusFirstStepSiteCount T) v
        (Finset.univ.image v)
      rw [if_pos rfl] at h
      simpa only [hb] using h
    · rw [if_neg hi]
      have hz : ExteriorAlgebra.ιMulti ℂ (n + 2)
          (fun i => (Pi.single (v i) 1 : Fin (2 * torusFirstStepSiteCount T) → ℂ)) = 0 := by
        rw [hb]
        exact AlternatingMap.map_eq_zero_of_not_injective _ _
          (fun h => hi (Function.Injective.of_comp h))
      rw [hz, map_zero, norm_zero]
  unfold torusFirstStepImageTorusRowPhase
  dsimp only
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_prod, norm_prod,
    torusFirstStepLocalGauge_norm, torusFirstStepLocalGauge_norm]
  simp only [hcol, torusFirstStepLocalGauge_norm, Finset.prod_const_one, inv_one, mul_one,
    one_mul]
  exact hsign

/-! ### Real sums from finite extended sums -/

/-- A nonnegative real family whose extended sum is bounded by a finite
`X` is summable, with real sum at most `X.toReal`. -/
theorem torusFirstStep_summable_of_ofReal_le {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {X : ℝ≥0∞} (hX : X ≠ ⊤) (h : (∑' a, ENNReal.ofReal (f a)) ≤ X) :
    Summable f ∧ (∑' a, f a) ≤ X.toReal := by
  have hfin : (∑' a, ENNReal.ofReal (f a)) ≠ ⊤ := ne_top_of_le_ne_top hX h
  have hs : Summable f := by
    have := ENNReal.summable_toReal hfin
    simpa only [ENNReal.toReal_ofReal (hf _)] using this
  refine ⟨hs, ?_⟩
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hf), ENNReal.ofReal_tsum_of_nonneg hf hs]
  exact ENNReal.toReal_mono hX h

/-- The spatial length of a quotient support is nonnegative. -/
theorem torusFirstTrees_quotientTreeLength_nonneg {X : Type*} (Γ : AddSubgroup (ℤ × ℤ))
    (position : X → (ℤ × ℤ) ⧸ Γ) (S : Finset X) :
    0 ≤ torusFirstTreesQuotientTreeLength Γ position S := by
  apply Real.sInf_nonneg
  rintro r ⟨G, _, rfl⟩
  unfold torusFirstTreesQuotientTreeCost
  apply Finset.sum_nonneg
  intro e _
  induction e using Sym2.inductionOn with
  | hf v w =>
    simp only [Sym2.lift_mk]
    unfold torusFirstTreesQuotientEdgeCost
    exact Real.sqrt_nonneg _

/-! ### The source-free tuple series of the torus row -/

/-- The source-free base scalar of a torus input: its patch sign times its
labelled coefficient (the `base` of
`torusFirstStep_imageTorusRow_eq_actualSiteTupleSeries`). -/
@[expose] noncomputable def torusFirstStepImageTorusBase {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) {E : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesInput T E) : ℂ :=
  torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
    torusFirstTreesInputBaseScalar F β ξ hT w y p

/-- The actual source-free connected site series of the torus first step
(the `terms` of `torusFirstStep_imageTorusRow_eq_actualSiteTupleSeries`). -/
@[expose] noncomputable def torusFirstStepImageTorusTerms {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) : ℕ → Algebra (torusFirstStepSiteCount T) :=
  let E : Finset (RGTorusEdgeOrbit T) := ∅
  let X (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput D y
    (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T)
    (torusFirstTreesInputPattern p)
    (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y p *
      torusFirstTreesInputSourceFactor 0 p)
  firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    (externalCovarianceFunctional (torusFirstTreesPhysicalSiteCovariance T D.cutoff y))
    (∑ p, X p))

/-- The source-free tuple coefficient of the torus first step at an exterior
support, with its cumulant ordering factorial. -/
@[expose] noncomputable def torusFirstStepImageTupleCoefficient {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))))
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) : ℂ :=
  torusFirstTreesActualSiteTupleCoefficient D y 1 (torusFirstStepImageSiteEquiv T) p.2
    (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y) 0 U / ((p.1 + 1).factorial : ℂ)

/-- A source-free tuple is exceptional when one of its torus patterns has
size at least the common linear threshold `a · n` (the predicate of
`torusFirstTrees_fullFootprintRootedMass_exceptional_le`). -/
@[expose] def torusFirstStepImageTorusLarge (T : RGTorusShape) (a : ℝ)
    (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))) :
    Prop :=
  ∃ v P, p.2 v = Sum.inl P ∧ a * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ)

/-- The regular part of the gauged torus row: the tuples all of whose
patterns are smaller than `a · n`. -/
@[expose] noncomputable def torusFirstStepImageTorusRegular {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (a : ℝ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) : ℂ :=
  torusFirstStepImageTorusRowPhase T y n q *
    ∑' p, if torusFirstStepImageTorusLarge T a p then 0 else
      torusFirstStepImageTupleCoefficient F β ξ hT D y p
        (Finset.univ.image (torusFirstStepImageRowGenerator T n q))

/-- The exceptional part of the gauged torus row. -/
@[expose] noncomputable def torusFirstStepImageTorusExceptional {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (a : ℝ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) : ℂ :=
  torusFirstStepImageTorusRowPhase T y n q *
    ∑' p, if torusFirstStepImageTorusLarge T a p then
      torusFirstStepImageTupleCoefficient F β ξ hT D y p
        (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) else 0

/-- **The torus split.** The gauged torus row of the actual source-free series
is the sum of its regular and exceptional parts, whenever its tuple series
converges absolutely. -/
theorem torusFirstStepImageGaugedTorusRow_eq_regular_add_exceptional
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (a : ℝ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hs : Summable (fun p => ‖torusFirstStepImageTupleCoefficient F β ξ hT D y p
      (Finset.univ.image (torusFirstStepImageRowGenerator T n q))‖)) :
    torusFirstStepImageGaugedTorusRow T y (torusFirstStepImageTorusTerms F β ξ hT D y) n q =
      torusFirstStepImageTorusRegular F β ξ hT D y a n q +
        torusFirstStepImageTorusExceptional F β ξ hT D y a n q := by
  have hreg : Summable (fun p => if torusFirstStepImageTorusLarge T a p then 0 else
      torusFirstStepImageTupleCoefficient F β ξ hT D y p
        (Finset.univ.image (torusFirstStepImageRowGenerator T n q))) := by
    refine Summable.of_norm ?_
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    by_cases h : torusFirstStepImageTorusLarge T a p
    · rw [if_pos h, norm_zero]; exact norm_nonneg _
    · rw [if_neg h]
  have hexc : Summable (fun p => if torusFirstStepImageTorusLarge T a p then
      torusFirstStepImageTupleCoefficient F β ξ hT D y p
        (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) else 0) := by
    refine Summable.of_norm ?_
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    by_cases h : torusFirstStepImageTorusLarge T a p
    · rw [if_pos h]
    · rw [if_neg h, norm_zero]; exact norm_nonneg _
  have hsplit : (∑' p, torusFirstStepImageTupleCoefficient F β ξ hT D y p
        (Finset.univ.image (torusFirstStepImageRowGenerator T n q))) =
      (∑' p, if torusFirstStepImageTorusLarge T a p then 0 else
        torusFirstStepImageTupleCoefficient F β ξ hT D y p
          (Finset.univ.image (torusFirstStepImageRowGenerator T n q))) +
      ∑' p, if torusFirstStepImageTorusLarge T a p then
        torusFirstStepImageTupleCoefficient F β ξ hT D y p
          (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) else 0 := by
    rw [← hreg.tsum_add hexc]
    refine tsum_congr fun p => ?_
    by_cases h : torusFirstStepImageTorusLarge T a p
    · rw [if_pos h, if_pos h, zero_add]
    · rw [if_neg h, if_neg h, add_zero]
  have hsum : HasSum _ (torusFirstStepImageTorusRow T y (torusFirstStepImageTorusTerms F β ξ hT D y) n q) :=
    torusFirstStep_imageTorusRow_eq_actualSiteTupleSeries (F := F) β ξ hT D y n q hs
  unfold torusFirstStepImageTorusRegular torusFirstStepImageTorusExceptional
  rw [← mul_add, ← hsplit, torusFirstStepImageGaugedTorusRow_eq, ← hsum.tsum_eq, tsum_mul_left,
    ← mul_assoc]
  rfl

/-- The modulus of a tuple coefficient, with the source written as the
saturated real source value `0`. -/
theorem torusFirstStepImageTupleCoefficient_ofReal_norm
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))))
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :
    ENNReal.ofReal ‖torusFirstStepImageTupleCoefficient F β ξ hT D y p U‖ =
      ENNReal.ofReal ‖torusFirstTreesActualSiteTupleCoefficient D y 1
        (torusFirstStepImageSiteEquiv T) p.2 (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y)
        (fun _ => ((0 : ℝ) : ℂ)) U‖ / ((p.1 + 1).factorial : ℝ≥0∞) := by
  have hz : (fun _ : RGTorusEdgeOrbit T => ((0 : ℝ) : ℂ)) = 0 := by
    funext _
    exact Complex.ofReal_zero
  unfold torusFirstStepImageTupleCoefficient
  rw [norm_div, Complex.norm_natCast, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, hz]

/-- One supported tuple coefficient is bounded by its summand in the reserved
rooted mass. -/
theorem torusFirstStepImageTupleCoefficient_le_rootedSummand
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (s η : ℝ) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))))
    (U : Finset (Fin (2 * torusFirstStepSiteCount T)))
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (hroot : (torusFirstStepImageSiteEquiv T).symm root ∈ U) :
    let out := torusFirstStepImageSiteEquiv T
    let base := torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y
      (E := (∅ : Finset (RGTorusEdgeOrbit T)))
    ENNReal.ofReal ‖torusFirstStepImageTupleCoefficient F β ξ hT D y p U‖ ≤
      (ENNReal.ofReal (Real.exp (η * ∑ v, ((torusFirstTreesInputSupport (p.2 v)).card : ℝ))) *
        ∑ U' : Finset (Fin (2 * torusFirstStepSiteCount T)), if out.symm root ∈ U' then
          let S := (Finset.univ.biUnion fun j => torusFirstTreesInputSupport (p.2 j)) ∪ U'.image out
          ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient D y 1 out p.2 base
              (fun _ => ((0 : ℝ) : ℂ)) U'‖ *
            Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst S))
        else 0) / ((p.1 + 1).factorial : ℝ≥0∞) := by
  intro out base
  rw [torusFirstStepImageTupleCoefficient_ofReal_norm]
  apply ENNReal.div_le_div_right
  set f := fun U' : Finset (Fin (2 * torusFirstStepSiteCount T)) => if out.symm root ∈ U' then
    ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient D y 1 out p.2 base
        (fun _ => ((0 : ℝ) : ℂ)) U'‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst
        ((Finset.univ.biUnion fun j => torusFirstTreesInputSupport (p.2 j)) ∪ U'.image out)))
    else 0 with hf
  have h1 : ENNReal.ofReal ‖torusFirstTreesActualSiteTupleCoefficient D y 1 out p.2 base
      (fun _ => ((0 : ℝ) : ℂ)) U‖ ≤ f U := by
    rw [hf]
    dsimp only
    rw [if_pos hroot]
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hs
      (torusFirstTrees_quotientTreeLength_nonneg _ _ _)))
  have h2 : f U ≤ ∑ U', f U' :=
    Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ U)
  have h3 : 1 ≤ ENNReal.ofReal (Real.exp (η * ∑ v, ((torusFirstTreesInputSupport (p.2 v)).card : ℝ))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hη
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))
  calc _ ≤ ∑ U', f U' := h1.trans h2
    _ = 1 * ∑ U', f U' := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 zero_le

/-- The reserved rooted mass bounds the tuple series of every row, which
therefore converges absolutely. -/
theorem torusFirstStepImageTupleCoefficient_summable_of_rootedMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (s η : ℝ) (hs : 0 ≤ s) (hη : 0 ≤ η) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (h : torusFirstTreesFullFootprintRootedMass D y 1 s η 0 (torusFirstStepImageSiteEquiv T)
      (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y
        (E := (∅ : Finset (RGTorusEdgeOrbit T)))) (0, q.1 0) ≠ ⊤) :
    Summable (fun p => ‖torusFirstStepImageTupleCoefficient F β ξ hT D y p
      (Finset.univ.image (torusFirstStepImageRowGenerator T n q))‖) := by
  have hroot : (torusFirstStepImageSiteEquiv T).symm (0, q.1 0) ∈
      Finset.univ.image (torusFirstStepImageRowGenerator T n q) :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, torusFirstStepImageRowGenerator_zero T n q⟩
  refine (torusFirstStep_summable_of_ofReal_le (fun _ => norm_nonneg _) h ?_).1
  unfold torusFirstTreesFullFootprintRootedMass
  exact ENNReal.tsum_le_tsum fun p =>
    torusFirstStepImageTupleCoefficient_le_rootedSummand F β ξ hT D y s η hs hη p _ _ hroot

set_option backward.isDefEq.respectTransparency false in
/-- **Glue (i).** The source-free tuples embed into the tuples with every
edge orbit as a possible free source, with the same coefficients at zero
source; the reserved rooted mass can only increase. -/
theorem torusFirstTrees_fullFootprintRootedMass_sourceFree_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (c s η : ℝ) {d : ℕ} (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    torusFirstTreesFullFootprintRootedMass cut y c s η 0 out
        (torusFirstStepImageTorusBase F β ξ hT cut.cutoff.weights y
          (E := (∅ : Finset (RGTorusEdgeOrbit T)))) root ≤
      torusFirstTreesFullFootprintRootedMass cut y c s η 0 out
        (torusFirstStepImageTorusBase F β ξ hT cut.cutoff.weights y (E := Finset.univ)) root := by
  let emb : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) →
      TorusFirstTreesInput T Finset.univ :=
    Sum.map id (fun e => ⟨e.1, Finset.mem_univ _⟩)
  have hemb : Function.Injective emb :=
    Sum.map_injective.mpr ⟨Function.injective_id,
      fun a => (Finset.notMem_empty _ a.2).elim⟩
  let ι : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) →
      FirstTreeInputTupleIndex (TorusFirstTreesInput T Finset.univ) := fun i => ⟨i.1, emb ∘ i.2⟩
  have hι : Function.Injective ι := by
    rintro ⟨r, p⟩ ⟨r', p'⟩ h
    simp only [ι, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h2⟩ := h
    have he : emb ∘ p = emb ∘ p' := eq_of_heq h2
    have hp : p = p' := funext fun v => hemb (congrFun he v)
    rw [hp]
  have hsupp : (fun x => torusFirstTreesInputSupport (emb x)) =
      fun x : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) =>
        torusFirstTreesInputSupport x := by
    funext x
    rcases x with P | e
    · rfl
    · exact (Finset.notMem_empty _ e.2).elim
  have hX : (fun x => torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out (torusFirstTreesInputPattern (emb x))
        (torusFirstStepImageTorusBase F β ξ hT cut.cutoff.weights y (E := Finset.univ) (emb x) *
          torusFirstTreesInputSourceFactor (fun _ => ((0 : ℝ) : ℂ)) (emb x))) =
      fun x : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) =>
        torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out (torusFirstTreesInputPattern x)
        (torusFirstStepImageTorusBase F β ξ hT cut.cutoff.weights y x *
          torusFirstTreesInputSourceFactor (fun _ => ((0 : ℝ) : ℂ)) x) := by
    funext x
    rcases x with P | e
    · rfl
    · exact (Finset.notMem_empty _ e.2).elim
  have hcoef (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))))
      (U : Finset (Fin (2*d))) :
      torusFirstTreesActualSiteTupleCoefficient cut y c out (emb ∘ i.2)
        (torusFirstStepImageTorusBase F β ξ hT cut.cutoff.weights y (E := Finset.univ))
        (fun _ => ((0 : ℝ) : ℂ)) U =
      torusFirstTreesActualSiteTupleCoefficient cut y c out i.2
        (torusFirstStepImageTorusBase F β ξ hT cut.cutoff.weights y
          (E := (∅ : Finset (RGTorusEdgeOrbit T)))) (fun _ => ((0 : ℝ) : ℂ)) U := by
    let G := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y
    let Xu := fun x : TorusFirstTreesInput T Finset.univ =>
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out (torusFirstTreesInputPattern x)
        (torusFirstStepImageTorusBase F β ξ hT cut.cutoff.weights y (E := Finset.univ) x *
          torusFirstTreesInputSourceFactor (fun _ => ((0 : ℝ) : ℂ)) x)
    let X0 := fun x : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) =>
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out (torusFirstTreesInputPattern x)
        (torusFirstStepImageTorusBase F β ξ hT cut.cutoff.weights y x *
          torusFirstTreesInputSourceFactor (fun _ => ((0 : ℝ) : ℂ)) x)
    change (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun v => Xu (emb (i.2 v)))) =
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun v => X0 (i.2 v)))
    apply congrArg ((monomialBasis d).coord U)
    apply congrArg (gaussianCovarianceJointCumulant G)
    funext v
    exact congrFun hX (i.2 v)
  unfold torusFirstTreesFullFootprintRootedMass
  refine le_trans (le_of_eq (tsum_congr fun i => ?_))
    (ENNReal.tsum_comp_le_tsum_of_injective hι _)
  have hs' (x : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :
      torusFirstTreesInputSupport (emb x) = torusFirstTreesInputSupport x := congrFun hsupp x
  have hfun : (fun j => torusFirstTreesInputSupport ((emb ∘ i.2) j)) =
      fun j => torusFirstTreesInputSupport (i.2 j) := funext fun j => hs' (i.2 j)
  change _ = (ENNReal.ofReal (Real.exp (η * ∑ v, ((torusFirstTreesInputSupport ((emb ∘ i.2) v)).card : ℝ))) *
      ∑ U : Finset (Fin (2*d)), if out.symm root ∈ U then
        ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out (emb ∘ i.2)
          (torusFirstStepImageTorusBase F β ξ hT cut.cutoff.weights y (E := Finset.univ))
          (fun _ => ((0 : ℝ) : ℂ)) U‖ *
          Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst
            ((Finset.univ.biUnion fun j => torusFirstTreesInputSupport ((emb ∘ i.2) j)) ∪
              U.image out)))
      else 0) / ((i.1 + 1).factorial : ℝ≥0∞)
  rw [hfun]
  simp only [hcoef, Function.comp_apply, hs']

/-- **MI-3, torus side, over all rows and degrees.** With the row weight
`(n + 2)!⁻¹`, the exceptional parts of the gauged torus rows, summed over every
ordered row and every external degree, are bounded by `e^{-2 η a n}` times the
reserved rooted masses at the two colours of the root at the origin. The
ordering count is `torusFirstStep_rowGenerator_tsum_le`; the reserve is spent
by `torusFirstTrees_fullFootprintRootedMass_exceptional_le`. -/
theorem torusFirstStepImageTorusExceptional_weightedMass_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (a s η : ℝ) (hs : 0 ≤ s) (hη : 0 ≤ η) :
    (∑' n, ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
      ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹ *
        ‖torusFirstStepImageTorusExceptional F β ξ hT D y a n q‖)) ≤
      ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ)))) * ∑ b : Bool,
        torusFirstTreesFullFootprintRootedMass D y 1 s η 0 (torusFirstStepImageSiteEquiv T)
          (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y
            (E := (∅ : Finset (RGTorusEdgeOrbit T)))) (0, b) := by
  let out := torusFirstStepImageSiteEquiv T
  let base := torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y
    (E := (∅ : Finset (RGTorusEdgeOrbit T)))
  let L := torusFirstStepImageTorusLarge T a
  let G (U : Finset (Fin (2 * torusFirstStepSiteCount T))) : ℝ≥0∞ :=
    ∑' p, if L p then ENNReal.ofReal ‖torusFirstStepImageTupleCoefficient F β ξ hT D y p U‖ else 0
  have h1 (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
      ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹ *
        ‖torusFirstStepImageTorusExceptional F β ξ hT D y a n q‖) ≤
      ((n + 2).factorial : ℝ≥0∞)⁻¹ *
        (if Function.Injective (torusFirstStepImageRowGenerator T n q) then
          G (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) else 0) := by
    have hfac : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hfac.le), ENNReal.ofReal_inv_of_pos hfac,
      ENNReal.ofReal_natCast]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    unfold torusFirstStepImageTorusExceptional
    rw [norm_mul]
    have hph := torusFirstStepImageTorusRowPhase_norm_le T y n q
    by_cases hi : Function.Injective (torusFirstStepImageRowGenerator T n q)
    · rw [if_pos hi] at hph ⊢
      refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) hph)).trans ?_
      rw [ofReal_norm]
      refine enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun p => ?_))
      by_cases h : L p
      · rw [if_pos h, if_pos h, ofReal_norm]
      · rw [if_neg h, if_neg h, enorm_zero]
    · rw [if_neg hi] at hph ⊢
      rw [le_antisymm hph (norm_nonneg _), zero_mul, ENNReal.ofReal_zero]
  have h2 (n : ℕ) : (∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
      ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹ *
        ‖torusFirstStepImageTorusExceptional F β ξ hT D y a n q‖)) ≤
      ∑ b : Bool, ∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)), if U.card = n + 2 then
        (if out.symm (0, b) ∈ U then G U else 0) else 0 := by
    refine (ENNReal.tsum_le_tsum (h1 n)).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (torusFirstStep_rowGenerator_tsum_le T n G) bot_le).trans (le_of_eq ?_)
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
  have h3 : (∑' n, ∑ b : Bool, ∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)),
      if U.card = n + 2 then (if out.symm (0, b) ∈ U then G U else 0) else 0) ≤
      ∑ b : Bool, ∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)),
        if out.symm (0, b) ∈ U then G U else 0 := by
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun U => ?_
    calc (∑' n : ℕ, if U.card = n + 2 then (if out.symm (0, b) ∈ U then G U else 0) else 0)
        ≤ ∑' k : ℕ, if U.card = k then (if out.symm (0, b) ∈ U then G U else 0) else 0 :=
          ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_right_cancel h)
            (fun k => if U.card = k then (if out.symm (0, b) ∈ U then G U else 0) else 0)
      _ = _ := by simp [eq_comm]
  have h4 (b : Bool) : (∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)),
      if out.symm (0, b) ∈ U then G U else 0) ≤
      ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ)))) *
        torusFirstTreesFullFootprintRootedMass D y 1 s η 0 out base (0, b) := by
    have hswap : (∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)),
        if out.symm (0, b) ∈ U then G U else 0) =
        ∑' p, if L p then (∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)),
          if out.symm (0, b) ∈ U then
            ENNReal.ofReal ‖torusFirstStepImageTupleCoefficient F β ξ hT D y p U‖ else 0) else 0 := by
      calc _ = ∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)), ∑' p, if L p then
            (if out.symm (0, b) ∈ U then
              ENNReal.ofReal ‖torusFirstStepImageTupleCoefficient F β ξ hT D y p U‖ else 0)
            else 0 := by
            refine tsum_congr fun U => ?_
            by_cases hU : out.symm (0, b) ∈ U
            · rw [if_pos hU]
              refine tsum_congr fun p => ?_
              by_cases h : L p
              · rw [if_pos h, if_pos h, if_pos hU]
              · rw [if_neg h, if_neg h]
            · rw [if_neg hU]
              symm
              refine ENNReal.tsum_eq_zero.mpr fun p => ?_
              by_cases h : L p
              · rw [if_pos h, if_neg hU]
              · rw [if_neg h]
        _ = _ := ENNReal.tsum_comm
        _ = _ := by
            refine tsum_congr fun p => ?_
            by_cases h : L p
            · rw [if_pos h]
              exact tsum_congr fun U => by rw [if_pos h]
            · rw [if_neg h]
              exact ENNReal.tsum_eq_zero.mpr fun U => by rw [if_neg h]
    rw [hswap]
    refine le_trans (ENNReal.tsum_le_tsum fun p => ?_)
      (torusFirstTrees_fullFootprintRootedMass_exceptional_le D y 1 s η 0 hη out base (0, b) a)
    dsimp only
    by_cases h : L p
    · have h' : ∃ v P, p.2 v = Sum.inl P ∧ a * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ) := h
      rw [if_pos h, if_pos h', tsum_fintype, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun U _ => ?_
      by_cases hU : out.symm (0, b) ∈ U
      · rw [if_pos hU, if_pos hU, torusFirstStepImageTupleCoefficient_ofReal_norm, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ bot_le
        exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (norm_nonneg _)
          (Real.one_le_exp (mul_nonneg hs (torusFirstTrees_quotientTreeLength_nonneg _ _ _))))
      · rw [if_neg hU, if_neg hU, zero_mul]
    · have h' : ¬ ∃ v P, p.2 v = Sum.inl P ∧ a * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ) := h
      rw [if_neg h, if_neg h']
  calc _ ≤ ∑' n, ∑ b : Bool, ∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)),
        if U.card = n + 2 then (if out.symm (0, b) ∈ U then G U else 0) else 0 :=
        ENNReal.tsum_le_tsum h2
    _ ≤ _ := h3
    _ ≤ ∑ b : Bool, ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ)))) *
          torusFirstTreesFullFootprintRootedMass D y 1 s η 0 out base (0, b) :=
        Finset.sum_le_sum fun b _ => h4 b
    _ = _ := by rw [Finset.mul_sum]

end TiltedIsing.Impl.RG
