-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Rows
public import TiltedIsing.Impl.RG.TorusFirstStepImagePatternFibre
public import TiltedIsing.Impl.RG.TorusFirstStepImageSmallPatterns
import Mathlib.Tactic

/-! # MI-2 (e): the planar fibres of the regular torus tuples

The regular difference of `lem:finite-size-source-kernels` at the first
integration (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) compares the regular torus row, a sum over
source-free torus input tuples, with the regular bulk row, a sum over output
lifts and canonical planar input tuples (pattern, thin/fat label). The source
proof lifts the contraction tree of a torus tuple to the plane (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]);
on the regular class every input pattern embeds in the quotient, so each planar
tuple PROJECTS to a torus tuple, and the bulk row is the sum over torus tuples of
the sums over their planar fibres. This file provides:
* the projection of a canonical planar input to a source-free torus input
  (`torusFirstStepCanonicalInputProjection`), which forgets the thin/fat label;
* `torusFirstStep_projectPlanarPattern_size`: the projection preserves the size,
  so the common linear threshold `a · n` is the same on both sides;
* `torusFirstStep_regularPlanar_supportInjective`: below `n/(18 C)` every
  planar pattern has an embedded neighbor chart (systole of bounded shape);
* `torusFirstStepImageBulkRegular_eq_tsum_torusTuples`: the whole-tuple
  reindexing of the regular bulk row by the regular torus tuples;
* `torusFirstStep_canonicalTupleFibreEquiv`,
  `torusFirstStep_canonicalInputFibreEquiv`, `torusFirstStep_planarPatternFibre_equiv`:
  the fibre of a regular torus tuple is the product over its inputs of
  (period lifts) × (the two thin/fat labels).
-/

public section
open scoped BigOperators Classical ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-! ### Projection of planar patterns and canonical inputs -/

/-- On an embedded support the edge projection is injective on the dimers. -/
theorem torusFirstStep_planarEdgeOrbit_injOn (T : RGTorusShape) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    Set.InjOn (rgPlanarEdgeOrbit T) (rgPlanarPatternEdges P : Set (HexVertex × HexVertex)) := by
  intro e he f hf hef
  have he' := P.2.1.mem_toFinset.mp he
  have hf' := P.2.1.mem_toFinset.mp hf
  let q := quotientHex (rgPeriodLattice T.basis)
  have hEnds (a : HexVertex × HexVertex) (ha : a ∈ P.1.1) :
      rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T a) = {q a.1, q a.2} :=
    torusFirstTrees_projectedEdge_support T a (P.1.2.1 a ha)
  have hs : ({q e.1, q e.2} : Finset _) = {q f.1, q f.2} := by
    rw [← hEnds e he', ← hEnds f hf', hef]
  have hm : q e.1 ∈ ({q f.1, q f.2} : Finset _) := by rw [← hs]; simp
  have hmem {a : HexVertex × HexVertex} (ha : a ∈ P.1.1) {x : HexVertex}
      (hx : a.1 = x ∨ a.2 = x) : x ∈ (rgPlanarPatternSupportFinset P : Set HexVertex) := by
    rw [rgPlanarPatternSupportFinset_coe]
    exact ⟨a, ha, hx⟩
  apply P.1.2.2 e he' f hf'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  cases hm with
  | inl h => exact Or.inl (hi (hmem he' (Or.inl rfl)) (hmem hf' (Or.inl rfl)) h)
  | inr h => exact Or.inr (Or.inl (hi (hmem he' (Or.inl rfl)) (hmem hf' (Or.inr rfl)) h))

/-- The projection of an embedded planar pattern has the same number of dimers. -/
theorem torusFirstStep_projectPlanarPattern_size (T : RGTorusShape) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T P hi) = rgPlanarPatternSize P := by
  change ((rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T)).card = _
  rw [Finset.card_image_of_injOn (torusFirstStep_planarEdgeOrbit_injOn T P hi),
    rgPlanarPatternEdges_card]

/-- The edge set of a projected planar pattern is the image of its dimers. -/
theorem torusFirstStep_projectPlanarPattern_edges (T : RGTorusShape) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    (torusFirstTrees_projectPlanarPattern T P hi).1 =
      (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) := rfl

/-- The projection of a planar pattern to the quotient torus, defined exactly
when its support embeds in the quotient. -/
@[expose] noncomputable def torusFirstStepPlanarPatternProjection (T : RGTorusShape)
    (P : RGPlanarPattern) : Option (RGTorusPattern T) :=
  if h : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex) then
    some (torusFirstTrees_projectPlanarPattern T P h)
  else none

/-- **The projection of canonical inputs.** A canonical planar input (pattern,
thin/fat label) projects to the source-free torus input of its embedded
pattern. The torus input carries no thin/fat label: both labels of a planar
pattern project to the same torus input. -/
@[expose] noncomputable def torusFirstStepCanonicalInputProjection (T : RGTorusShape)
    (x : FirstTreeCanonicalInput) :
    Option (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
  (torusFirstStepPlanarPatternProjection T x.1).map Sum.inl

theorem torusFirstStepPlanarPatternProjection_eq_some_iff (T : RGTorusShape)
    (P : RGPlanarPattern) (P' : RGTorusPattern T) :
    torusFirstStepPlanarPatternProjection T P = some P' ↔
      ∃ hi, torusFirstTrees_projectPlanarPattern T P hi = P' := by
  unfold torusFirstStepPlanarPatternProjection
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩
  · simp only [false_iff]
    exact fun ⟨hi, _⟩ => h hi

theorem torusFirstStepCanonicalInputProjection_eq_some_iff (T : RGTorusShape)
    (x : FirstTreeCanonicalInput) (P' : RGTorusPattern T) :
    torusFirstStepCanonicalInputProjection T x = some (Sum.inl P') ↔
      torusFirstStepPlanarPatternProjection T x.1 = some P' := by
  unfold torusFirstStepCanonicalInputProjection
  cases torusFirstStepPlanarPatternProjection T x.1 with
  | none => simp
  | some R => simp

/-- A projected canonical input is the projection of its pattern. -/
theorem torusFirstStepCanonicalInputProjection_eq_some (T : RGTorusShape)
    (x : FirstTreeCanonicalInput) (p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    (h : torusFirstStepCanonicalInputProjection T x = some p) :
    ∃ hi, p = Sum.inl (torusFirstTrees_projectPlanarPattern T x.1 hi) := by
  rcases p with P' | ⟨e, he⟩
  · obtain ⟨hi, hP⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T x.1 P').mp
      ((torusFirstStepCanonicalInputProjection_eq_some_iff T x P').mp h)
    exact ⟨hi, by rw [hP]⟩
  · exact absurd he (Finset.notMem_empty e)

/-! ### Embedded charts below the common threshold -/

/-- **Regular planar patterns embed.** On a torus of the admissible family,
every planar pattern with fewer than `n / (18 C)` dimers (`C` the shape
constant) has an embedded neighbor chart and an embedded support: its chart
diameter `2|P| + 1` is below the shortest period `n / (6 C)`. -/
theorem torusFirstStep_regularPlanar_supportInjective {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori) (P : RGPlanarPattern)
    (hsmall : (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord) ∧
      Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P : Set HexVertex) := by
  classical
  let K := F.shapeConstant
  have hK : 0 < K := F.shapeConstant_pos
  let N := (T.scale : ℝ) / (6 * K)
  have hperiod p (hp : p ∈ rgPeriodLattice T.basis) (hn : p ≠ 0) : N ≤ ‖jetShellSite p‖ := by
    have hlo := rgPeriodDistance_lower_of_shape T K hK (F.bounded_shape T hT) p hp hn
    have hup := (periodDistance_comparison true (realHex p) 0).2
    let z := realHex p
    have hnrm : ‖jetShellSite p‖ = momentumNorm z := by
      simp [z, realHex, jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
    have hx : |z.1| ≤ momentumNorm z :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg z.2])
    have hy : |z.2| ≤ momentumNorm z :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg z.1])
    rw [hnrm]
    have hupper : periodDistance true (realHex p) 0 ≤ 2 * momentumNorm z := by
      apply hup.trans
      simpa only [coordinateLength, sub_zero, two_mul] using add_le_add hx hy
    have hdiv : (T.scale : ℝ) / (3 * K) = 2 * N := by dsimp [N]; ring
    rw [hdiv] at hlo
    linarith [hlo.trans hupper]
  have hpositive : 1 ≤ (rgPlanarPatternSize P : ℝ) := by
    rw [← rgPlanarPatternEdges_card P]
    obtain ⟨e, he⟩ := P.nonempty
    exact_mod_cast (Finset.card_pos.mpr ⟨e, P.2.1.mem_toFinset.mpr he⟩)
  have hbound : (rgPlanarPatternSize P : ℝ) < N / 3 := by
    have hdiv : (18 * K)⁻¹ * (T.scale : ℝ) = N / 3 := by dsimp [N]; field_simp; ring
    rwa [hdiv] at hsmall
  have hdiam : 2 * (rgPlanarPatternSize P : ℝ) + 1 < N := by linarith
  let S := rgPlanarPatternSupportFinset P
  let Γ := rgPeriodLattice T.basis
  have hchart : Set.InjOn (QuotientAddGroup.mk' Γ) (torusFirstTreesLiftChart S : Set HexCoord) := by
    intro x hx y hy hxy
    by_contra hne
    have hsub := hperiod (x - y) (QuotientAddGroup.eq_iff_sub_mem.mp hxy) (sub_ne_zero.mpr hne)
    have he : jetShellSite (x - y) = jetShellSite x - jetShellSite y := by
      apply Complex.ext <;> simp [jetShellSite, Int.cast_sub]
    rw [he] at hsub
    exact (not_le_of_gt hdiam)
      (hsub.trans (torusFirstStep_planarPattern_liftChart_diameter P x y hx hy))
  refine ⟨hchart, ?_⟩
  intro x hx y hy he
  have hmem {z : HexVertex} (hz : z ∈ S) : z.1 ∈ torusFirstTreesLiftChart S :=
    Finset.mem_image.mpr ⟨z, Finset.mem_union_left _ hz, rfl⟩
  obtain ⟨_, hc⟩ := (quotientHex_eq_iff Γ x y).mp he
  exact Prod.ext (hchart (hmem hx) (hmem hy) (congrArg Prod.fst he)) hc

/-! ### The whole-tuple reindexing of the regular bulk row -/

/-- The torus tuple of a canonical planar tuple all of whose patterns embed. -/
@[expose] noncomputable def torusFirstStepCanonicalTupleProject (T : RGTorusShape)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (hi : ∀ j, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (i.2 j).1 : Set HexVertex)) :
    FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
  ⟨i.1, fun j => Sum.inl (torusFirstTrees_projectPlanarPattern T (i.2 j).1 (hi j))⟩

/-- The bulk values on the planar fibre of a torus tuple `p` at a row: all
output lifts and all canonical planar tuples (any thin/fat labels) projecting
to `p`. -/
@[expose] noncomputable def torusFirstStepImageBulkFibreSum
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))) : ℂ :=
  ∑' x : (Fin (n + 1) → rgPeriodLattice T.basis) ×
      {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
        ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
    torusFirstStepImageBulkValue Q D L M sites T y n q (x.1, x.2.val)

/-- **The whole-tuple reindexing (MI-2 (e)).** If every planar pattern below
the threshold `a · n` embeds in the quotient, the regular bulk row is the sum,
over the regular source-free torus tuples `p`, of the bulk values on the
planar fibre of `p`: all output lifts, and all canonical tuples (with any
thin/fat labels) whose projection is `p`. Regularity is the same on both
sides because the projection preserves sizes. -/
theorem torusFirstStepImageBulkRegular_eq_tsum_torusTuples
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (a : ℝ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hchart : ∀ P : RGPlanarPattern, (rgPlanarPatternSize P : ℝ) < a * (T.scale : ℝ) →
      Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hs : Summable (torusFirstStepImageBulkValue Q D L M sites T y n q)) :
    Summable (fun p : FirstTreeInputTupleIndex
        (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) =>
      if torusFirstStepImageTorusLarge T a p then 0 else
        torusFirstStepImageBulkFibreSum Q D L M sites T y n q p) ∧
    torusFirstStepImageBulkRegular Q D L M sites T y a n q =
      ∑' p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))),
        if torusFirstStepImageTorusLarge T a p then 0 else
          torusFirstStepImageBulkFibreSum Q D L M sites T y n q p := by
  classical
  let Γ := rgPeriodLattice T.basis
  let IP := FirstTreeInputTupleIndex FirstTreeCanonicalInput
  let IT := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
  let f := torusFirstStepImageBulkValue Q D L M sites T y n q
  let RP := {x : (Fin (n + 1) → Γ) × IP // ¬ torusFirstStepImageBulkLarge T a x}
  let RT := {p : IT // ¬ torusFirstStepImageTorusLarge T a p}
  let Fib (p : RT) := (Fin (n + 1) → Γ) ×
    {i : IP // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p.1}
  have hreg_inj (x : (Fin (n + 1) → Γ) × IP) (hx : ¬ torusFirstStepImageBulkLarge T a x) :
      ∀ j, Set.InjOn (quotientHex Γ) (rgPlanarPatternSupportFinset (x.2.2 j).1 : Set HexVertex) :=
    fun j => hchart _ (by
      by_contra h
      exact hx ⟨j, not_lt.mp h⟩)
  have hproj_reg (i : IP) (hi) (hx : ¬ ∃ j, a * (T.scale : ℝ) ≤ (rgPlanarPatternSize (i.2 j).1 : ℝ)) :
      ¬ torusFirstStepImageTorusLarge T a (torusFirstStepCanonicalTupleProject T i hi) := by
    rintro ⟨v, P, hv, hP⟩
    simp only [torusFirstStepCanonicalTupleProject, Sum.inl.injEq] at hv
    rw [← hv, torusFirstStep_projectPlanarPattern_size] at hP
    exact hx ⟨v, hP⟩
  have hback (i : IP) (hi) (p : IT) (hp : ¬ torusFirstStepImageTorusLarge T a p)
      (hip : torusFirstStepCanonicalTupleProject T i hi = p) :
      ¬ ∃ j, a * (T.scale : ℝ) ≤ (rgPlanarPatternSize (i.2 j).1 : ℝ) := by
    rintro ⟨j, hj⟩
    subst hip
    apply hp
    refine ⟨j, torusFirstTrees_projectPlanarPattern T (i.2 j).1 (hi j), rfl, ?_⟩
    rw [torusFirstStep_projectPlanarPattern_size]
    exact hj
  have hkey : ∀ z z' : Σ p : RT, Fib p, z.1 = z'.1 → z.2.1 = z'.2.1 → z.2.2.1 = z'.2.2.1 →
      z = z' := by
    rintro ⟨p, γ, i, hi⟩ ⟨p', γ', i', hi'⟩ h1 h2 h3
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    rfl
  let E : RP ≃ Σ p : RT, Fib p :=
    { toFun := fun x => ⟨⟨torusFirstStepCanonicalTupleProject T x.1.2 (hreg_inj x.1 x.2),
          hproj_reg x.1.2 _ x.2⟩, x.1.1, ⟨x.1.2, hreg_inj x.1 x.2, rfl⟩⟩
      invFun := fun z => ⟨(z.2.1, z.2.2.1),
          hback z.2.2.1 z.2.2.2.choose z.1.1 z.1.2 z.2.2.2.choose_spec⟩
      left_inv := fun x => rfl
      right_inv := by
        rintro ⟨⟨p, hp⟩, γ, i, hex⟩
        apply hkey
        · apply Subtype.ext
          obtain ⟨hi, hip⟩ := hex
          exact hip
        · rfl
        · rfl }
  have hsub : (fun x : (Fin (n + 1) → Γ) × IP =>
      if torusFirstStepImageBulkLarge T a x then 0 else f x).support ⊆
        {x | ¬ torusFirstStepImageBulkLarge T a x} := by
    intro x hx
    by_contra h
    exact hx (if_pos (not_not.mp h))
  have hstep1 : torusFirstStepImageBulkRegular Q D L M sites T y a n q = ∑' x : RP, f x.1 := by
    unfold torusFirstStepImageBulkRegular
    rw [← tsum_subtype_eq_of_support_subset hsub]
    exact tsum_congr fun x => if_neg x.2
  have hsRP : Summable (fun x : RP => f x.1) := hs.comp_injective Subtype.val_injective
  have hsSig : Summable (fun z : Σ p : RT, Fib p => f (z.2.1, z.2.2.1)) := by
    have h := (E.symm.summable_iff (f := fun x : RP => f x.1)).mpr hsRP
    exact h
  have hstep2 : (∑' x : RP, f x.1) = ∑' p : RT, ∑' x : Fib p, f (x.1, x.2.1) := by
    rw [← E.symm.tsum_eq]
    exact hsSig.tsum_sigma
  let fib := torusFirstStepImageBulkFibreSum Q D L M sites T y n q
  have hind : (fun p : IT => if torusFirstStepImageTorusLarge T a p then 0 else fib p) =
      {p : IT | ¬ torusFirstStepImageTorusLarge T a p}.indicator fib := by
    funext p
    by_cases h : torusFirstStepImageTorusLarge T a p <;> simp [h, Set.indicator_apply]
  refine ⟨?_, ?_⟩
  · rw [hind]
    exact (summable_subtype_iff_indicator (s := {p : IT | ¬ torusFirstStepImageTorusLarge T a p})
      (f := fib)).mp hsSig.sigma
  have hsub2 : (fun p : IT => if torusFirstStepImageTorusLarge T a p then 0 else fib p).support ⊆
        {p | ¬ torusFirstStepImageTorusLarge T a p} := by
    intro p hp
    by_contra h
    exact hp (if_pos (not_not.mp h))
  rw [hstep1, hstep2, ← tsum_subtype_eq_of_support_subset hsub2]
  exact tsum_congr fun p => (if_neg p.2).symm

/-- **The regular difference by torus tuples.** With the reindexing of the
bulk row, the weighted regular difference of a row is bounded by the sum,
over the regular torus tuples `p`, of the weighted differences between the
phased torus tuple coefficient of `p` and the bulk sum over the planar fibre
of `p`. This is the form in which the source bounds the difference, one
contraction tree and its lifts at a time (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStepImageRegularDifference_le_tsum_tuples
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape} (hT : T ∈ F.tori)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (y : Fin 3 → ℂ) (a rate : ℝ) (hrate : 0 ≤ rate) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hchart : ∀ P : RGPlanarPattern, (rgPlanarPatternSize P : ℝ) < a * (T.scale : ℝ) →
      Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hs : Summable (torusFirstStepImageBulkValue Q D L M sites T y n q))
    (htorus : Summable (fun p => ‖torusFirstStepImageTupleCoefficient F β ξ hT D y p
      (Finset.univ.image (torusFirstStepImageRowGenerator T n q))‖)) :
    ENNReal.ofReal (rate * ‖torusFirstStepImageTorusRegular F β ξ hT D y a n q -
        torusFirstStepImageBulkRegular Q D L M sites T y a n q‖) ≤
      ∑' p, if torusFirstStepImageTorusLarge T a p then 0 else
        ENNReal.ofReal (rate * ‖torusFirstStepImageTorusRowPhase T y n q *
            torusFirstStepImageTupleCoefficient F β ξ hT D y p
              (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) -
          torusFirstStepImageBulkFibreSum Q D L M sites T y n q p‖) := by
  classical
  set U := Finset.univ.image (torusFirstStepImageRowGenerator T n q)
  set φ := torusFirstStepImageTorusRowPhase T y n q
  let coef := fun p => torusFirstStepImageTupleCoefficient F β ξ hT D y p U
  let c := fun p => if torusFirstStepImageTorusLarge T a p then 0 else coef p
  let b := fun p => if torusFirstStepImageTorusLarge T a p then 0 else
    torusFirstStepImageBulkFibreSum Q D L M sites T y n q p
  obtain ⟨hb, hB⟩ := torusFirstStepImageBulkRegular_eq_tsum_torusTuples Q D L M sites T y a n q
    hchart hs
  have hc : Summable c := by
    refine Summable.of_norm_bounded htorus fun p => ?_
    dsimp only [c]
    split_ifs
    · simp
    · exact le_rfl
  have hA : torusFirstStepImageTorusRegular F β ξ hT D y a n q = ∑' p, φ * c p := by
    unfold torusFirstStepImageTorusRegular
    rw [tsum_mul_left]
  have hdiff : torusFirstStepImageTorusRegular F β ξ hT D y a n q -
      torusFirstStepImageBulkRegular Q D L M sites T y a n q = ∑' p, (φ * c p - b p) := by
    rw [hA, hB, (hc.mul_left φ).tsum_sub hb]
  rw [hdiff, ENNReal.ofReal_mul hrate, ofReal_norm_eq_enorm]
  calc ENNReal.ofReal rate * ‖∑' p, (φ * c p - b p)‖ₑ
      ≤ ENNReal.ofReal rate * ∑' p, ‖φ * c p - b p‖ₑ := by
        gcongr
        exact enorm_tsum_le_tsum_enorm
    _ = ∑' p, ENNReal.ofReal rate * ‖φ * c p - b p‖ₑ := ENNReal.tsum_mul_left.symm
    _ = _ := by
        refine tsum_congr fun p => ?_
        dsimp only [c, b]
        split_ifs with h
        · simp
        · rw [ENNReal.ofReal_mul hrate, ofReal_norm_eq_enorm]

/-- **`hreg` from a per-tuple bound.** If, on a row, every regular torus tuple
`p` has its weighted difference bounded by `g p U`, the row satisfies the
per-row bound of `torusFirstStep_MI2_of_collisionFree` with the support
function `U ↦ ∑' p, g p U`. -/
theorem torusFirstStepImageRegularDifference_le_of_tupleBound
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape} (hT : T ∈ F.tori)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (y : Fin 3 → ℂ) (a rate : ℝ) (hrate : 0 ≤ rate) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hchart : ∀ P : RGPlanarPattern, (rgPlanarPatternSize P : ℝ) < a * (T.scale : ℝ) →
      Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hs : Summable (torusFirstStepImageBulkValue Q D L M sites T y n q))
    (htorus : Summable (fun p => ‖torusFirstStepImageTupleCoefficient F β ξ hT D y p
      (Finset.univ.image (torusFirstStepImageRowGenerator T n q))‖))
    (g : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) →
      Finset (Fin (2 * torusFirstStepSiteCount T)) → ℝ≥0∞)
    (htuple : ∀ p, ¬ torusFirstStepImageTorusLarge T a p →
      ENNReal.ofReal (rate * ‖torusFirstStepImageTorusRowPhase T y n q *
          torusFirstStepImageTupleCoefficient F β ξ hT D y p
            (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) -
        torusFirstStepImageBulkFibreSum Q D L M sites T y n q p‖) ≤
      g p (Finset.univ.image (torusFirstStepImageRowGenerator T n q))) :
    ENNReal.ofReal (rate * ‖torusFirstStepImageTorusRegular F β ξ hT D y a n q -
        torusFirstStepImageBulkRegular Q D L M sites T y a n q‖) ≤
      ∑' p, g p (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) := by
  refine (torusFirstStepImageRegularDifference_le_tsum_tuples hT Q D L M sites y a rate hrate n q
    hchart hs htorus).trans (ENNReal.tsum_le_tsum fun p => ?_)
  split_ifs with h
  · exact zero_le
  · exact htuple p h

/-! ### The fibre of a regular torus tuple -/

/-- A canonical input whose pattern embeds projects to its projected pattern. -/
theorem torusFirstStepCanonicalInputProjection_of_injOn (T : RGTorusShape)
    (x : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset x.1 : Set HexVertex)) :
    torusFirstStepCanonicalInputProjection T x =
      some (Sum.inl (torusFirstTrees_projectPlanarPattern T x.1 hi)) := by
  unfold torusFirstStepCanonicalInputProjection torusFirstStepPlanarPatternProjection
  rw [dif_pos hi]
  rfl

/-- **The tuple fibre.** The canonical planar tuples projecting to a torus tuple
`⟨r, g⟩` are the tuples of length `r + 1` whose `v`-th input projects to `g v`. -/
noncomputable def torusFirstStep_canonicalTupleFibreEquiv (T : RGTorusShape) (r : ℕ)
    (g : Fin (r + 1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :
    ((v : Fin (r + 1)) →
        {x : FirstTreeCanonicalInput // torusFirstStepCanonicalInputProjection T x = some (g v)}) ≃
      {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
        ∃ hi, torusFirstStepCanonicalTupleProject T i hi = ⟨r, g⟩} := by
  classical
  let A := {f : Fin (r + 1) → FirstTreeCanonicalInput //
    ∀ v, torusFirstStepCanonicalInputProjection T (f v) = some (g v)}
  let φ : A → {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
      ∃ hi, torusFirstStepCanonicalTupleProject T i hi = ⟨r, g⟩} := fun f =>
    ⟨⟨r, f.1⟩, by
      have hi (v : Fin (r + 1)) : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset (f.1 v).1 : Set HexVertex) :=
        (torusFirstStepCanonicalInputProjection_eq_some T (f.1 v) (g v) (f.2 v)).choose
      refine ⟨hi, ?_⟩
      unfold torusFirstStepCanonicalTupleProject
      congr 1
      funext v
      exact (torusFirstStepCanonicalInputProjection_eq_some T (f.1 v) (g v)
        (f.2 v)).choose_spec.symm⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro f f' h
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
    · rintro ⟨⟨r', f'⟩, hi, he⟩
      obtain ⟨rfl, hfg⟩ := Sigma.mk.inj_iff.mp he
      refine ⟨⟨f', fun v => ?_⟩, rfl⟩
      rw [← congrFun (eq_of_heq hfg) v]
      exact torusFirstStepCanonicalInputProjection_of_injOn T (f' v) (hi v)
  exact (Equiv.subtypePiEquivPi (p := fun v x =>
    torusFirstStepCanonicalInputProjection T x = some (g v))).symm.trans (Equiv.ofBijective φ hφ)

/-- **The input fibre is the union of the two labels.** The canonical inputs
projecting to a torus pattern `P'` are the planar patterns projecting to `P'`,
each with either thin/fat label. -/
noncomputable def torusFirstStep_canonicalInputFibreEquiv (T : RGTorusShape)
    (P' : RGTorusPattern T) :
    {x : FirstTreeCanonicalInput //
        torusFirstStepCanonicalInputProjection T x = some (Sum.inl P')} ≃
      {Q : RGPlanarPattern // torusFirstStepPlanarPatternProjection T Q = some P'} × Bool :=
  (Equiv.subtypeEquivRight fun x =>
    torusFirstStepCanonicalInputProjection_eq_some_iff T x P').trans
    (Equiv.prodSubtypeFstEquivSubtypeProd (α := RGPlanarPattern) (β := Bool)
      (p := fun Q => torusFirstStepPlanarPatternProjection T Q = some P'))

/-- **The period lifts of a regular torus pattern.** If a planar pattern `Q₀`
below `n / (18 C)` projects to the torus pattern `P'`, the planar patterns
projecting to `P'` are exactly the period translates of `Q₀`, one for each
period. -/
noncomputable def torusFirstStep_planarPatternFibre_equiv {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori) (Q₀ : RGPlanarPattern)
    (hQ₀ : (rgPlanarPatternSize Q₀ : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (P' : RGTorusPattern T) (hproj : torusFirstStepPlanarPatternProjection T Q₀ = some P') :
    rgPeriodLattice T.basis ≃
      {Q : RGPlanarPattern // torusFirstStepPlanarPatternProjection T Q = some P'} := by
  classical
  have hreg₀ := torusFirstStep_regularPlanar_supportInjective F T hT Q₀ hQ₀
  have hP'edges : P'.1 = (rgPlanarPatternEdges Q₀).image (rgPlanarEdgeOrbit T) := by
    obtain ⟨hi₀, hP₀⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T Q₀ P').mp hproj
    rw [← hP₀]
    rfl
  refine (torusFirstStep_planarPatternFibreEquiv T Q₀ hreg₀.1).trans
    (Equiv.subtypeEquivRight fun Q => ?_)
  constructor
  · intro he
    obtain ⟨d, hd, _⟩ := torusFirstStep_planarPeriodTranslate_of_liftChart T Q₀ Q hreg₀.1 he
    have htr : Function.Injective (rgTranslatePlanarEdge d.val) := by
      intro e f hef
      simp only [rgTranslatePlanarEdge, translateHex, Prod.mk.injEq] at hef
      exact Prod.ext (Prod.ext (add_right_cancel hef.1.1) hef.1.2)
        (Prod.ext (add_right_cancel hef.2.1) hef.2.2)
    have hsize : rgPlanarPatternSize Q = rgPlanarPatternSize Q₀ := by
      unfold rgPlanarPatternSize
      rw [hd, Set.ncard_image_of_injective _ htr]
    have hi := (torusFirstStep_regularPlanar_supportInjective F T hT Q (by rwa [hsize])).2
    refine (torusFirstStepPlanarPatternProjection_eq_some_iff T Q P').mpr ⟨hi, ?_⟩
    apply Subtype.ext
    rw [torusFirstStep_projectPlanarPattern_edges, hP'edges, he]
  · intro h
    obtain ⟨hi, hQ⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T Q P').mp h
    rw [← hP'edges, ← hQ]
    rfl

/-- **The fibre sum by inputs.** The bulk sum over the planar fibre of a torus
tuple `⟨r, g⟩` runs over the output lifts and, independently for each input
`v`, over the canonical inputs projecting to `g v` (period lifts of the
pattern, either thin/fat label). -/
theorem torusFirstStepImageBulkFibreSum_eq_tsum_inputFibres
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) (r : ℕ)
    (g : Fin (r + 1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :
    torusFirstStepImageBulkFibreSum Q D L M sites T y n q ⟨r, g⟩ =
      ∑' x : (Fin (n + 1) → rgPeriodLattice T.basis) × ((v : Fin (r + 1)) →
          {z : FirstTreeCanonicalInput // torusFirstStepCanonicalInputProjection T z = some (g v)}),
        torusFirstStepImageBulkValue Q D L M sites T y n q (x.1, ⟨r, fun v => (x.2 v).1⟩) := by
  unfold torusFirstStepImageBulkFibreSum
  rw [← ((Equiv.refl (Fin (n + 1) → rgPeriodLattice T.basis)).prodCongr
    (torusFirstStep_canonicalTupleFibreEquiv T r g)).tsum_eq]
  rfl

/-- **The labels merge to the common coefficient.** For a planar pattern with an
embedded chart below the common-bulk cutoff, the two canonical (thin and fat)
input coefficients sum to the torus coefficient of its projection, with the
planar edge weights. -/
theorem torusFirstStep_canonicalInputCoefficient_labelSum
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (P : RGPlanarPattern)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hsmall : (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T P hi) : ℝ) <
      F.cstar * (T.scale : ℝ)) :
    ∑ b : Bool, firstTreeCanonicalInputCoefficient Q w twist (P, b) =
      ((F.torusCoefficient β ξ T hT (torusFirstTrees_projectPlanarPattern T P hi) : ℝ) : ℂ) *
        ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w twist e := by
  rw [Fintype.sum_bool, add_comm, firstTreeCanonicalInputCoefficient_add,
    torusFirstTrees_projectedCoefficient_of_liftChart F T hT β hβ ξ hξ P hi hchart hsmall]

end TiltedIsing.Impl.RG

/-! ## Statements

All declarations of this file are proof structure for MI-2 (e) of the finite-size
estimate `lem:finite-size-source-kernels` at the first integration (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], used by Theorem 5.15 [`thm:torus-first-step`]). None is a source node.

* `torusFirstStepCanonicalInputProjection` — the projection of a canonical planar
  input (pattern, thin/fat label) to the source-free torus input of its embedded
  pattern; `none` when the support does not embed. It forgets the label.
* `torusFirstStep_projectPlanarPattern_size` — the projection preserves the number
  of dimers (hence the common threshold `a · n` is the same on both sides).
* `torusFirstStep_regularPlanar_supportInjective` — for `T` in the family and
  `|P| < n / (18 C)`, the neighbor chart and the support of `P` embed (chart
  diameter `2|P| + 1 <` systole `n / (6 C)`; Definition 4.3 [`def:rg-admissible`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
* `torusFirstStepImageBulkRegular_eq_tsum_torusTuples` — whole-tuple reindexing:
  under chart embedding below `a · n` and summability of the bulk values of the
  row, the regular bulk row is the (summable) sum over regular torus tuples of
  the bulk sums over their planar fibres (`torusFirstStepImageBulkFibreSum`).
* `torusFirstStepImageRegularDifference_le_tsum_tuples`,
  `torusFirstStepImageRegularDifference_le_of_tupleBound` — the weighted regular
  difference of a row is at most the sum over regular torus tuples of the
  weighted per-tuple differences; hence `hreg` from any per-tuple bound.
* `torusFirstStep_canonicalTupleFibreEquiv`, `torusFirstStep_canonicalInputFibreEquiv`,
  `torusFirstStep_planarPatternFibre_equiv`, `torusFirstStepImageBulkFibreSum_eq_tsum_inputFibres`
  — the fibre of a torus tuple is the product over inputs of the input fibres; an
  input fibre is (planar patterns projecting to it) × Bool (the two labels); for
  a regular torus pattern with one regular lift, the planar patterns projecting to
  it are its period translates, one per period.
* `torusFirstStep_canonicalInputCoefficient_labelSum` — the two label coefficients
  of a regular lift sum to the torus coefficient of its projection
  (`firstTreeCanonicalInputCoefficient_add` + common bulk, `def:rg-admissible` R3).
-/
