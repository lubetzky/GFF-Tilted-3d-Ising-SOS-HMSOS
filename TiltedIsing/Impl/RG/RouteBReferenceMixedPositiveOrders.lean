-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeUVMatchedInputs
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Tactic

/-! # Rooted positive orders with both incoming chiralities -/

public section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The ordinary labels are shared and the root remembers the incoming chirality. -/
@[expose] def routeBMixedRootLabels {I : Fin 2 → Type*}
    (L : Bool → NativePositionWordLabels I) :
    NativePositionWordLabels (nativeColumnSectorIndex (I 0) (Bool × I 1)) where
  degree := nativeColumnSectorDegree ((L false).degree 0) (fun x => (L x.1).degree 1 x.2)
  colors := Fin.cases ((L false).colors 0) (fun _ x => (L x.1).colors 1 x.2)
  directions := Fin.cases ((L false).directions 0) (fun _ x => (L x.1).directions 1 x.2)
  even := Fin.cases ((L false).even 0) (fun _ x => (L x.1).even 1 x.2)
  positive := Fin.cases ((L false).positive 0) (fun _ x => (L x.1).positive 1 x.2)

/-- Combine two incoming columns on their shared ordinary input. -/
@[expose] def routeBMixedRootWords {I : Fin 2 → Type*}
    {L : Bool → NativePositionWordLabels I}
    (V : ∀ χ, NativePositionWords (L χ)) : NativePositionWords (routeBMixedRootLabels L) := by
  intro m
  refine Fin.cases (motive := fun z => ∀ l : nativeColumnSectorIndex (I 0) (Bool × I 1) z,
    VectorMeasure ((Fin ((routeBMixedRootLabels L).degree z l) ⊕ Fin z.val) → ℝ × ℝ) ℂ)
    (V false 0) ?_ m
  intro j
  obtain rfl : j = 0 := Fin.eq_zero j
  exact fun l => V l.1 1 l.2

/-- The absolute or signed positive-order test in rooted coordinates. -/
@[expose] noncomputable def routeBRootedPositiveTest
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (V : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j r : ℕ) (a : ℂ)
    {M : Type*} [AddCommMonoid M] (test : ℂ → M) (p : I 1 × (Fin r → I 0)) : M := by
  classical
  let q := nativePositionRootedTupleEquiv (I := I) 1 r p
  let _ : Fintype (NativePositionRetainedSubset (fun k => L.degree _ (q k))
    (fun k => L.colors _ (q k))) := nativePositionRetainedSubsetFintype
  exact ∑ K : {K : NativePositionRetainedSubset (fun k => L.degree _ (q k))
      (fun k => L.colors _ (q k)) // 0 < K.pairs},
    let dirs := fun k => L.directions _ (q k)
    test (routeBPlaneOutgoingProbe D g w (j+1) a K.val.colors (K.val.directions dirs)
      (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
        (nativePositionTupleSource (m := 1) (r := r)) (fun k => V _ (q k))
        (fun k => if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹) 1))

/-- On a rooted tuple the mixed Wick test uses the incoming chirality
stored at the root and the common ordinary words in the tail. -/
theorem routeBRootedPositiveTest_mixed
    {I : Fin 2 → Type*} (L : Bool → NativePositionWordLabels I)
    (V : ∀ χ, NativePositionWords (L χ))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j r : ℕ) (a : ℂ)
    {M : Type*} [AddCommMonoid M] (test : ℂ → M)
    (hDegree : ∀ χ l, (L false).degree 0 l = (L χ).degree 0 l)
    (hColors : ∀ χ l, HEq ((L false).colors 0 l) ((L χ).colors 0 l))
    (hDirs : ∀ χ l, HEq ((L false).directions 0 l) ((L χ).directions 0 l))
    (hWords : ∀ χ l, HEq (V false 0 l) (V χ 0 l))
    (χ : Bool) (l : I 1) (o : Fin r → I 0) :
    routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
      D g w j r a test (⟨(χ,l),o⟩) =
    routeBRootedPositiveTest (L χ) (V χ) D g w j r a test (l,o) := by
  classical
  let p := nativePositionRootedTupleEquiv (I := I) 1 r (l,o)
  let q := nativePositionRootedTupleEquiv
    (I := nativeColumnSectorIndex (I 0) (Bool × I 1)) 1 r ((χ,l),o)
  let deg := fun k => (L χ).degree _ (p k)
  let deg' := fun k => (routeBMixedRootLabels L).degree _ (q k)
  have hDeg : deg' = deg := by
    funext k
    refine Fin.cases (motive := fun k => deg' k = deg k) rfl (fun k => ?_) k
    exact hDegree χ (o k)
  let src := fun k : Fin (r+1) => (nativePositionTupleSector 1 k).val
  suffices h : ∀ (d d' : Fin (r+1) → ℕ) (_ : d' = d)
      (col : ∀ k, Fin (d k) → Bool × Bool) (col' : ∀ k, Fin (d' k) → Bool × Bool)
      (dirs : ∀ k, Fin (d k) → List (Fin 2)) (dirs' : ∀ k, Fin (d' k) → List (Fin 2))
      (U : ∀ k, VectorMeasure ((Fin (d k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      (U' : ∀ k, VectorMeasure ((Fin (d' k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ),
      (∀ k, HEq (col' k) (col k)) → (∀ k, HEq (dirs' k) (dirs k)) →
      (∀ k, HEq (U' k) (U k)) →
      (∑ K : {K : NativePositionRetainedSubset d' col' // 0 < K.pairs},
        test (routeBPlaneOutgoingProbe D g w (j+1) a K.val.colors (K.val.directions dirs')
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs'
            (nativePositionTupleSource (m := 1) (r := r)) U'
            (fun k => if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹) 1))) =
      ∑ K : {K : NativePositionRetainedSubset d col // 0 < K.pairs},
        test (routeBPlaneOutgoingProbe D g w (j+1) a K.val.colors (K.val.directions dirs)
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
            (nativePositionTupleSource (m := 1) (r := r)) U
            (fun k => if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹) 1)) by
    unfold routeBRootedPositiveTest
    apply h deg deg' hDeg
    · intro k
      refine Fin.cases (motive := fun k => HEq ((routeBMixedRootLabels L).colors _ (q k))
        ((L χ).colors _ (p k))) (HEq.rfl) (fun k => ?_) k
      exact hColors χ (o k)
    · intro k
      refine Fin.cases (motive := fun k => HEq ((routeBMixedRootLabels L).directions _ (q k))
        ((L χ).directions _ (p k))) (HEq.rfl) (fun k => ?_) k
      exact hDirs χ (o k)
    · intro k
      refine Fin.cases (motive := fun k => HEq (routeBMixedRootWords V _ (q k))
        (V χ _ (p k))) (HEq.rfl) (fun k => ?_) k
      exact hWords χ (o k)
  intro d d' hd col col' dirs dirs' U U' hc ht hu
  subst d'
  have hc' : col' = col := funext fun k => eq_of_heq (hc k)
  have ht' : dirs' = dirs := funext fun k => eq_of_heq (ht k)
  have hu' : U' = U := funext fun k => eq_of_heq (hu k)
  subst col' dirs' U'
  rfl

/-- The separate native masses dominate the weighted retained subsets
of the mixed rooted fibre before taking their signed sum. -/
theorem routeBRootedPositiveTest_summable_weightedNorm
    {I : Fin 2 → Type*} (L : Bool → NativePositionWordLabels I)
    (V : ∀ χ, NativePositionWords (L χ))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j r : ℕ) (a : ℂ)
    (weight : Bool → ℂ)
    (hDegree : ∀ χ l, (L false).degree 0 l = (L χ).degree 0 l)
    (hColors : ∀ χ l, HEq ((L false).colors 0 l) ((L χ).colors 0 l))
    (hDirs : ∀ χ l, HEq ((L false).directions 0 l) ((L χ).directions 0 l))
    (hWords : ∀ χ l, HEq (V false 0 l) (V χ 0 l))
    (hMass : ∀ χ, (∑' p, routeBRootedPositiveTest (L χ) (V χ)
      D g w j r a (fun z => ‖z‖ₑ) p) < ⊤) :
    Summable (fun p => routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
      D g w j r a (fun z => ‖weight p.1.1 * z‖) p) := by
  classical
  let f (χ : Bool) (p : I 1 × (Fin r → I 0)) :=
    routeBRootedPositiveTest (L χ) (V χ) D g w j r a (fun z => ‖weight χ * z‖) p
  have hNonneg (χ p) : 0 ≤ f χ p := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hFactor (χ p) : ‖f χ p‖ₑ = ‖weight χ‖ₑ *
      routeBRootedPositiveTest (L χ) (V χ) D g w j r a (fun z => ‖z‖ₑ) p := by
    rw [Real.enorm_of_nonneg (hNonneg χ p)]
    unfold f routeBRootedPositiveTest
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Real.enorm_of_nonneg (norm_nonneg _), enorm_norm, enorm_mul]
  have hSummable (χ : Bool) : Summable (f χ) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    simp only [hFactor, ENNReal.tsum_mul_left]
    exact (ENNReal.mul_lt_top enorm_lt_top (hMass χ)).ne
  let E := Equiv.prodAssoc Bool (I 1) (Fin r → I 0)
  have hs : Summable (fun p : Bool × (I 1 × (Fin r → I 0)) => f p.1 p.2) :=
    (summable_prod_of_nonneg (fun p => hNonneg p.1 p.2)).mpr
      ⟨hSummable, (hasSum_fintype _).summable⟩
  refine (E.summable_iff.mpr hs).congr fun p => ?_
  rcases p with ⟨⟨χ,l⟩,o⟩
  exact (routeBRootedPositiveTest_mixed L V D g w j r a (fun z => ‖weight χ * z‖)
    hDegree hColors hDirs hWords χ l o).symm

/-- Split the mixed positive-order fibre into its two absolutely summable
incoming columns, with the signed edge weight attached to each column. -/
theorem routeBRootedPositiveTest_hasSum_mixed
    {I : Fin 2 → Type*} (L : Bool → NativePositionWordLabels I)
    (V : ∀ χ, NativePositionWords (L χ))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j r : ℕ) (a : ℂ)
    (weight : Bool → ℂ)
    (hDegree : ∀ χ l, (L false).degree 0 l = (L χ).degree 0 l)
    (hColors : ∀ χ l, HEq ((L false).colors 0 l) ((L χ).colors 0 l))
    (hDirs : ∀ χ l, HEq ((L false).directions 0 l) ((L χ).directions 0 l))
    (hWords : ∀ χ l, HEq (V false 0 l) (V χ 0 l))
    (hMass : ∀ χ, (∑' p, routeBRootedPositiveTest (L χ) (V χ)
      D g w j r a (fun z => ‖z‖ₑ) p) < ⊤) :
    let F := routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
      D g w j r a id
    HasSum (fun p => weight p.1.1 * F p)
      (∑ χ, weight χ * ∑' p, routeBRootedPositiveTest (L χ) (V χ) D g w j r a id p) := by
  classical
  intro F
  let T (χ : Bool) := routeBRootedPositiveTest (L χ) (V χ) D g w j r a id
  have hAbs (χ : Bool) : Summable (fun p => ‖T χ p‖) := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum fun p => ?_).trans_lt (hMass χ)
    exact enorm_sum_le _ _
  let E := Equiv.prodAssoc Bool (I 1) (Fin r → I 0)
  let f (p : Bool × (I 1 × (Fin r → I 0))) := weight p.1 * T p.1 p.2
  have hFibre (χ : Bool) : Summable fun p => ‖f (χ,p)‖ := by
    simpa only [f, norm_mul] using (hAbs χ).mul_left ‖weight χ‖
  have hf : Summable f :=
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hFibre, (hasSum_fintype _).summable⟩).of_norm
  have hSum := hf.hasSum
  rw [hf.tsum_prod, tsum_fintype] at hSum
  have hFactor (χ : Bool) : (∑' p, f (χ,p)) = weight χ * ∑' p, T χ p := by
    simpa only [f] using (tsum_mul_left (a := weight χ) (f := T χ))
  simp only [hFactor] at hSum
  refine (E.hasSum_iff.mpr hSum).congr_fun fun p => ?_
  rcases p with ⟨⟨χ,l⟩,o⟩
  change weight χ *
    routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
      D g w j r a id ((χ,l),o) = weight χ * T χ (l,o)
  rw [routeBRootedPositiveTest_mixed L V D g w j r a id hDegree hColors hDirs hWords]

/-- The signed lattice fibres select the limit of the mixed native
positive-order probe. The native absolute mass controls the sum over
ordinary orders as well as the sum over rooted tuples. -/
theorem routeB_mixedPositiveProbe_tendsto_of_signedFibres
    {I : Fin 2 → Type*} (L : Bool → NativePositionWordLabels I)
    (V : ∀ χ, NativePositionWords (L χ))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (a : ℂ)
    (weight : Bool → ℂ) (R : ℕ → ℂ) (read : Bool → ℝ → ℂ)
    (hDegree : ∀ χ l, (L false).degree 0 l = (L χ).degree 0 l)
    (hColors : ∀ χ l, HEq ((L false).colors 0 l) ((L χ).colors 0 l))
    (hDirs : ∀ χ l, HEq ((L false).directions 0 l) ((L χ).directions 0 l))
    (hWords : ∀ χ l, HEq (V false 0 l) (V χ 0 l)) :
    let M χ n := ∑' p, routeBRootedPositiveTest (L χ) (V χ) D g w j (n+1) a (fun z => ‖z‖ₑ) p
    let S χ n := ∑' p, routeBRootedPositiveTest (L χ) (V χ) D g w j (n+1) a id p
    (∀ χ, (∑' n, M χ n) < ⊤) →
    (∀ χ, Tendsto (read χ) atTop (𝓝 (∑' n, S χ n))) →
    (∀ n, HasSum (fun p => weight p.1.1 *
      routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
        D g w j (n+1) a id p) (R (n+1))) →
    Tendsto (fun T => weight false * read false T + weight true * read true T)
      atTop (𝓝 (∑' n, R (n+1))) := by
  classical
  intro M S hMass hRead hFibre
  have hSummable (χ : Bool) : Summable (S χ) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    refine ne_of_lt ((ENNReal.tsum_le_tsum fun n => ?_).trans_lt (hMass χ))
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun _ => enorm_sum_le _ _)
  have hOrder (n : ℕ) : R (n+1) = ∑ χ, weight χ * S χ n :=
    (hFibre n).unique (routeBRootedPositiveTest_hasSum_mixed L V D g w j (n+1) a weight
      hDegree hColors hDirs hWords
      (fun χ => ENNReal.lt_top_of_tsum_ne_top (hMass χ).ne n))
  have hTotal : (∑' n, R (n+1)) =
      weight false * (∑' n, S false n) + weight true * (∑' n, S true n) := by
    simp only [hOrder, Fintype.sum_bool]
    rw [(Summable.mul_left _ (hSummable true)).tsum_add (Summable.mul_left _ (hSummable false)),
      tsum_mul_left, tsum_mul_left, add_comm]
  rw [hTotal]
  exact ((hRead false).const_mul _).add ((hRead true).const_mul _)

end TiltedIsing.Impl.Reference.Packet7R1
