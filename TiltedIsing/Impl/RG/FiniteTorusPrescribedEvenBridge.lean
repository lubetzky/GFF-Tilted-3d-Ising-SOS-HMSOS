-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteTorusPrescribedRG
public import TiltedIsing.Impl.RG.FirstTreesInputWords
public import TiltedIsing.Impl.RG.PropFermionInput

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Even polynomial inputs as occurrence families

The finite Grassmann algebra is expanded in its ordered exterior-monomial basis,
and a tuple of those monomials is encoded by the occurrence-word constructor
(Theorem 5.10 [`thm:truncated_expectation_bound`]; Theorem 5.17 [`thm:conditional-renormalized-trees`]). This is the linear bridge from arbitrary even
finite-torus vertices to the occurrence-level one-shell formula.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-! ## Ordered basis expansion of even vertices -/

/-- The subtype of ordered exterior monomials of even degree. -/
abbrev FiniteTorusEvenMonomialSupport (d : ℕ) :=
  {s : Finset (Fin (2 * d)) // Even s.card}

/-- The canonical finite expansion of an even Grassmann polynomial in its
ordered monomial basis. Odd coordinates vanish by the definition of
`GrassmannEven` (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
theorem grassmannEven_eq_sum_evenMonomials {d : ℕ} (F : Algebra d)
    (hF : GrassmannEven F) :
    F = ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (2 * d)) => Even s.card),
      (monomialBasis d).coord s F • monomialBasis d s := by
  classical
  let evenSupports : Finset (Finset (Fin (2 * d))) :=
    Finset.univ.filter fun s => Even s.card
  have hsum :
      (∑ s : Finset (Fin (2 * d)),
        (monomialBasis d).coord s F • monomialBasis d s) =
      ∑ s ∈ evenSupports,
        (monomialBasis d).coord s F • monomialBasis d s := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s hs hnot
    have hodd : ¬ Even s.card := by
      simpa [evenSupports] using hnot
    have hz : (monomialBasis d).coord s F = 0 := by
      change (monomialBasis d).repr F s = 0
      exact hF s hodd
    simp [hz]
  calc
    F = ∑ s : Finset (Fin (2 * d)),
        (monomialBasis d).coord s F • monomialBasis d s :=
      ((monomialBasis d).sum_repr F).symm
    _ = ∑ s ∈ evenSupports,
        (monomialBasis d).coord s F • monomialBasis d s := hsum
    _ = ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (2 * d)) => Even s.card),
        (monomialBasis d).coord s F • monomialBasis d s := rfl

/-- The same expansion on a fixed support carrier, with odd terms assigned
zero. This form can be distributed through ordered products without changing
the finite carrier of the sum (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
theorem grassmannEven_eq_sum_allSupports {d : ℕ} (F : Algebra d)
    (hF : GrassmannEven F) :
    F = ∑ s : Finset (Fin (2 * d)),
      (if Even s.card then (monomialBasis d).coord s F else 0) • monomialBasis d s := by
  classical
  calc
    F = ∑ s : Finset (Fin (2 * d)),
        (monomialBasis d).coord s F • monomialBasis d s :=
      ((monomialBasis d).sum_repr F).symm
    _ = ∑ s : Finset (Fin (2 * d)),
        (if Even s.card then (monomialBasis d).coord s F else 0) • monomialBasis d s := by
      apply Finset.sum_congr rfl
      intro s hs
      by_cases he : Even s.card
      · simp [he]
      · have hz : (monomialBasis d).coord s F = 0 := by
          change (monomialBasis d).repr F s = 0
          exact hF s he
        simp [he, hz]

/-- The recursively expanded ordered product over a finite list of vertices.
Each step sums over the fixed finite exterior basis and multiplies the
selected monomial on the left, so no commutativity assumption is used. -/
@[expose] noncomputable def finiteTorusEvenVertexWordExpansion
    {V : Type*} {d : ℕ} (F : V → Algebra d) : List V → Algebra d
  | [] => 1
  | v :: tail =>
      ∑ s : Finset (Fin (2 * d)),
        ((if Even s.card then (monomialBasis d).coord s (F v) else 0) •
          monomialBasis d s) * finiteTorusEvenVertexWordExpansion F tail

/-- An ordered product of even vertex polynomials is a finite multilinear
sum of ordered products of basis monomials. Odd basis supports vanish in each
vertex expansion (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
theorem finiteTorusEvenVertexWordProduct_eq_monomialExpansion
    {V : Type*} {d : ℕ} (F : V → Algebra d) (vertices : List V)
    (hF : ∀ v ∈ vertices, GrassmannEven (F v)) :
    (vertices.map F).prod = finiteTorusEvenVertexWordExpansion F vertices := by
  induction vertices with
  | nil => simp [finiteTorusEvenVertexWordExpansion]
  | cons v tail ih =>
      simp only [List.map_cons, List.prod_cons, finiteTorusEvenVertexWordExpansion]
      have hvertex := grassmannEven_eq_sum_allSupports (F v) (hF v (by simp))
      calc
        F v * (tail.map F).prod =
            (∑ s : Finset (Fin (2 * d)),
              ((if Even s.card then (monomialBasis d).coord s (F v) else 0) •
                monomialBasis d s)) * (tail.map F).prod := by
          exact congrArg (fun x : Algebra d => x * (tail.map F).prod) hvertex
        _ = ∑ s : Finset (Fin (2 * d)),
            ((if Even s.card then (monomialBasis d).coord s (F v) else 0) •
              monomialBasis d s) * (tail.map F).prod := Finset.sum_mul _ _ _
        _ = ∑ s : Finset (Fin (2 * d)),
            ((if Even s.card then (monomialBasis d).coord s (F v) else 0) •
              monomialBasis d s) * finiteTorusEvenVertexWordExpansion F tail := by
          exact congrArg (fun x : Algebra d =>
            ∑ s : Finset (Fin (2 * d)),
              ((if Even s.card then (monomialBasis d).coord s (F v) else 0) •
                monomialBasis d s) * x) (ih (by
            intro u hu
            exact hF u (by simp [hu])))

/-! ## A tuple of basis monomials on occurrence slots -/

/-- The ordered generator word for one exterior-basis monomial. -/
@[expose] noncomputable def finiteTorusEvenMonomialWord {d : ℕ}
    (s : Finset (Fin (2 * d))) : List (GeneratorSpace d) :=
  let support : Set.powersetCard (Fin (2 * d)) s.card :=
    Set.powersetCard.ofCard (s := s) rfl
  List.ofFn fun i : Fin s.card =>
    (Pi.basisFun ℂ (Fin (2 * d))) (Set.powersetCard.ofFinEmbEquiv.symm support i)

/-- The tuple of ordered support words, retaining repeated field labels as
distinct occurrences at different vertex positions. -/
@[expose] noncomputable def finiteTorusEvenMonomialWords {V : Type*} [Fintype V] [LinearOrder V]
    {d : ℕ} (S : V → FiniteTorusEvenMonomialSupport d) : V → List (GeneratorSpace d) :=
  fun v => finiteTorusEvenMonomialWord (S v).1

/-- The occurrence carrier of a tuple of even basis monomials. Slots are
input/position pairs; equal generator labels at distinct vertices remain
distinct (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
@[expose] noncomputable def finiteTorusEvenMonomialFamily
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {d : ℕ}
    (S : V → FiniteTorusEvenMonomialSupport d) :
    GaussianOccurrenceFamily V
      (Fintype.card (FirstTreeInputSlot (finiteTorusEvenMonomialWords S))) :=
  firstTreeInputWordFamily (finiteTorusEvenMonomialWords S)

/-- The physical external generator at a monomial occurrence. -/
@[expose] noncomputable def finiteTorusEvenMonomialOccurrenceVector
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {d : ℕ}
    (S : V → FiniteTorusEvenMonomialSupport d)
    (j : Fin (Fintype.card (FirstTreeInputSlot (finiteTorusEvenMonomialWords S)))) :
    GeneratorSpace d :=
  firstTreeInputSlotLabel (finiteTorusEvenMonomialWords S) j

/-- The occurrence family has exactly the source monomial length at each
vertex, hence each complete input is even (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
theorem finiteTorusEvenMonomialFamily_even
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {d : ℕ}
    (S : V → FiniteTorusEvenMonomialSupport d) :
    ∀ v, Even ((finiteTorusEvenMonomialFamily S).words v).length := by
  intro v
  simpa [finiteTorusEvenMonomialFamily, firstTreeInputWordFamily,
    firstTreeInputSlotWord, finiteTorusEvenMonomialWords,
    finiteTorusEvenMonomialWord] using (S v).2

/-- The occurrence insertion recovers each source ordered monomial as its
ordered generator word, without a sign convention change (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
theorem finiteTorusEvenMonomialFamily_insertion
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {d : ℕ}
    (S : V → FiniteTorusEvenMonomialSupport d) (v : V) :
    (finiteTorusEvenMonomialFamily S).insertion
        (finiteTorusEvenMonomialOccurrenceVector S) v =
      ((finiteTorusEvenMonomialWord (S v).1).map
        (fun x => ExteriorAlgebra.ι ℂ x)).prod := by
  change (firstTreeInputWordFamily (finiteTorusEvenMonomialWords S)).insertion
      (firstTreeInputSlotLabel (finiteTorusEvenMonomialWords S)) v =
    ((finiteTorusEvenMonomialWord (S v).1).map
      (fun x => ExteriorAlgebra.ι ℂ x)).prod
  exact firstTreeInputWordFamily_insertion
    (finiteTorusEvenMonomialWords S) id v

/-- The word insertion is exactly the corresponding ordered basis monomial
(Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
theorem finiteTorusEvenMonomialFamily_insertion_eq_basis
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {d : ℕ}
    (S : V → FiniteTorusEvenMonomialSupport d) (v : V) :
    (finiteTorusEvenMonomialFamily S).insertion
        (finiteTorusEvenMonomialOccurrenceVector S) v = monomialBasis d (S v).1 := by
  rw [finiteTorusEvenMonomialFamily_insertion]
  let support : Set.powersetCard (Fin (2 * d)) ((S v).1.card) :=
    Set.powersetCard.ofCard (s := (S v).1) rfl
  let word : Fin ((S v).1.card) → GeneratorSpace d :=
    (Pi.basisFun ℂ (Fin (2 * d))) ∘ Set.powersetCard.ofFinEmbEquiv.symm support
  have hword : finiteTorusEvenMonomialWord (S v).1 = List.ofFn word := by
    simp [finiteTorusEvenMonomialWord, support, word, Function.comp_def]
  have hbasis : monomialBasis d (S v).1 = ExteriorAlgebra.ιMulti ℂ
      ((S v).1.card) word := by
    exact ExteriorAlgebra.basis_apply_ofCard _ (rfl : (S v).1.card = (S v).1.card)
  rw [hword]
  calc
    (List.map (fun x => ExteriorAlgebra.ι ℂ x) (List.ofFn word)).prod =
        ExteriorAlgebra.ιMulti ℂ ((S v).1.card) word := by
      rw [ExteriorAlgebra.ιMulti_apply]
      simp only [List.map_ofFn, Function.comp_def]
    _ = monomialBasis d (S v).1 := hbasis.symm

/-! ## Multilinearity in arbitrary vertex polynomials -/

noncomputable def finiteTorusVertexFiberSet
    {V : Type*} [Fintype V] {r : ℕ} (f : V → Fin r) (j : Fin r) : Finset V :=
  Finset.univ.filter fun v => f v = j

noncomputable def finiteTorusVertexFiberPartitionEquiv
    {V : Type*} [Fintype V] {r : ℕ} (f : V → Fin r) :
    (Σ j : Fin r, {v : V // v ∈ finiteTorusVertexFiberSet f j}) ≃ V where
  toFun x := x.2.1
  invFun v := ⟨f v, ⟨v, by simp [finiteTorusVertexFiberSet]⟩⟩
  left_inv := by
    rintro ⟨j, ⟨v, hv⟩⟩
    have h : f v = j := by simpa [finiteTorusVertexFiberSet] using hv
    subst j
    rfl
  right_inv := by intro v; rfl

/-- A block Gaussian moment is multilinear in the actual polynomial at
each vertex in the block. The sorted block order is the source's moment
convention (§5.3 [`sec:first-integration`]). -/
noncomputable def finiteTorusGaussianMomentBlockMultilinear
    {V : Type*} [Fintype V] [LinearOrder V] {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (S : Finset V) :
    MultilinearMap ℂ (fun _ : {v : V // v ∈ S} => GaussianExternalAlgebra n d)
      (Algebra d) :=
  (externalGaussianExpectation K hK).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ S.card (GaussianExternalAlgebra n d)).domDomCongr
      (S.orderIsoOfFin rfl).toEquiv)

private theorem finiteTorusGaussianMomentBlockMultilinear_apply
    {V : Type*} [Fintype V] [LinearOrder V] {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (X : V → GaussianExternalAlgebra n d)
    (S : Finset V) :
    finiteTorusGaussianMomentBlockMultilinear K hK S (fun v => X v.1) =
      gaussianJointMoment K hK X S := by
  classical
  change externalGaussianExpectation K hK
    ((List.ofFn fun i : Fin S.card => X ((S.orderIsoOfFin rfl i).1)).prod) = _
  unfold gaussianJointMoment
  congr 1
  have hlist : List.ofFn (fun i : Fin S.card => (S.orderIsoOfFin rfl i).1) =
      S.sort (· ≤ ·) := by
    rw [List.ofFn_eq_map]
    simpa only [Finset.coe_orderIsoOfFin_apply] using
      (Finset.listMap_orderEmbOfFin_finRange S (rfl : S.card = S.card))
  have hlistX : List.ofFn (fun i : Fin S.card => X ((S.orderIsoOfFin rfl i).1)) =
      List.map X (List.ofFn fun i : Fin S.card => (S.orderIsoOfFin rfl i).1) := by
    exact List.ofFn_comp' (fun i : Fin S.card => (S.orderIsoOfFin rfl i).1) X
  rw [hlistX, hlist]

/-- The ordered product of Gaussian moments over the fibers of a surjection
is multilinear in the complete vertex polynomials (§5.3 [`sec:first-integration`]). -/
noncomputable def finiteTorusCumulantSurjectionMultilinear
    {V : Type*} [Fintype V] [LinearOrder V] {n d r : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (f : V → Fin r) :
    MultilinearMap ℂ (fun _ : V => GaussianExternalAlgebra n d) (Algebra d) :=
  ((MultilinearMap.mkPiAlgebraFin ℂ r (Algebra d)).compMultilinearMap
    (fun j => finiteTorusGaussianMomentBlockMultilinear K hK
      (finiteTorusVertexFiberSet f j))).domDomCongr
        (finiteTorusVertexFiberPartitionEquiv f)

private theorem finiteTorusCumulantSurjectionMultilinear_apply
    {V : Type*} [Fintype V] [LinearOrder V] {n d r : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (f : V → Fin r)
    (X : V → GaussianExternalAlgebra n d) :
    finiteTorusCumulantSurjectionMultilinear K hK f X =
      (List.ofFn fun j : Fin r => gaussianJointMoment K hK X
        (finiteTorusVertexFiberSet f j)).prod := by
  classical
  simp only [finiteTorusCumulantSurjectionMultilinear,
    MultilinearMap.domDomCongr_apply, MultilinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  have hfun : (fun j : Fin r =>
      (finiteTorusGaussianMomentBlockMultilinear K hK
        (finiteTorusVertexFiberSet f j))
        (fun v => X ((finiteTorusVertexFiberPartitionEquiv f) ⟨j, v⟩))) =
      fun j : Fin r => gaussianJointMoment K hK X (finiteTorusVertexFiberSet f j) := by
    funext j
    have hinput : (fun v : {v : V // v ∈ finiteTorusVertexFiberSet f j} =>
        X ((finiteTorusVertexFiberPartitionEquiv f) ⟨j, v⟩)) = fun v => X v.1 := by
      funext v
      rfl
    rw [hinput]
    exact finiteTorusGaussianMomentBlockMultilinear_apply K hK X
      (finiteTorusVertexFiberSet f j)
  change (List.ofFn fun i : Fin r =>
    (finiteTorusGaussianMomentBlockMultilinear K hK
      (finiteTorusVertexFiberSet f i))
      (fun v => X ((finiteTorusVertexFiberPartitionEquiv f) ⟨i, v⟩))).prod = _
  exact congrArg (fun g : Fin r → Algebra d => (List.ofFn g).prod) hfun

/-- The actual ordered-partition Gaussian cumulant, bundled as a
multilinear map in arbitrary complete vertex polynomials. -/
@[expose] noncomputable def gaussianJointCumulantVertexMultilinear
    {V : Type*} [Fintype V] [LinearOrder V] {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) :
    MultilinearMap ℂ (fun _ : V => GaussianExternalAlgebra n d) (Algebra d) :=
  ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
    (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) •
      ∑ f : V → Fin r, if Function.Surjective f then
        finiteTorusCumulantSurjectionMultilinear K hK f else 0

/-- Evaluating the multilinear map gives the existing actual Berezin
cumulant, not a replacement cumulant (§5.3 [`sec:first-integration`]). -/
theorem gaussianJointCumulantVertexMultilinear_apply
    {V : Type*} [Fintype V] [LinearOrder V] {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianJointCumulantVertexMultilinear K hK X = gaussianJointCumulant K hK X := by
  unfold gaussianJointCumulantVertexMultilinear gaussianJointCumulant
  simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hsurj : Function.Surjective f
  · simp only [hsurj, ite_true]
    rw [finiteTorusCumulantSurjectionMultilinear_apply (K := K) (hK := hK)
      (f := f) (X := X)]
    simp [finiteTorusVertexFiberSet]
  · simp [hsurj]

end TiltedIsing.Impl.RG

