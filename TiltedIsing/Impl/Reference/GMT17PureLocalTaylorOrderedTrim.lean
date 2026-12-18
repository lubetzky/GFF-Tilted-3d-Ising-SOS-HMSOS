-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrim
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellCovariance
public import TiltedIsing.Impl.RG.ShortMemoryExponents
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimPatches
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # A spatial ordering for Taylor coefficients on changing grids

The jet carrier's finite enumeration can be arbitrary. For a
comparison across grids, sort each signed exterior word using a rank
with explicit spatial order. The retained-mode localization identity
is exact for this choice of representative.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- Index the two chiralities by (+), then (-). -/
def taylorChiralityRank : ℤˣ ≃ Fin 2 where
  toFun w := if w = 1 then 0 else 1
  invFun i := if i = 0 then 1 else -1
  left_inv w := by rcases Int.units_eq_one_or w with rfl | rfl <;> decide
  right_inv i := by fin_cases i <;> decide

/-- In the rank within one color, spatial coordinates precede chirality
and derivative order. -/
def taylorJetSiteRank (N : ℕ) : TaylorJetSite N ≃ Fin (((N*N)*2)*(3*3)) :=
  let a : ProbeSite N ≃ Fin ((N*N)*2) :=
    ((finProdFinEquiv : Fin N × Fin N ≃ Fin (N*N)).prodCongr taylorChiralityRank).trans finProdFinEquiv
  (a.prodCongr (finProdFinEquiv : TaylorJetOrder ≃ Fin (3*3))).trans finProdFinEquiv

/-- Order black fields before white fields, then use the explicit
spatial rank within each color. -/
def taylorTrimLegLexRank {N : ℕ} (a : TaylorTrimLeg N) : ℕ :=
  (if a.plus then (((N*N)*2)*(3*3)) else 0) + (taylorJetSiteRank N a.site).val

/-- Strict first-coordinate order fixes the relative rank within a
color, independently of the chirality and derivative labels. -/
theorem taylorTrimLegLexRank_lt_of_fst_lt {N : ℕ} (a b : TaylorTrimLeg N)
    (hc : a.plus = b.plus) (h : a.point.1 < b.point.1) :
    taylorTrimLegLexRank a < taylorTrimLegLexRank b := by
  unfold taylorTrimLegLexRank
  rw [hc]
  apply Nat.add_lt_add_left
  let i := a.point
  let j := b.point
  have hp : (finProdFinEquiv i).val < (finProdFinEquiv j).val := by
    change i.2.val + N * i.1.val < j.2.val + N * j.1.val
    have hh : N * (i.1.val + 1) ≤ N * j.1.val :=
      Nat.mul_le_mul_left N (Nat.succ_le_iff.mpr h)
    rw [Nat.mul_add, mul_one] at hh
    have hi := i.2.isLt
    omega
  have hr (s t : TaylorJetSite N)
      (hh : (finProdFinEquiv s.1.1).val < (finProdFinEquiv t.1.1).val) :
      (taylorJetSiteRank N s).val < (taylorJetSiteRank N t).val := by
    change (finProdFinEquiv s.2).val + 9 *
      ((taylorChiralityRank s.1.2).val + 2 * (finProdFinEquiv s.1.1).val) <
      (finProdFinEquiv t.2).val + 9 *
      ((taylorChiralityRank t.1.2).val + 2 * (finProdFinEquiv t.1.1).val)
    have h₁ := (finProdFinEquiv s.2).isLt
    have h₂ := (taylorChiralityRank s.1.2).isLt
    omega
  exact hr a.site b.site hp

private noncomputable def legFromJetIndex {N : ℕ} (g : Fin (2*taylorJetDim N)) : TaylorTrimLeg N :=
  ⟨!(genBlack g), (taylorJetEquiv N).symm (genSite g)⟩

private theorem legFromJetIndex_field {N : ℕ} (g : Fin (2*taylorJetDim N)) :
    (legFromJetIndex g).field = ExteriorAlgebra.ι ℂ (Pi.single g 1) := by
  simp only [legFromJetIndex, TaylorTrimLeg.field, taylorJetGenerator, Equiv.apply_symm_apply]
  congr 1
  cases h : genBlack g <;> simpa only [h, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false] using fastVector_eq g

/-- The permutation that sorts a basis word by a chosen leg rank. -/
noncomputable def taylorTrimBasisRankPerm {N : ℕ} (rank : TaylorTrimLeg N → ℕ)
    (S : Finset (Fin (2*taylorJetDim N))) : Equiv.Perm (Fin S.card) :=
  Tuple.sort (fun i => rank (legFromJetIndex (S.orderEmbOfFin rfl i)))

/-- The actual jet labels of the ordered exterior word. -/
noncomputable def taylorTrimOrderedBasisWord {N : ℕ} (rank : TaylorTrimLeg N → ℕ)
    (S : Finset (Fin (2*taylorJetDim N))) : List (TaylorTrimLeg N) :=
  List.ofFn fun i => legFromJetIndex (S.orderEmbOfFin rfl (taylorTrimBasisRankPerm rank S i))

/-- Reordering a basis word retains the exterior permutation sign. -/
theorem taylorTrimOrderedBasisWord_prod {N : ℕ} (rank : TaylorTrimLeg N → ℕ)
    (S : Finset (Fin (2*taylorJetDim N))) :
    ((taylorTrimOrderedBasisWord rank S).map TaylorTrimLeg.field).prod =
      (((Equiv.Perm.sign (taylorTrimBasisRankPerm rank S) : ℤˣ) : ℤ) : ℂ) •
        monomialBasis (taylorJetDim N) S := by
  let σ := taylorTrimBasisRankPerm rank S
  let f (i : Fin S.card) : GeneratorSpace (taylorJetDim N) := Pi.single (S.orderEmbOfFin rfl i) 1
  have hw : ((taylorTrimOrderedBasisWord rank S).map TaylorTrimLeg.field).prod =
      ExteriorAlgebra.ιMulti ℂ S.card (f ∘ σ) := by
    rw [taylorTrimOrderedBasisWord, List.map_ofFn, ExteriorAlgebra.ιMulti_apply]
    congr 1
    apply List.ofFn_inj.mpr
    funext i
    exact legFromJetIndex_field (S.orderEmbOfFin rfl (σ i))
  rw [hw, SiteCluster.monomialBasis_eq_ιMulti, AlternatingMap.map_perm, Units.smul_def, Int.cast_smul_eq_zsmul]

/-- The same ordered Taylor subtraction on the original finite
algebra, with the basis change paid by its unit sign. -/
noncomputable def taylorTrimLinearOrdered (c0 L : ℝ) (k : ℕ) {N : ℕ}
    (rank : TaylorTrimLeg N → ℕ) (localPart : Bool) :
    Algebra (taylorJetDim N) →ₗ[ℂ] Algebra (taylorJetDim N) :=
  (monomialBasis (taylorJetDim N)).constr ℂ fun S =>
    let sign : ℂ := (((Equiv.Perm.sign (taylorTrimBasisRankPerm rank S) : ℤˣ) : ℤ) : ℂ)
    let u := taylorTrimWord c0 L k (taylorTrimOrderedBasisWord rank S)
    sign • (if localPart then u.1 else u.2)

/-- Any such ordering gives an exact Taylor split on the modes
retained by the actual source step. -/
theorem retainedTaylorJetReadout_taylorTrimLinearOrdered
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (k : ℕ) (rank : TaylorTrimLeg N → ℕ) (Y : Algebra (taylorJetDim N)) :
    retainedTaylorJetReadout c0 L N k
        (taylorTrimLinearOrdered c0 L k rank true Y + taylorTrimLinearOrdered c0 L k rank false Y) =
      retainedTaylorJetReadout c0 L N k Y := by
  let A := retainedTaylorJetReadout c0 L N k
  have h : A.toLinearMap.comp
      (taylorTrimLinearOrdered c0 L k rank true + taylorTrimLinearOrdered c0 L k rank false) =
        A.toLinearMap := by
    apply (monomialBasis (taylorJetDim N)).ext
    intro S
    let word := taylorTrimOrderedBasisWord rank S
    let s := Equiv.Perm.sign (taylorTrimBasisRankPerm rank S)
    let z : ℂ := ((s : ℤ) : ℂ)
    change A (_ + _) = A (monomialBasis (taylorJetDim N) S)
    rw [taylorTrimLinearOrdered, Module.Basis.constr_basis,
      taylorTrimLinearOrdered, Module.Basis.constr_basis]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    change A (z • (taylorTrimWord c0 L k word).1 + z • (taylorTrimWord c0 L k word).2) = _
    rw [← smul_add, map_smul]
    have he : A ((taylorTrimWord c0 L k word).1 + (taylorTrimWord c0 L k word).2) =
        A (word.map TaylorTrimLeg.field).prod :=
      retainedTaylorJetReadout_taylorTrimWord c0 k hc hL hN hgrid word
    have hsign : (word.map TaylorTrimLeg.field).prod = z • monomialBasis (taylorJetDim N) S :=
      taylorTrimOrderedBasisWord_prod rank S
    rw [he, hsign, map_smul, smul_smul]
    have hz : z*z = 1 := by
      rcases Int.units_eq_one_or s with hs | hs <;> simp [z, hs]
    rw [hz, one_smul]
  exact LinearMap.congr_fun h Y

/-- The reordered words are sorted in the chosen rank. -/
theorem taylorTrimOrderedBasisWord_pairwise {N : ℕ} (rank : TaylorTrimLeg N → ℕ)
    (S : Finset (Fin (2*taylorJetDim N))) :
    (taylorTrimOrderedBasisWord rank S).Pairwise (fun a b => rank a ≤ rank b) := by
  rw [taylorTrimOrderedBasisWord, List.pairwise_ofFn]
  intro i j hij
  exact Tuple.monotone_sort (fun i => rank (legFromJetIndex (S.orderEmbOfFin rfl i))) hij.le

/-- A change of order keeps the valence and derivative reserve of the
irrelevant output. -/
theorem taylorTrimLinearOrdered_irrelevant_of_even {N : ℕ} (c0 L : ℝ) (k : ℕ)
    (rank : TaylorTrimLeg N → ℕ) (Y : Algebra (taylorJetDim N))
    (hY : ∀ T, (monomialBasis (taylorJetDim N)).repr Y T ≠ 0 → Even T.card)
    (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (taylorTrimLinearOrdered c0 L k rank false Y) S ≠ 0) :
    Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
      ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
  classical
  let B := monomialBasis (taylorJetDim N)
  let u (T : Finset (Fin (2*taylorJetDim N))) := (taylorTrimWord c0 L k (taylorTrimOrderedBasisWord rank T)).2
  let z (T : Finset (Fin (2*taylorJetDim N))) : ℂ := (((Equiv.Perm.sign (taylorTrimBasisRankPerm rank T) : ℤˣ) : ℤ) : ℂ)
  have h : taylorTrimLinearOrdered c0 L k rank false Y =
      ∑ T, B.repr Y T • (z T • u T) := by
    conv_lhs => rw [← B.sum_repr Y]
    simp only [map_sum, map_smul, B, taylorTrimLinearOrdered, Module.Basis.constr_basis,
      Bool.false_eq_true, ite_false, z, u]
  rw [h, map_sum, Finsupp.finsetSum_apply] at hS
  obtain ⟨T, hT, hu⟩ : ∃ T, B.repr Y T ≠ 0 ∧ B.repr (u T) S ≠ 0 := by
    by_contra! hzero
    apply hS
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hT : B.repr Y T = 0
    · simp [hT]
    · have hu : (monomialBasis (taylorJetDim N)).repr (u T) S = 0 := hzero T hT
      simp only [map_smul, Finsupp.smul_apply, hu, smul_zero]
  exact taylorTrimWord_irrelevant_of_even c0 L k _ (by
    simpa only [taylorTrimOrderedBasisWord, List.length_ofFn] using hY T hT) S hu

end TiltedIsing.Impl.Reference.GMT20Parameters
