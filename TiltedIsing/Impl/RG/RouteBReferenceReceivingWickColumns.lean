-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
public import TiltedIsing.Impl.Reference.NativeColumnSeedLabels
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryLabels
import TiltedIsing.Impl.Reference.PositionShellFinite
import Mathlib.Logic.Equiv.Sum

/-! # Rooted Wick indices for the two marked receiving columns -/

public section

open MeasureTheory
open TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.Packet7R1

universe u

private def rootedWickIndex {I : Fin 2 → Type u} (L : NativePositionWordLabels I)
    (r : ℕ) (p : I 1 × (Fin r → I 0)) : Type :=
  let t := nativePositionRootedTupleEquiv (I := I) 1 r p
  {K : NativePositionRetainedSubset (fun k => L.degree _ (t k))
    (fun k => L.colors _ (t k)) // 0 < K.pairs}

private def rootedWickIndexEquiv {I : Fin 2 → Type u} (L : NativePositionWordLabels I) :
    (Σ r : ℕ, Σ p : I 1 × (Fin r → I 0), rootedWickIndex L r p) ≃
      NativePositionMarkedWickIndex L :=
  let F (r : ℕ) (t : NativePositionShellTuple I 1 r) :=
    {K : NativePositionRetainedSubset (fun k => L.degree _ (t k))
      (fun k => L.colors _ (t k)) // 0 < K.pairs}
  (Equiv.sigmaCongrRight fun r =>
    Equiv.sigmaCongr (β₂ := F r) (nativePositionRootedTupleEquiv (I := I) 1 r)
      fun _ => Equiv.refl _).trans (Equiv.sigmaAssoc F).symm

private theorem rootedWickIndex_eq_of_words
    {I J : Fin 2 → Type u} (L : NativePositionWordLabels I) (R : NativePositionWordLabels J)
    (r : ℕ) (p : I 1 × (Fin r → I 0)) (q : J 1 × (Fin r → J 0)) :
    let t := nativePositionRootedTupleEquiv (I := I) 1 r p
    let s := nativePositionRootedTupleEquiv (I := J) 1 r q
    (∀ k, L.degree _ (t k) = R.degree _ (s k)) →
    (∀ k, HEq (L.colors _ (t k)) (R.colors _ (s k))) →
    rootedWickIndex L r p = rootedWickIndex R r q := by
  intro t s hDeg hCol
  let words (Ldeg : Fin (r+1) → ℕ) := ∀ k, Fin (Ldeg k) → Bool × Bool
  have h (d e : Fin (r+1) → ℕ) (col : words d) (col' : words e)
      (hd : d = e) (hc : ∀ k, HEq (col k) (col' k)) :
      (⟨d, col⟩ : Sigma words) = ⟨e, col'⟩ := by
    subst e
    rw [show col' = col from funext fun k => (eq_of_heq (hc k)).symm]
  exact congrArg (fun x : Sigma words =>
    {K : NativePositionRetainedSubset x.1 x.2 // 0 < K.pairs})
      (h _ _ _ _ (funext hDeg) hCol)

private theorem rootedWickIndexColumnLeftTypes
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
    (R : NativePositionWordLabels K) (r : ℕ) (p : J 1 × (Fin r → I 0)) :
    rootedWickIndex (nativeColumnLabels O (nativePositionSumWordLabels L R)) r (.inl p.1, p.2) =
      rootedWickIndex (nativeColumnLabels O L) r p := by
  apply rootedWickIndex_eq_of_words <;> intro k <;> cases k using Fin.cases <;> rfl

private def rootedWickIndexColumnLeft
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
    (R : NativePositionWordLabels K) (r : ℕ) (p : J 1 × (Fin r → I 0)) :
    rootedWickIndex (nativeColumnLabels O (nativePositionSumWordLabels L R)) r (.inl p.1, p.2) ≃
      rootedWickIndex (nativeColumnLabels O L) r p :=
  Equiv.cast (rootedWickIndexColumnLeftTypes O L R r p)

private theorem rootedWickIndexColumnRightTypes
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
    (R : NativePositionWordLabels K) (r : ℕ) (p : K 1 × (Fin r → I 0)) :
    rootedWickIndex (nativeColumnLabels O (nativePositionSumWordLabels L R)) r (.inr p.1, p.2) =
      rootedWickIndex (nativeColumnLabels O R) r p := by
  apply rootedWickIndex_eq_of_words <;> intro k <;> cases k using Fin.cases <;> rfl

private def rootedWickIndexColumnRight
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
    (R : NativePositionWordLabels K) (r : ℕ) (p : K 1 × (Fin r → I 0)) :
    rootedWickIndex (nativeColumnLabels O (nativePositionSumWordLabels L R)) r (.inr p.1, p.2) ≃
      rootedWickIndex (nativeColumnLabels O R) r p :=
  Equiv.cast (rootedWickIndexColumnRightTypes O L R r p)

private def rootedWickIndexColumns
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
    (R : NativePositionWordLabels K) (r : ℕ) :
    (Σ p : (J 1 ⊕ K 1) × (Fin r → I 0),
      rootedWickIndex (nativeColumnLabels O (nativePositionSumWordLabels L R)) r p) ≃
    (Σ p : J 1 × (Fin r → I 0), rootedWickIndex (nativeColumnLabels O L) r p) ⊕
    (Σ p : K 1 × (Fin r → I 0), rootedWickIndex (nativeColumnLabels O R) r p) where
  toFun
    | ⟨⟨.inl l, o⟩, a⟩ => .inl ⟨(l, o), rootedWickIndexColumnLeft O L R r (l, o) a⟩
    | ⟨⟨.inr l, o⟩, a⟩ => .inr ⟨(l, o), rootedWickIndexColumnRight O L R r (l, o) a⟩
  invFun
    | .inl ⟨p, a⟩ => ⟨(.inl p.1, p.2), (rootedWickIndexColumnLeft O L R r p).symm a⟩
    | .inr ⟨p, a⟩ => ⟨(.inr p.1, p.2), (rootedWickIndexColumnRight O L R r p).symm a⟩
  left_inv := by
    rintro ⟨⟨l | l, o⟩, a⟩
    · exact congrArg (Sigma.mk (Sum.inl (β := K 1) l, o)) ((rootedWickIndexColumnLeft O L R r (l, o)).symm_apply_apply a)
    · exact congrArg (Sigma.mk (Sum.inr (α := J 1) l, o)) ((rootedWickIndexColumnRight O L R r (l, o)).symm_apply_apply a)
  right_inv := by
    rintro (⟨⟨l,o⟩,a⟩ | ⟨⟨l,o⟩,a⟩)
    · exact congrArg (Sum.inl ∘ Sigma.mk (l, o)) ((rootedWickIndexColumnLeft O L R r (l, o)).apply_symm_apply a)
    · exact congrArg (Sum.inr ∘ Sigma.mk (l, o)) ((rootedWickIndexColumnRight O L R r (l, o)).apply_symm_apply a)

/-- Both marked columns share the ordinary tuple tail. The equivalence
assigns each full Wick index to the column of its root and carries its
properly contracted retained subset along the ordered word equality. -/
noncomputable def routeBMarkedWickIndex_join_nativeColumns
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
    (R : NativePositionWordLabels K) :
    NativePositionMarkedWickIndex (nativeColumnLabels O (nativePositionSumWordLabels L R)) ≃
      NativePositionMarkedWickIndex (nativeColumnLabels O L) ⊕
        NativePositionMarkedWickIndex (nativeColumnLabels O R) :=
  (rootedWickIndexEquiv _).symm.trans
    ((Equiv.sigmaCongrRight (rootedWickIndexColumns O L R)).trans
      ((Equiv.sigmaSumDistrib _ _).trans
        (Equiv.sumCongr (rootedWickIndexEquiv (nativeColumnLabels O L))
          (rootedWickIndexEquiv (nativeColumnLabels O R)))))

/-- A test of the complete untrimmed one-source coefficient in its native units. -/
abbrev RouteBMarkedWickTest (M : Type*) :=
  ∀ d, (Fin d → Bool × Bool) → (Fin d → List (Fin 2)) →
    VectorMeasure ((Fin d ⊕ Fin 1) → ℝ × ℝ) ℂ → M

/-- Apply a test to a Wick coefficient with its ordered fields and derivative lists. -/
@[expose] noncomputable def routeBTestMarkedWick
    {I : Fin 2 → Type u} (L : NativePositionWordLabels I) (U : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {M : Type*} (test : RouteBMarkedWickTest M) (a : NativePositionMarkedWickIndex L) : M :=
  test (nativePositionMarkedUntrimmedDegree L (.inr a))
    (nativePositionMarkedUntrimmedColors L (.inr a))
    (nativePositionMarkedUntrimmedDirections L (.inr a))
    (nativePositionMarkedUntrimmedRows L D g j U (.inr a))

private theorem rootedWickTest_eq_of_words
    {I J : Fin 2 → Type u} (L : NativePositionWordLabels I) (R : NativePositionWordLabels J)
    (U : NativePositionWords L) (V : NativePositionWords R)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j r : ℕ)
    {M : Type*} (test : RouteBMarkedWickTest M)
    (p : I 1 × (Fin r → I 0)) (q : J 1 × (Fin r → J 0)) :
    let t := nativePositionRootedTupleEquiv (I := I) 1 r p
    let s := nativePositionRootedTupleEquiv (I := J) 1 r q
    (∀ k, L.degree _ (t k) = R.degree _ (s k)) →
    (∀ k, HEq (L.colors _ (t k)) (R.colors _ (s k))) →
    (∀ k, HEq (L.directions _ (t k)) (R.directions _ (s k))) →
    (∀ k, HEq (U _ (t k)) (V _ (s k))) →
    ∀ (h : rootedWickIndex L r p = rootedWickIndex R r q) (a : rootedWickIndex L r p),
      routeBTestMarkedWick L U D g j test ⟨⟨r,t⟩,a⟩ =
        routeBTestMarkedWick R V D g j test ⟨⟨r,s⟩,cast h a⟩ := by
  intro t s hDeg hCol hDirs hWords h a
  let src (k : Fin (r+1)) := (nativePositionTupleSector 1 k).val
  let Subset (d : Fin (r+1) → ℕ) (col : ∀ k, Fin (d k) → Bool × Bool) :=
    {K : NativePositionRetainedSubset d col // 0 < K.pairs}
  let eval (d : Fin (r+1) → ℕ) (col : ∀ k, Fin (d k) → Bool × Bool)
      (dirs : ∀ k, Fin (d k) → List (Fin 2))
      (W : ∀ k, VectorMeasure ((Fin (d k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      (a : Subset d col) :=
    test a.val.degree a.val.colors (a.val.directions dirs)
      (a.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
        (nativePositionTupleSource (m := 1) (r := r)) W
        (fun k => if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹) 1)
  have hEval (d e : Fin (r+1) → ℕ)
      (col : ∀ k, Fin (d k) → Bool × Bool) (col' : ∀ k, Fin (e k) → Bool × Bool)
      (dirs : ∀ k, Fin (d k) → List (Fin 2)) (dirs' : ∀ k, Fin (e k) → List (Fin 2))
      (W : ∀ k, VectorMeasure ((Fin (d k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      (W' : ∀ k, VectorMeasure ((Fin (e k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      (hd : d = e) (hc : ∀ k, HEq (col k) (col' k))
      (hs : ∀ k, HEq (dirs k) (dirs' k)) (hu : ∀ k, HEq (W k) (W' k))
      (h : Subset d col = Subset e col') (a : Subset d col) :
      eval d col dirs W a = eval e col' dirs' W' (cast h a) := by
    subst e
    have hc' : col' = col := funext fun k => (eq_of_heq (hc k)).symm
    subst col'
    rw [show dirs' = dirs from funext fun k => (eq_of_heq (hs k)).symm,
      show W' = W from funext fun k => (eq_of_heq (hu k)).symm]
    rfl
  exact hEval _ _ _ _ _ _ _ _ (funext hDeg) hCol hDirs hWords h a

/-- The entire coefficient reindexes with its marked root. The two
tests may impose different weights on the two marked columns. -/
theorem routeBTestMarkedWick_join_nativeColumns
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
    (R : NativePositionWordLabels K)
    (U : ∀ l : I 0, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : NativePositionWords L) (W : NativePositionWords R)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {M : Type*} (left right : RouteBMarkedWickTest M) :
    let S := nativePositionSumWordLabels L R
    let H := nativeColumnLabels O S
    let F := nativeColumnWords O S U (nativePositionSumWords V W 1)
    ∀ a : NativePositionMarkedWickIndex H,
      routeBTestMarkedWick H F D g j ((a.1.2 0).elim (fun _ => left) (fun _ => right)) a =
        (routeBMarkedWickIndex_join_nativeColumns O L R a).elim
          (routeBTestMarkedWick (nativeColumnLabels O L) (nativeColumnWords O L U (V 1)) D g j left)
          (routeBTestMarkedWick (nativeColumnLabels O R) (nativeColumnWords O R U (W 1)) D g j right) := by
  intro S H F a
  let E := rootedWickIndexEquiv H
  let split := (Equiv.sigmaCongrRight (rootedWickIndexColumns O L R)).trans
    ((Equiv.sigmaSumDistrib _ _).trans
      (Equiv.sumCongr (rootedWickIndexEquiv (nativeColumnLabels O L))
        (rootedWickIndexEquiv (nativeColumnLabels O R))))
  obtain ⟨q, rfl⟩ := E.surjective a
  have hIndex : routeBMarkedWickIndex_join_nativeColumns O L R (E q) = split q :=
    congrArg split (E.symm_apply_apply q)
  rw [hIndex]
  rcases q with ⟨r,⟨l | l,o⟩, a⟩
  · let testEq := rootedWickTest_eq_of_words H (nativeColumnLabels O L)
      F (nativeColumnWords O L U (V 1)) D g j r left (.inl l,o) (l,o)
      (by intro k; cases k using Fin.cases <;> rfl)
      (by intro k; cases k using Fin.cases <;> rfl)
      (by intro k; cases k using Fin.cases <;> rfl)
      (by intro k; cases k using Fin.cases <;> rfl)
      (rootedWickIndexColumnLeftTypes O L R r (l,o)) a
    exact testEq
  · let testEq := rootedWickTest_eq_of_words H (nativeColumnLabels O R)
      F (nativeColumnWords O R U (W 1)) D g j r right (.inr l,o) (l,o)
      (by intro k; cases k using Fin.cases <;> rfl)
      (by intro k; cases k using Fin.cases <;> rfl)
      (by intro k; cases k using Fin.cases <;> rfl)
      (by intro k; cases k using Fin.cases <;> rfl)
      (rootedWickIndexColumnRightTypes O L R r (l,o)) a
    exact testEq

/-- Reassemble the tested complete Wick sum on the two columns. This
also applies to nonnegative variation tests with values in `ℝ≥0∞`. -/
theorem routeBTestMarkedWick_hasSum_join_nativeColumns
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
    (R : NativePositionWordLabels K)
    (U : ∀ l : I 0, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : NativePositionWords L) (W : NativePositionWords R)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (left right : RouteBMarkedWickTest M) {x y : M}
    (hL : HasSum (routeBTestMarkedWick (nativeColumnLabels O L)
      (nativeColumnWords O L U (V 1)) D g j left) x)
    (hR : HasSum (routeBTestMarkedWick (nativeColumnLabels O R)
      (nativeColumnWords O R U (W 1)) D g j right) y) :
    let S := nativePositionSumWordLabels L R
    let H := nativeColumnLabels O S
    let F := nativeColumnWords O S U (nativePositionSumWords V W 1)
    HasSum (fun a : NativePositionMarkedWickIndex H =>
      routeBTestMarkedWick H F D g j ((a.1.2 0).elim (fun _ => left) (fun _ => right)) a) (x+y) := by
  intro S H F
  let P := nativeColumnLabels O L
  let Q := nativeColumnLabels O R
  let f : NativePositionMarkedWickIndex P ⊕ NativePositionMarkedWickIndex Q → M :=
    Sum.elim (routeBTestMarkedWick P (nativeColumnWords O L U (V 1)) D g j left)
      (routeBTestMarkedWick Q (nativeColumnWords O R U (W 1)) D g j right)
  have hf : HasSum f (x+y) := HasSum.sum (f := f) hL hR
  let E := routeBMarkedWickIndex_join_nativeColumns O L R
  have h : HasSum (f ∘ E) (x+y) := E.hasSum_iff.mpr hf
  refine h.congr_fun fun a => ?_
  exact routeBTestMarkedWick_join_nativeColumns O L R U V W D g j left right a

end TiltedIsing.Impl.Reference.Packet7R1
