-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneComparison
public import TiltedIsing.Impl.Reference.PlaneRowsNeutral

/-! # Common labels at the boundary of a one-shell plane shift -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

variable {I J : Fin 2 → Type*}

/-- At the alignment boundary the two native families occupy the two
summands of the word labels, retaining their colors and derivatives. -/
@[expose] def nativePositionSumWordLabels (A : NativePositionWordLabels I)
    (B : NativePositionWordLabels J) : NativePositionWordLabels (fun m => I m ⊕ J m) where
  degree m := Sum.elim (A.degree m) (B.degree m)
  colors m := fun
    | .inl i => A.colors m i
    | .inr j => B.colors m j
  directions m := fun
    | .inl i => A.directions m i
    | .inr j => B.directions m j
  even m := fun
    | .inl i => A.even m i
    | .inr j => B.even m j
  positive m := fun
    | .inl i => A.positive m i
    | .inr j => B.positive m j

/-- Put two signed families in the boundary labels. Taking either argument
zero extends the other family by zero without changing its words. -/
@[expose] noncomputable def nativePositionSumWords
    {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    (U : NativePositionWords A) (V : NativePositionWords B) :
    NativePositionWords (nativePositionSumWordLabels A B) :=
  fun m => fun
    | .inl i => U m i
    | .inr j => V m j

/-- The signed difference of the zero extensions pays exactly the two
masses at the aligned boundary, both evaluated in the same units. -/
theorem nativePositionPlaneFamilyMass_sub_boundaryExtensions
    {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    (U : NativePositionWords A) (V : NativePositionWords B) (m : Fin 2) (κ ρ s r : ℝ) :
    let L := nativePositionSumWordLabels A B
    nativeJetPlaneFamilyMass (L.degree m) κ ρ s r (L.directions m)
      ((nativePositionSumWords U (0 : NativePositionWords B) -
        nativePositionSumWords (0 : NativePositionWords A) V) m) =
      nativeJetPlaneFamilyMass (A.degree m) κ ρ s r (A.directions m) (U m) +
        nativeJetPlaneFamilyMass (B.degree m) κ ρ s r (B.directions m) (V m) := by
  intro L
  let W := nativePositionSumWords U (0 : NativePositionWords B) -
    nativePositionSumWords (0 : NativePositionWords A) V
  let mass (l : I m ⊕ J m) :=
    ENNReal.ofReal (ρ^(L.degree m l) * (Real.sqrt s)^(L.degree m l) *
      s^(ordinaryJetOrder (L.directions m l) + m.val) / s^2) *
    ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(W m l).variation
  change (∑' l, mass l) = _
  rw [Summable.tsum_sum (f := mass) ENNReal.summable ENNReal.summable]
  apply congrArg₂ (· + ·)
  · unfold nativeJetPlaneFamilyMass
    apply tsum_congr
    intro i
    have hi : W m (.inl i) = U m i := sub_zero _
    dsimp only [mass]
    rw [hi]
    rfl
  · unfold nativeJetPlaneFamilyMass
    apply tsum_congr
    intro j
    have hj : W m (.inr j) = -V m j := zero_sub _
    have hVar : (W m (.inr j)).variation = (V m j).variation :=
      (congrArg (fun μ => μ.variation) hj).trans (VectorMeasure.variation_neg (V m j))
    dsimp only [mass]
    rw [hVar]
    rfl

/-- In either zero extension, a Wick row using an opposite-side
boundary label is identically zero as a signed measure. -/
theorem nativePositionBoundaryExtensions_coefficients_zero
    {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    (U : NativePositionWords A) (V : NativePositionWords B)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (k : ℕ) {m : Fin 2} {r : ℕ}
    (p : NativePositionShellTuple (fun n => I n ⊕ J n) m r)
    (v : Fin (r+1)) :
    let L := nativePositionSumWordLabels A B
    let n := nativePositionTupleSector m
    let dirs i := L.directions (n i) (p i)
    ∀ (K : NativePositionRetainedSubset (fun i => L.degree (n i) (p i))
        (fun i => L.colors (n i) (p i))) (d : Fin (r+1) → ℂ) (a : ℂ),
      ((∃ j : J (n v), p v = .inr j) →
        K.coefficient (nativePositionShellGeometryP D g k) 0 dirs nativePositionTupleSource
          (fun i => nativePositionSumWords U (0 : NativePositionWords B) (n i) (p i)) d a = 0) ∧
      ((∃ i : I (n v), p v = .inl i) →
        K.coefficient (nativePositionShellGeometryP D g k) 0 dirs nativePositionTupleSource
          (fun i => nativePositionSumWords (0 : NativePositionWords A) V (n i) (p i)) d a = 0) := by
  intro L n dirs K d a
  constructor
  · rintro ⟨j, hj⟩
    apply K.coefficient_eq_zero_of_exists_zero D g k 0 dirs nativePositionTupleSource _ d a v
    exact (congrArg (fun l => nativePositionSumWords U (0 : NativePositionWords B)
      (n v) l = 0) hj).mpr rfl
  · rintro ⟨i, hi⟩
    apply K.coefficient_eq_zero_of_exists_zero D g k 0 dirs nativePositionTupleSource _ d a v
    exact (congrArg (fun l => nativePositionSumWords (0 : NativePositionWords A) V
      (n v) l = 0) hi).mpr rfl

end TiltedIsing.Impl.Reference.Packet7R1
