-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledTreeLift
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import all TiltedIsing.Impl.RG.ReferenceUVSteinerTuples
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic

/-! # Measurable coherent lifts for quartic continuum trimming -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Select planar representatives from a countable family of period
images. This gives the homotopy to the pinned contact a spatial bound
in terms of the original torus tree, including tuples across a seam. -/
theorem exists_measurableOrdinarySteinerTuple_lift
    {I : Type*} [Fintype I] (T : ℝ) [Fact (0 < T)] (pin : I)
    (ε : ℝ) (hε : 0 < ε) :
    let q (x : I → ℝ × ℝ) (i : I) := referenceUV_relativeTorusPositions T pin x i
    ∃ u : (I → ℝ × ℝ) → (I → ℝ × ℝ), Measurable u ∧
      (∀ x, u x pin = 0) ∧
      (∀ x i, referenceUV_toSquareTorus T (u x i) = q x i) ∧
      (∀ x, referenceUV_steinerLength (Finset.univ.image (u x)) <
        referenceUV_steinerLength (Finset.univ.image (q x)) + ε) ∧
      ∀ x, referenceUV_steinerLength (Finset.univ.image (referenceUV_wrapReanchor T pin x)) <
        referenceUV_steinerLength (Finset.univ.image (q x)) + ε →
        u x = referenceUV_wrapReanchor T pin x := by
  classical
  intro q
  letI : Nonempty I := ⟨pin⟩
  letI : Encodable (I → ℤ × ℤ) := Encodable.ofCountable _
  let A : ℕ → (I → ℤ × ℤ)
    | 0 => 0
    | n+1 => (Encodable.decode (α := I → ℤ × ℤ) n).getD 0
  let U (n : ℕ) (x : I → ℝ × ℝ) (i : I) :=
    referenceUV_wrapReanchor T pin x i + referenceUV_imageDisplacement T (A n i)
  let ok (n : ℕ) (x : I → ℝ × ℝ) :=
    U n x pin = 0 ∧ referenceUV_steinerLength (Finset.univ.image (U n x)) <
      referenceUV_steinerLength (Finset.univ.image (q x)) + ε
  have hQ (x : I → ℝ × ℝ) (n : ℕ) (i : I) :
      referenceUV_toSquareTorus T (U n x i) = q x i := by
    unfold U
    rw [referenceUV_toSquareTorus_add_image]
    exact referenceUV_squareCellLift_quotient T _
  have hU (n : ℕ) : Measurable (U n) :=
    Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp (referenceUV_wrapReanchor_measurable T pin)).add_const _
  have hq : Measurable q := referenceUV_relativeTorusPositions_measurable T pin
  have hOk (n : ℕ) : MeasurableSet {x | ok n x} :=
    (((measurable_pi_apply pin).comp (hU n)) (measurableSet_singleton 0)).inter
      (measurableSet_lt (continuous_length_tuple.measurable.comp (hU n))
        ((continuous_length_tuple.measurable.comp hq).add_const ε))
  have hex (x : I → ℝ × ℝ) : ∃ n, ok n x := by
    obtain ⟨y, hy, hqy, hl⟩ := exists_ordinarySteinerTuple_lift T (q x) pin ε hε
    have hq0 : q x pin = 0 := by
      change referenceUV_toSquareTorus T (x pin - x pin) = 0
      rw [sub_self]
      rfl
    let a (i : I) := referenceUV_liftImageIndex T (referenceUV_wrapReanchor T pin x i) (y i)
    obtain ⟨n, hn⟩ := Encodable.surjective_decode_getD (I → ℤ × ℤ) 0 a
    have hUeq : U (n+1) x = y := by
      funext i
      change referenceUV_wrapReanchor T pin x i + referenceUV_imageDisplacement T (A (n+1) i) = y i
      rw [show A (n+1) = a from hn]
      apply (referenceUV_add_image_of_quotient_eq T _ _ _).symm
      rw [hqy, hq0, sub_zero]
      exact (referenceUV_squareCellLift_quotient T _).symm
    exact ⟨n+1, by simpa only [ok, hUeq] using And.intro hy hl⟩
  refine ⟨fun x => U (Nat.find (hex x)) x, Measurable.find hU hOk hex,
    fun x => (Nat.find_spec (hex x)).1, fun x i => hQ x _ i,
    fun x => (Nat.find_spec (hex x)).2, ?_⟩
  intro x hx
  have hU₀ : U 0 x = referenceUV_wrapReanchor T pin x := by
    funext i
    simp [U, A, referenceUV_imageDisplacement]
  have hpin₀ : referenceUV_wrapReanchor T pin x pin = 0 := by
    change referenceUV_squareCellLift T (referenceUV_toSquareTorus T (x pin - x pin)) = 0
    rw [sub_self]
    exact referenceUV_squareCellLift_zero T
  have hOk₀ : ok 0 x := by
    simpa only [ok, hU₀] using And.intro hpin₀ hx
  have hn : Nat.find (hex x) = 0 := Nat.le_zero.mp (Nat.find_min' (hex x) hOk₀)
  change U (Nat.find (hex x)) x = referenceUV_wrapReanchor T pin x
  rwa [hn]

end TiltedIsing.Impl.Reference.Packet7R1
