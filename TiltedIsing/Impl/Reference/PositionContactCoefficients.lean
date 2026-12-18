-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellAssembly
import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import Mathlib.Tactic

/-! # Signed Taylor contact coefficients in the shared position chart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Ordinary local words have two fields with at most one derivative,
or four fields without derivatives. A marked local word has two fields
and no derivatives. Ordered colors are retained in all three cases. -/
@[expose] def NativePositionLocalLabel : Fin 2 → Type :=
  Fin.cases (((Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) ⊕ (Fin 4 → Bool × Bool))
    (fun _ => Fin 2 → Bool × Bool)

instance nativePositionLocalLabelFintype (m : Fin 2) : Fintype (NativePositionLocalLabel m) :=
  Fin.cases (motive := fun n => Fintype (NativePositionLocalLabel n))
    (show Fintype (((Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) ⊕ (Fin 4 → Bool × Bool)) from
      inferInstance)
    (fun _ => show Fintype (Fin 2 → Bool × Bool) from inferInstance) m

/-- The directions of a quadratic contact with one derivative on the
specified field and along the specified coordinate. -/
@[expose] def nativePositionQuadraticContactDirs
    (slope : Option (Fin 2 × Fin 2)) (i : Fin 2) : List (Fin 2) :=
  match slope with
  | none => []
  | some (field, axis) => if i = field then [axis] else []

/-- The coincident quadratic term uses the same signed reanchoring as
the quadratic Taylor remainder. -/
@[expose] noncomputable def nativePositionQuadraticContact
    (geometry : NativePositionTrimGeometry)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) : ℂ :=
  geometry.quadraticReanchor U Set.univ

/-- The slope removed from a bare quadratic is the signed first
moment of its moving field, in the coordinates of the Taylor branch. -/
@[expose] noncomputable def nativePositionQuadraticSlopeContact
    (geometry : NativePositionTrimGeometry)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) (axis : Fin 2) : ℂ :=
  ∫ᵛ x, (nativePositionQuadraticComponent (geometry.quadraticDisplacement x) axis : ℂ)
    ∂[ContinuousLinearMap.mul ℝ ℂ; geometry.quadraticReanchor U]

/-- Exterior degree of an ordered local contact. -/
@[expose] def nativePositionLocalDegree : (m : Fin 2) → NativePositionLocalLabel m → ℕ :=
  Fin.cases (motive := fun m => NativePositionLocalLabel m → ℕ)
    (Sum.elim (fun _ => 2) (fun _ => 4)) (fun _ _ => 2)

/-- The finite ordered contact labels use the same word convention as
the retained position rows. -/
@[expose] def nativePositionLocalWordLabels : NativePositionWordLabels NativePositionLocalLabel where
  degree := nativePositionLocalDegree
  colors :=
    Fin.cases (motive := fun m => (l : NativePositionLocalLabel m) →
      Fin (nativePositionLocalDegree m l) → Bool × Bool)
      (fun l => match l with
        | .inl (β, _) => β
        | .inr β => β)
      (fun _ β => β)
  directions :=
    Fin.cases (motive := fun m => (l : NativePositionLocalLabel m) →
      Fin (nativePositionLocalDegree m l) → List (Fin 2))
      (fun l => match l with
        | .inl (_, slope) => nativePositionQuadraticContactDirs slope
        | .inr _ => fun _ => [])
      (fun _ _ _ => [])
  even :=
    Fin.cases (motive := fun m => (l : NativePositionLocalLabel m) →
      Even (nativePositionLocalDegree m l))
      (fun l => match l with
        | .inl _ => even_two
        | .inr _ => ⟨2, rfl⟩)
      (fun _ _ => even_two)
  positive :=
    Fin.cases (motive := fun m => (l : NativePositionLocalLabel m) →
      0 < nativePositionLocalDegree m l)
      (fun l => match l with
        | .inl _ => Nat.zero_lt_two
        | .inr _ => Nat.succ_pos 3)
      (fun _ _ => Nat.zero_lt_two)

/-- Taylor coefficients removed from one normalized positive row.
The output retains the ordered derivative slots. Both geometries use
the same extraction with their own signed reanchoring. -/
@[expose] noncomputable def NativePositionTrim.contactAmplitudes
    {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (geometry : NativePositionTrimGeometry)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    List ((Fin f → List (Fin 2)) × ℂ) := by
  cases trim with
  | keep => exact []
  | quadratic hf hm _ =>
    subst f m
    exact [(nativePositionQuadraticContactDirs none, nativePositionQuadraticContact geometry U),
      (nativePositionQuadraticContactDirs (some (1, 0)), nativePositionQuadraticSlopeContact geometry U 0),
      (nativePositionQuadraticContactDirs (some (1, 1)), nativePositionQuadraticSlopeContact geometry U 1)]
  | slope hf hm _ =>
    subst f m
    exact [(dirs, nativePositionQuadraticContact geometry U)]
  | quartic hf _ _ =>
    exact [(fun _ => [], nativePositionTrimFirstContact geometry (.inl (Fin.cast hf.symm 0)) U)]
  | marked _ hm _ =>
    exact [(fun _ => [], nativePositionTrimFirstContact geometry (.inr (Fin.cast hm.symm 0)) U)]

/-- A coincident signed atom restores the same Haar area as a pinned
row, including when the atom carries a derivative. -/
theorem nativePositionContactAtom_coord
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (u : Finset (Fin (4 * irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)) (b : ℂ) :
    let read := (basis _).coord u
    read (nativeSuccessorPairedJetWord c L T a β dirs
      (VectorMeasure.dirac (0 : (Fin f ⊕ Fin m) → ℝ × ℝ) b)) =
      (T : ℂ)^2 * (nativeOrdinaryLabelledRetainedRead c L T a read β
        (fun i => (dirs i).map ![(1,0),(0,1)]) 0 * b) := by
  intro read
  rw [coord_nativeSuccessorPairedJetWord, nativeSuccessorPairedJetCoord_eq_area_mul_pinned
    c L T a u β dirs _ (nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral
      c L T a u hNeutral f β _)]
  simp only [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply']
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
