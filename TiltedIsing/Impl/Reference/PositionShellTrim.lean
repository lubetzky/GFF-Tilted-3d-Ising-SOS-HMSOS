-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartQuadraticSlopeTrim
public import TiltedIsing.Impl.Reference.SquareChartFirstTrimMasked
public import TiltedIsing.Impl.Reference.SquareChartTrimSectors
public import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily
import Mathlib.Tactic

/-! # Common positive-row Taylor labels for the position shells -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The positive-row Taylor cases. The irrelevant case retains its
incoming measure. A quadratic first loses its constant and slope, a
slope loses its contact, and a quartic or marked bilinear loses its
constant. The field degree and source degree are preserved. -/
inductive NativePositionTrim (f m : ℕ) (dirs : Fin f → List (Fin 2)) : Type where
  | keep (h : 3 ≤ f/2 + (ordinaryJetOrder dirs + m))
  | quadratic (hf : f = 2) (hm : m = 0) (h : ordinaryJetOrder dirs = 0)
  | slope (hf : f = 2) (hm : m = 0) (h : ordinaryJetOrder dirs = 1)
  | quartic (hf : f = 4) (hm : m = 0) (h : ordinaryJetOrder dirs = 0)
  | marked (hf : f = 2) (hm : m = 1) (h : ordinaryJetOrder dirs = 0)

/-- Select the Taylor case using the engineering dimension of the input label. -/
@[expose] noncomputable def nativePositionTrimOfPositive {f m : ℕ}
    (dirs : Fin f → List (Fin 2)) (hf : Even f) (hpos : 0 < f) (hm : m ≤ 1) :
    NativePositionTrim f m dirs :=
  Classical.choice (by
    rcases nativeSquare_positiveTrim_cases (k := ordinaryJetOrder dirs) hf hpos hm with
      h | ⟨hf, hm, h⟩ | ⟨hf, hm, h⟩ | ⟨hf, hm, h⟩ | ⟨hf, hm, h⟩
    · exact ⟨.keep h⟩
    · exact ⟨.quadratic hf hm h⟩
    · exact ⟨.slope hf hm h⟩
    · exact ⟨.quartic hf hm h⟩
    · exact ⟨.marked hf hm h⟩)

/-- The same finite branch labels are used in both geometries. -/
@[expose] def NativePositionTrim.Branch {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) : Type :=
  match trim with
  | .keep _ => Unit
  | .quadratic .. => Fin 2 × Fin 2
  | .slope .. => Fin 2
  | .quartic .. | .marked .. => Fin f × Fin 2

instance nativePositionTrimBranchFintype {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) : Fintype trim.Branch := by
  cases trim <;> unfold NativePositionTrim.Branch <;> infer_instance

/-- The derivatives on an outgoing Taylor branch. -/
@[expose] def NativePositionTrim.directions {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) : trim.Branch → Fin f → List (Fin 2) :=
  match trim with
  | .keep _ => fun _ => dirs
  | .quadratic hf _ _ => fun k i => nativeSquareQuadraticDirs k (Fin.cast hf i)
  | .slope hf _ _ => by
      subst f
      exact nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1)
  | .quartic .. | .marked .. => nativeSquareFirstTrimDirs

/-- Data for the signed Taylor expansion at a field or source pin. In the
first-order cases the torus uses a coherent lift of all slots. -/
structure NativePositionTrimGeometry where
  quadraticReanchor :
    VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ →+
      VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ
  quadraticDisplacement : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℝ × ℝ
  firstLift : ∀ {f m : ℕ}, (Fin f ⊕ Fin m) → ((Fin f ⊕ Fin m) → ℝ × ℝ) →
    (Fin f ⊕ Fin m) → ℝ × ℝ
  firstSigned : ∀ {f m : ℕ}, (Fin f ⊕ Fin m) →
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ →+
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ

/-- Ordinary relative positions and unit phase for the plane trim. -/
@[expose] noncomputable def nativePositionTrimGeometryP : NativePositionTrimGeometry where
  quadraticReanchor := VectorMeasure.mapGm (referenceUV_reanchor (.inl 0))
  quadraticDisplacement x := x (.inl 1)
  firstLift := referenceUV_reanchor
  firstSigned _ := AddMonoidHom.id _

/-- The square-chart trim uses the wrapped displacement for a single
moving field and the scaled coherent lift for the first-order Taylor
expansion with several slots. -/
@[expose] noncomputable def nativePositionTrimGeometryT (T r : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) : NativePositionTrimGeometry where
  quadraticReanchor := referenceUV_wrappedCoefficientReanchor T (.inl 0)
  quadraticDisplacement := nativeSquareQuadraticDisplacement T
  firstLift pin := (exists_nativeJet_scaledCoherentLift T r hr pin).choose
  firstSigned pin := nativePositionFirstSigned T pin
    (exists_nativeJet_scaledCoherentLift T r hr pin).choose

/-- The first-order subtraction uses the contact and the Taylor branches
of the same signed measure. -/
@[expose] noncomputable def nativePositionTrimFirstContact {f m : ℕ}
    (geometry : NativePositionTrimGeometry) (pin : Fin f ⊕ Fin m)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : ℂ :=
  (geometry.firstSigned pin U) Set.univ

/-- Apply the common trim to a raw positive row, keeping the positions
of the Taylor segment in the output measure. -/
@[expose] noncomputable def NativePositionTrim.measure {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (geometry : NativePositionTrimGeometry)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    trim.Branch → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ :=
  match trim with
  | .keep _ => fun _ => U
  | .quadratic hf hm _ => by
      subst f m
      exact fun k => nativePositionQuadraticTaylorRow
        geometry.quadraticReanchor geometry.quadraticDisplacement 1
        (fun v => nativePositionQuadraticComponent v k.1 * nativePositionQuadraticComponent v k.2) U
  | .slope hf hm _ => by
      subst f m
      exact fun k => nativePositionQuadraticTaylorRow
        geometry.quadraticReanchor geometry.quadraticDisplacement 0
        (fun v => nativePositionQuadraticComponent v k) U
  | .quartic hf _ _ =>
      let pin : Fin f ⊕ Fin m := .inl (Fin.cast hf.symm 0)
      nativePositionFirstTaylorRow (geometry.firstLift pin) (geometry.firstSigned pin U)
  | .marked _ hm _ =>
      let pin : Fin f ⊕ Fin m := .inr (Fin.cast hm.symm 0)
      nativePositionFirstTaylorRow (geometry.firstLift pin) (geometry.firstSigned pin U)

/-- Every output of the common Taylor trim is irrelevant in its source sector. -/
theorem NativePositionTrim.irrelevant {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (k : trim.Branch) :
    3 ≤ f/2 + (ordinaryJetOrder (trim.directions k) + m) := by
  cases trim with
  | keep h => exact h
  | quadratic hf hm h =>
      subst f m
      simp [NativePositionTrim.directions, nativeSquareQuadraticDirs, ordinaryJetOrder,
        Fin.sum_univ_two]
  | slope hf hm h =>
      subst f m
      change Fin 2 at k
      change 3 ≤ 2/2 + (ordinaryJetOrder (nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1) k) + 0)
      simp only [ordinaryJetOrder, Fin.sum_univ_two] at h ⊢
      change 3 ≤ 1 + ((dirs 0).length + ((k :: dirs 1).length) + 0)
      rw [List.length_cons]
      omega
  | quartic hf hm h =>
      subst f m
      have hOrder : ordinaryJetOrder (nativeSquareFirstTrimDirs k) = 1 := by
        classical
        simp [ordinaryJetOrder, nativeSquareFirstTrimDirs, apply_ite]
      change 3 ≤ 4/2 + (ordinaryJetOrder (nativeSquareFirstTrimDirs k) + 0)
      omega
  | marked hf hm h =>
      subst f m
      have hOrder : ordinaryJetOrder (nativeSquareFirstTrimDirs k) = 1 := by
        classical
        simp [ordinaryJetOrder, nativeSquareFirstTrimDirs, apply_ite]
      change 3 ≤ 2/2 + (ordinaryJetOrder (nativeSquareFirstTrimDirs k) + 1)
      omega

/-- Common output labels for a family of pretrim rows. The parent label
retains the original field types and the branch supplies the derivatives. -/
abbrev NativePositionTrimFamilyLabel {I : Type*} {f : I → ℕ} {m : ℕ}
    {dirs : ∀ i, Fin (f i) → List (Fin 2)} (trim : ∀ i, NativePositionTrim (f i) m (dirs i)) :=
  Σ i, (trim i).Branch

/-- Trim each signed measure in a labelled family and apply the outgoing
field normalization once at each field degree. -/
@[expose] noncomputable def nativePositionTrimFamily {I : Type*} {f : I → ℕ} {m : ℕ}
    {dirs : ∀ i, Fin (f i) → List (Fin 2)} (trim : ∀ i, NativePositionTrim (f i) m (dirs i))
    (geometry : NativePositionTrimGeometry) (ζ : ℂ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (k : NativePositionTrimFamilyLabel trim) :
    VectorMeasure ((Fin (f k.1) ⊕ Fin m) → ℝ × ℝ) ℂ :=
  (ζ⁻¹ ^ (f k.1 / 2)) • (trim k.1).measure geometry (U k.1) k.2

end TiltedIsing.Impl.Reference.Packet7R1
