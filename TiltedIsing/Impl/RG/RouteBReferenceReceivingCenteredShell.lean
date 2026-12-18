-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingWickCentered
import TiltedIsing.Impl.Reference.W4MarkedPlaneSize
import TiltedIsing.Impl.Reference.W4MarkedConservedSumsAssembly

/-! # Centered tests of the native marked receiving shell -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem markedTrimBranchSum_eq_centeredTest
    (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
    (col : ∀ l, Fin (deg l) → Bool × Bool) (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (M : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (trim : ∀ l, NativePositionTrim (deg l) 1 (dirs l))
    (n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ)
    (hcons : ∑ k, infraredPhysicalMomenta D.shell.p β p k = 0)
    (l : I) (hNeutral : PlaneFlavourNeutral D (col l) ∨ M l = 0)
    (hMoment : ∀ k : Fin (deg l), Integrable
      (fun x : (Fin (deg l) ⊕ Fin 1) → ℝ × ℝ => ‖x (.inl k) - x (Sum.inr 0)‖)
      (M l).variation) :
    (∑ b : (trim l).Branch,
      planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim)
        (n+2) ⟨l,b⟩ β p) =
      routeBMarkedWickCenteredTest D n β p (deg l) (col l) (dirs l) (M l) := by
  let _ : IsFiniteMeasure (M l).variation := complexMeasure_isFiniteMeasure_variation _
  rw [planeLabelTerm_markedTrim_sum_of_neutral_or_zero D deg col dirs M trim
    (n+2) l β p hcons hNeutral hMoment]
  cases n with
  | zero =>
    rw [← markedTrimLoc_eq_planeLabelTerm_zero D deg col dirs M trim β l]
    rfl
  | succ n =>
    rw [markedTrimLoc_eq_zero_of_ne_two D deg col dirs M trim (n+1+2) (by omega) l β]
    rfl

private theorem centeredShell_hasSum_iff_trimBranches
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (U : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j N : ℕ)
    (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) (z : ℂ) :
    let A := nativePositionShellWordLabels L nativePositionLocalWordLabels
    let deg := nativePositionMarkedUntrimmedDegree L
    let col := nativePositionMarkedUntrimmedColors L
    let dirs := nativePositionMarkedUntrimmedDirections L
    let M := nativePositionMarkedUntrimmedRows L D g j U
    let trim := nativePositionMarkedUntrimmedTrim L
    HasSum (fun l => planeLabelTerm D (A.degree 1) (A.colors 1) (A.directions 1)
      (markedPush (A.degree 1) (nativePositionShellRowsP L nativePositionLocalWordLabels
        D g j U (fun _ _ => 0) 1)) N l β p) z ↔
    HasSum (fun x : MarkedTrimLabel deg dirs trim =>
      planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) N x β p) z := by
  intro A deg col dirs M trim
  let E := nativePositionMarkedShellEquiv L (C := NativePositionLocalLabel)
  let read := fun l => planeLabelTerm D (A.degree 1) (A.colors 1) (A.directions 1)
    (markedPush (A.degree 1) (nativePositionShellRowsP L nativePositionLocalWordLabels
      D g j U (fun _ _ => 0) 1)) N l β p
  let i := fun l => E (.inl l)
  have hi : Function.Injective i := E.injective.comp Sum.inl_injective
  have hoff : ∀ l ∉ Set.range i, read l = 0 := by
    intro l hl
    obtain ⟨l, rfl⟩ := E.surjective l
    rcases l with l | l
    · exact (hl ⟨l, rfl⟩).elim
    · exact planeLabelTerm_marked_contact L nativePositionLocalWordLabels D g j U
        (fun _ _ => 0) (fun _ => rfl) N β p l
  rw [← Function.Injective.hasSum_iff hi hoff]
  have eqFun : read ∘ i = fun x : MarkedTrimLabel deg dirs trim =>
      planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) N x β p := by
    funext x
    rcases x with ⟨(l | ⟨⟨r,q⟩, ⟨K,h⟩⟩), b⟩
    · exact planeLabelTerm_marked_carry L nativePositionLocalWordLabels D g j U (fun _ _ => 0) N β p l b
    · exact planeLabelTerm_marked_wick L nativePositionLocalWordLabels D g j U (fun _ _ => 0) N β p r q K h b
  rw [eqFun]

/-- A conserving shell read with zero prescribed contacts is equivalent
to summing the centered tests of its complete carried and Wick rows.
The finite mass of the Taylor branches justifies both directions. -/
theorem routeB_centeredShell_hasSum_iff_centeredRows_of_mass
    {I : Fin 2 → Type*} [∀ m, Countable (I m)]
    (L : NativePositionWordLabels I) (U : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j n : ℕ) (β : Fin (n+2) → Fin 4)
    (p : Fin (n+2) → ℝ × ℝ) (z : ℂ)
    (hcons : ∑ k, infraredPhysicalMomenta D.shell.p β p k = 0)
    {κ ρ r C R : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r) (hC : 1 ≤ C)
    (hPrice : planeSlotConst D * R ≤ C * (r/2)) (hDegreePrice : C^2 ≤ ρ)
    (hR : 0 ≤ R) (hp : ∀ i, momentumNorm (D.A (p i)) ≤ R) :
    let A := nativePositionShellWordLabels L nativePositionLocalWordLabels
    let deg := nativePositionMarkedUntrimmedDegree L
    let col := nativePositionMarkedUntrimmedColors L
    let dirs := nativePositionMarkedUntrimmedDirections L
    let M := nativePositionMarkedUntrimmedRows L D g j U
    (∀ l, PlaneFlavourNeutral D (col l) ∨ M l = 0) →
    (∀ l k, (dirs l k).length ≤ 2) →
    nativeJetPlaneFamilyMass (m := 1) deg κ ρ r r dirs M < ⊤ →
    (HasSum (fun l => planeLabelTerm D (A.degree 1) (A.colors 1) (A.directions 1)
      (markedPush (A.degree 1) (nativePositionShellRowsP L nativePositionLocalWordLabels
        D g j U (fun _ _ => 0) 1)) (n+2) l β p) z ↔
    HasSum (fun l => routeBMarkedWickCenteredTest D n β p (deg l) (col l) (dirs l) (M l)) z) := by
  intro A deg col dirs M hNeutral hDirs hMass
  let trim := nativePositionMarkedUntrimmedTrim L
  let T (x : MarkedTrimLabel deg dirs trim) :=
    planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
      (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) (n+2) x β p
  have hDeg : ∀ l, 0 < deg l := by
    rintro (l | l)
    · exact L.positive 1 l
    · exact l.2.val.degree_pos
  have hHalf := (markedFamilyMass_half_le deg κ ρ r hρ.le hr dirs M).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hMass)
  have hSize := planeLabelSizeData_markedTrimRows D deg dirs M trim hDeg hDirs
    hκ hρ hr hHalf hR hC hPrice hDegreePrice
  have hTrim : Summable T :=
    planeLabelTerm_summable_of_sizeData D (fun x : MarkedTrimLabel deg dirs trim => deg x.1)
      (fun x => col x.1) (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim)
      R hR hSize (n+2) β p hp
  have hMom := markedFamilyMass_firstMoments deg κ ρ r r hκ.le hρ hr hr dirs M hMass.ne
  have collapse {x : ℂ} (h : HasSum T x) :
      HasSum (fun l => routeBMarkedWickCenteredTest D n β p (deg l) (col l) (dirs l) (M l)) x :=
    (h.sigma (fun l => hasSum_fintype (fun b : (trim l).Branch => T ⟨l,b⟩))).congr_fun
      (fun l => (markedTrimBranchSum_eq_centeredTest D deg col dirs M trim n β p hcons l
        (hNeutral l) (hMom l)).symm)
  refine (centeredShell_hasSum_iff_trimBranches L U D g j (n+2) β p z).trans ?_
  refine ⟨collapse, fun h => ?_⟩
  rw [h.unique (collapse hTrim.hasSum)]
  exact hTrim.hasSum

end TiltedIsing.Impl.Reference.Packet7R1
