-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMarkedContactAt
import TiltedIsing.Impl.Reference.W4MarkedConservedSumsAssembly
import TiltedIsing.Impl.Reference.W4MarkedPlaneSize
import TiltedIsing.Impl.Reference.PlaneTrimMassSummability
import Mathlib.Tactic

/-! # The removed marked constant in the native receiving symbol -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

private theorem removedMarkedConstant_hasSum_at_degree
    (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
    (col : ∀ l, Fin (deg l) → Bool × Bool) (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (M : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (trim : ∀ l, NativePositionTrim (deg l) 1 (dirs l)) (j : ℕ)
    (c : ℕ → ℂ) (K : JetKernel D.shell.p)
    (hInv : PlaneLeafSymbolInv D deg col dirs (markedPush deg M) j c K)
    (n : ℕ) (β : Fin (n+2) → Fin 4)
    (hβ : n = 0 → ∑ k, referenceFlavorCharge (β k) = 0) :
    HasSum (fun l => c (n+2) * markedTrimLoc D deg col dirs M trim (n+2) l β)
      (if n = 0 then K.symbol (n+1) β 0 else 0) := by
  classical
  by_cases hn : n = 0
  · subst n
    rw [if_pos rfl]
    exact routeB_removedMarkedConstant_hasSum_of_invariant D deg col dirs M trim j c K hInv β
      (hβ rfl)
  · rw [if_neg hn]
    refine hasSum_zero.congr_fun fun l => ?_
    rw [markedTrimLoc_eq_zero_of_ne_two D deg col dirs M trim (n+2) (by omega) l β, mul_zero]

/-- With the contact atoms set to zero, the native receiving rows
test as the untrimmed symbol minus its conserving quadratic constant. -/
theorem routeB_markedShellRows_hasSum_of_symbolInvariant_and_mass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {I : Fin 2 → Type*} [∀ m, Countable (I m)]
    (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    (K : JetKernel D.shell.p) (c : ℕ → ℂ) {κ ρ r C : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r) (hC : 1 ≤ C)
    (hPrice : planeSlotConst D * (2 * infraredScale D.shell j) ≤ C * (r/2))
    (hDegreePrice : C ^ 2 ≤ ρ)
    (n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ) (hc : c (n+2) ≠ 0)
    (hp : ∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0)
    (hβ : n = 0 → ∑ i, referenceFlavorCharge (β i) = 0) :
    let deg := nativePositionMarkedUntrimmedDegree labels
    let col := nativePositionMarkedUntrimmedColors labels
    let dirs := nativePositionMarkedUntrimmedDirections labels
    let M := nativePositionMarkedUntrimmedRows labels D g j U
    let trim := nativePositionMarkedUntrimmedTrim labels
    let next := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U (fun _ _ => 0)
    PlaneLeafSymbolInv D deg col dirs (markedPush deg M) j c K →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ M l = 0) →
    (∀ l k, (dirs l k).length ≤ 2) →
    nativeJetPlaneFamilyMass (m := 1) deg κ ρ r r dirs M < ⊤ →
    HasSum (fun l => c (n+2) * planeLabelTerm D (next.degree 1) (next.colors 1) (next.directions 1)
        (markedPush (next.degree 1) (rows 1)) (n+2) l β p)
      (K.symbol (n+1) β p - if n = 0 then K.symbol (n+1) β 0 else 0) := by
  intro deg col dirs M trim next rows hInv hNeutral hDirs hMass
  have hDeg : ∀ l, 0 < deg l := by
    rintro (l | l)
    · exact labels.positive 1 l
    · exact l.2.val.degree_pos
  have hR : 0 ≤ 2 * infraredScale D.shell j :=
    mul_nonneg (by norm_num) (div_pos D.shell.dStar.property (by positivity)).le
  have hHalf := (markedFamilyMass_half_le deg κ ρ r hρ.le hr dirs M).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hMass)
  have hSize := planeLabelSizeData_markedTrimRows D deg dirs M trim hDeg hDirs
    hκ hρ hr hHalf hR hC hPrice hDegreePrice
  have hTrim := planeLabelTerm_summable_of_sizeData D (fun l : MarkedTrimLabel deg dirs trim => deg l.1)
    (fun l => col l.1) (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim)
    _ hR hSize (n+2) β p (fun l => (hp l).le)
  have hMom := markedFamilyMass_firstMoments deg κ ρ r r hκ.le hρ hr hr dirs M hMass.ne
  have hUntrim : HasSum (fun l => planeLabelTerm D deg col dirs (markedPush deg M) (n+2) l β p)
      ((c (n+2))⁻¹ * K.symbol (n+1) β p) := by
    refine ((hInv n β p hp hcons).mul_left (c (n+2))⁻¹).congr_fun fun l => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hLoc := removedMarkedConstant_hasSum_at_degree D deg col dirs M trim j c K hInv n β hβ
  have hNext := (packet7W4_markedShellRows_hasSum_of_untrimmed labels nativePositionLocalWordLabels
    D g j U (fun _ _ => 0) (fun _ => rfl) (n+2) β p hcons hNeutral hMom hUntrim hTrim).mul_left (c (n+2))
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, ← tsum_mul_left, hLoc.tsum_eq] at hNext
  exact hNext

end TiltedIsing.Impl.Reference.Packet7R1
