-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceContractedSeries
public import TiltedIsing.Impl.Reference.PlaneUntrimmedMass
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout

/-! # Pretrim engineering mass on the contracted retained-slot index -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The native Wick engineering price is preserved by the retained-slot
enumeration used to regroup the contracted exterior receiver. -/
theorem packet9RouteB_nativeContractedMass_eq
    {I : Fin 2 → Type} (L : NativePositionWordLabels I)
    (Y : NativePositionWords L) (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ a R : ℝ) :
    let tag := nativePositionGroupedWordIndex L hd
    let Q := Σ r : ℕ, Σ t : Fin (r+1) → I 0, ContractedCut (tag ∘ t)
    let K (x : Q) := finiteWindowGroupedCut (tag ∘ x.2.1) x.2.2.val
    let ds (x : Q) (k : Fin (x.1+1)) := L.directions 0 (x.2.1 k)
    let A (x : Q) := (K x).coefficient (nativePositionShellGeometryP D g j) 0 (ds x)
      (noSource x.1) (fun k => Y 0 (x.2.1 k)) (fun _ => 1) ((x.1+1 : ℂ)⁻¹)
    let N := NativePositionOrdinaryWickIndex (L.degree 0) (L.colors 0)
    nativeJetPlaneFamilyMass (fun x => (K x).degree) κ a R R
      (fun x => (K x).directions (ds x)) A =
      nativeJetPlaneFamilyMass (fun x : N => x.2.val.degree) κ a R R
        (fun x => x.2.val.directions (fun l => L.directions 0 (x.1.2 l)))
        (nativePositionOrdinaryWickCoefficient D g j (L.directions 0) (Y 0)) := by
  intro tag Q K ds A N
  let B (r : ℕ) (t : Fin (r+1) → I 0) :=
    { K : NativePositionRetainedSubset (fun v => L.degree 0 (t v)) (fun v => L.colors 0 (t v)) //
      0 < K.pairs }
  let E (r : ℕ) (t : Fin (r+1) → I 0) : ContractedCut (tag ∘ t) ≃ B r t :=
    Equiv.subtypeEquiv (nativePositionRetainedSubsetSlotsEquiv
      (fun k => L.even 0 (t k)) (fun k => L.colors 0 (t k))) (fun _ => Iff.rfl)
  let e : Q ≃ N :=
    (Equiv.sigmaCongrRight fun r => Equiv.sigmaCongrRight (E r)).trans (Equiv.sigmaAssoc B).symm
  have he (r t b) : e ⟨r,t,b⟩ = ⟨⟨r,t⟩,⟨K ⟨r,t,b⟩,b.property⟩⟩ := rfl
  unfold nativeJetPlaneFamilyMass
  refine (tsum_congr ?_).trans (e.tsum_eq _)
  rintro ⟨r,t,b⟩
  rw [he r t b]
  simp only [nativePositionOrdinaryWickCoefficient, A, ds, Nat.cast_add, Nat.cast_one]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
