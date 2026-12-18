-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocationFourier
public import TiltedIsing.Impl.RG.RouteBReferenceScalarTestMass

/-! # The tested shape-fibre criterion in displacement Fourier coordinates -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet3 PlaneContract

private def allocationFibreEquiv {m : ℕ} {I : Type*}
    (a : Σ r : ℕ, SourceRGVacuumColorDatum (r+1) × (Fin m → Fin (r+1))) :
    I × (BulkVacuumOccurrences a.2.1 ×
      JetKernelOneStepWickHistories a.2.1.family.blackVertex a.2.1.family.whiteVertex) ≃
      {x : I × BulkVacuumRowIndex m // ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩ = a} where
  toFun x := ⟨(x.1, ⟨a.1, a.2.1, a.2.2, x.2⟩), rfl⟩
  invFun x := by
    rcases x with ⟨⟨y, r, d, owner, u⟩, h⟩
    dsimp only at h
    subst a
    exact (y, u)
  left_inv := by rintro ⟨y, u⟩; rfl
  right_inv := by
    rintro ⟨⟨y, r, d, owner, u⟩, h⟩
    dsimp only at h
    subst a
    rfl

/-- The localized receiving bounds supply the absolute shape summability.
The signed comparison needed in each fibre can be stated directly against
the displacement Fourier series of the allocated auxiliary contraction. -/
theorem routeBRestoredInitialOrdinaryQuartic_scalarShape_hasSum_of_allocationFourier
    (A : AdaptedInfraredCutoffData) (b g κ : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (V : State)
    (j : ℕ) (i t : Fin 3) (k : ℝ × ℝ) (hκ : 0 ≤ κ) :
    let D := physicalNativeShellChart A
    let cPlane (e : Fin 3) (χ : Bool) :=
      c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    let R l := receiverWords D g cPlane l (V l)
    let Q := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin)).toPrimitive
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c W hfin)
    let e (z : Pt) : SourceWord := [(0, i), (-z, t)]
    let row (x : Pt × BulkVacuumRowIndex 2) :=
      bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (e x.1) x.2
    let shape (s : SelectedP180ScalarShape) :=
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, packet8ForwardPhase (WithLp.toLp 2 ![k.1,k.2]) (displacement D x)
          ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow s D g j (R j) ![i,t] (.inr 1)]
    let Alloc := Σ r : ℕ, SourceRGVacuumColorDatum (r+1) × (Fin 2 → Fin (r+1))
    let shapeRoot (s : SelectedP180ScalarShape) : Alloc :=
      ⟨s.r, routeBVacuumDatum s, fun l => (s.sourceSlots l).1⟩
    absoluteRowsTaylorLocalized D g κ R →
    Summable (fun x => ‖row x‖) →
    (∀ a : Alloc, (∑' s : {s // shapeRoot s = a}, shape s.val) =
      ∑' z, heightTestPhase (packet8ReflInv k) (-z) * (2 * v) *
        ((((a.1+1).factorial : ℂ)⁻¹ * (((e z).length.factorial : ℂ)⁻¹) *
          ∏ l, (((subword (e z) a.2.2 l).length.factorial : ℕ) : ℂ)) *
          sourceRGVacuumContraction (Q.paired j) (a.1+1) a.2.1
            (fun l => Q.sourcePrepared j (subword (e z) a.2.2 l)))) →
    HasSum shape (p180Item5Plane v X j i t k) := by
  intro D cPlane R Q X e row shape Alloc shapeRoot hRows hLattice hFibre
  obtain ⟨M, hM, hShape⟩ :=
    routeB_pairRead_shapes_testEnvelope_of_localizedRows D g κ cPlane V j ![i,t] hκ hRows
  have hMass : Summable (fun s => ‖shape s‖) := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    exact ((ENNReal.tsum_le_tsum (hShape (WithLp.toLp 2 ![k.1,k.2]))).trans_lt hM).ne
  apply routeBRestoredInitialOrdinaryQuartic_scalarShape_hasSum_of_tested_fibres
    A b g c W hfin v j i t k shape hMass hLattice
  intro a
  rw [hFibre a]
  have hAllocation := routeBRestoredInitialOrdinaryQuartic_allocationFourier_hasSum
    A b g c W hfin v j i t k a.1 a.2.1 a.2.2 hLattice
  exact hAllocation.tsum_eq.symm.trans ((allocationFibreEquiv (I := Pt) a).tsum_eq
    (fun x => heightTestPhase (packet8ReflInv k) (-x.val.1) * ((2 * v) * row x.val)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
