-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredBBFRows
public import TiltedIsing.Impl.RG.RouteBVacuumAllocationSum

/-! # Displacement Fourier test of a fixed signed scalar allocation -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Height Packet3

/-- At one ordered allocation of the restored auxiliary run, the tested
BBF sum is the displacement Fourier series of the allocated contraction.
The rooted BBF mass justifies both sums and the two-source factor is
restored once, after the fixed-allocation sum. -/
theorem routeBRestoredInitialOrdinaryQuartic_allocationFourier_hasSum
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (j : ℕ) (i t : Fin 3) (k : ℝ × ℝ)
    (r : ℕ) (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin 2 → Fin (r+1)) :
    let Q := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin)).toPrimitive
    let e (z : Pt) : SourceWord := [(0, i), (-z, t)]
    let row (x : Pt × BulkVacuumRowIndex 2) :=
      bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (e x.1) x.2
    let J := BulkVacuumOccurrences d ×
      JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    let root (x : Pt × J) : Pt × BulkVacuumRowIndex 2 :=
      (x.1, ⟨r, d, owner, x.2.1, x.2.2⟩)
    let F (z : Pt) := heightTestPhase (packet8ReflInv k) (-z) * (2 * v) *
      ((((r+1).factorial : ℂ)⁻¹ * (((e z).length.factorial : ℂ)⁻¹) *
        ∏ l, (((subword (e z) owner l).length.factorial : ℕ) : ℂ)) *
          sourceRGVacuumContraction (Q.paired j) (r+1) d
            (fun l => Q.sourcePrepared j (subword (e z) owner l)))
    Summable (fun x => ‖row x‖) →
    HasSum (fun x => heightTestPhase (packet8ReflInv k) (-x.1) *
      ((2 * v) * row (root x))) (∑' z, F z) := by
  intro Q e row J root F hMass
  have hRoot : Function.Injective root := by
    intro x y h
    rcases x with ⟨x, a, u⟩
    rcases y with ⟨y, b, v⟩
    cases h
    rfl
  have hAllocation : Summable (fun x => ‖row (root x)‖) := hMass.comp_injective hRoot
  let test (x : Pt × J) := heightTestPhase (packet8ReflInv k) (-x.1) * ((2 * v) * row (root x))
  have hTest : Summable (fun x => ‖test x‖) := by
    simpa only [test, norm_mul, norm_heightTestPhase, one_mul] using
      hAllocation.mul_left (‖(2 : ℂ)‖ * ‖v‖)
  have hSum (z : Pt) : HasSum (fun y : J => test (z,y)) (F z) := by
    have h := bulkVacuumBBFRow_hasSum_fixedAllocation_of_summable
      (Q.paired j) (Q.sourcePrepared j) (e z) r d owner (hAllocation.prod_factor z)
    simpa only [F, test, row, root, mul_assoc] using
      (h.mul_left (2 * v)).mul_left (heightTestPhase (packet8ReflInv k) (-z))
  have h := hTest.of_norm.hasSum.prod_fiberwise hSum
  rw [h.tsum_eq]
  exact hTest.of_norm.hasSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
