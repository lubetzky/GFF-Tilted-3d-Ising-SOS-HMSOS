-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows

/-! # Signed BBF rows of the tested auxiliary scalar -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Height Packet3

private theorem restoredKernel_hasSum_BBFRows
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (j : ℕ) (i t : Fin 3) (z : Pt) :
    let Q := routeBRestoreInitialOrdinaryQuartic A g
      (routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin)
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c W hfin)
    let e : SourceWord := [(0, i), (-z, t)]
    let row := bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j) e
    Summable (fun u => ‖row u‖) →
    HasSum (fun u => (2 * v) * row u)
      (p180Item5Kernel v X j i t z) := by
  intro Q X e row hm
  have he : List.ofFn (![(0, i), (-z, t)] : Fin 2 → CoefficientRgEdge) = e := by
    simp [e, List.ofFn_succ]
  have hPair : X.connectedOutput j e = Q.connectedOutput j e :=
    routeBRestoredInitialOrdinaryQuartic_pair A b g c W hfin j (0, i) (-z, t)
  unfold p180Item5Kernel p180Item5Pair
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [he, hPair]
  have h := (bulkVacuumBBFRows_hasSum_of_summable (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
    (e := e) (by simp [e]) hm).mul_left (2 * v)
  convert h using 1
  simp only [Item5PrescribedExpansion.connectedOutput, sourceRGRawSector, dite_true, mul_assoc]

/-- The joint signed BBF family gives the tested auxiliary multiplier.
Its history index preserves the grouped residual cofactor through the
mass estimate and through the displacement Fourier test. -/
theorem routeBRestoredInitialOrdinaryQuartic_item5Plane_hasSum_BBFRows_of_summable
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (j : ℕ) (i t : Fin 3) (k : ℝ × ℝ) :
    let Q := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin)).toPrimitive
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c W hfin)
    let row (x : Pt × BulkVacuumRowIndex 2) :=
      bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) [(0, i), (-x.1, t)] x.2
    Summable (fun x => ‖row x‖) →
    HasSum (fun x => heightTestPhase (packet8ReflInv k) (-x.1) * ((2 * v) * row x))
      (p180Item5Plane v X j i t k) := by
  intro Q X row hm
  let tested (x : Pt × BulkVacuumRowIndex 2) :=
    heightTestPhase (packet8ReflInv k) (-x.1) * ((2 * v) * row x)
  have hTest : Summable (fun x => ‖tested x‖) := by
    simpa only [tested, norm_mul, norm_heightTestPhase, one_mul] using
      hm.mul_left (‖(2 : ℂ)‖ * ‖v‖)
  have hs := hTest.of_norm.hasSum.prod_fiberwise fun z =>
    (restoredKernel_hasSum_BBFRows A b g c W hfin v j i t z
      (hm.prod_factor z)).mul_left (heightTestPhase (packet8ReflInv k) (-z))
  have hEq : p180Item5Plane v X j i t k =
      ∑' x, tested x := hs.tsum_eq
  rw [hEq]
  exact hTest.of_norm.hasSum

/-- A signed equality at each tested allocation identifies the restored
multiplier with the shape sum. The shape and lattice families are summed
in their own indices before taking the common allocation fibres. -/
theorem routeBRestoredInitialOrdinaryQuartic_scalarShape_hasSum_of_tested_fibres
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (j : ℕ) (i t : Fin 3) (k : ℝ × ℝ)
    (F : SelectedP180ScalarShape → ℂ) (hF : Summable (fun d => ‖F d‖)) :
    let Q := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin)).toPrimitive
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c W hfin)
    let row (x : Pt × BulkVacuumRowIndex 2) :=
      bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) [(0, i), (-x.1, t)] x.2
    let tested (x : Pt × BulkVacuumRowIndex 2) :=
      heightTestPhase (packet8ReflInv k) (-x.1) * ((2 * v) * row x)
    let Alloc := Σ r : ℕ, SourceRGVacuumColorDatum (r+1) × (Fin 2 → Fin (r+1))
    let shapeRoot (s : SelectedP180ScalarShape) : Alloc :=
      ⟨s.r, routeBVacuumDatum s, fun l => (s.sourceSlots l).1⟩
    let bbfRoot (x : Pt × BulkVacuumRowIndex 2) : Alloc :=
      ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩
    Summable (fun x => ‖row x‖) →
    (∀ a : Alloc, (∑' d : {d // shapeRoot d = a}, F d.val) =
      ∑' x : {x // bbfRoot x = a}, tested x.val) →
    HasSum F (p180Item5Plane v X j i t k) := by
  intro Q X row tested Alloc shapeRoot bbfRoot hRows hFibre
  have hLattice : HasSum tested (p180Item5Plane v X j i t k) :=
    routeBRestoredInitialOrdinaryQuartic_item5Plane_hasSum_BBFRows_of_summable
      A b g c W hfin v j i t k hRows
  have hShapes := hF.of_norm.hasSum
  have hTestedRoots := hLattice.tsum_fiberwise bbfRoot
  have hShapeRoots := hShapes.tsum_fiberwise shapeRoot
  have hEqual := (hShapeRoots.congr_fun fun a => (hFibre a).symm).unique hTestedRoots
  rwa [hEqual] at hShapes

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
