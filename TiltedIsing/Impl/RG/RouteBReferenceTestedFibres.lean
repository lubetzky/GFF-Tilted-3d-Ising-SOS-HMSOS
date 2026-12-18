-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceShapeFibre
public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderBBF

/-! # Regrouping the sampled reference readout by signed allocations -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Reference

/-- A signed comparison in each allocation fibre gives the tested reference
sum over the ordered source tuples. The common index includes the entire
owner assignment as well as the Wick arity and colour datum. -/
theorem packet9RouteBReference_hasSum_of_testedFibres
    (D : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j m : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (v : ℂ) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun D b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic D g { Z with source := -Z.source }).toPrimitive
    let P := packet9RouteBReferenceAllOrderRun D b g c V hfin
    let I := Σ e : Fin (m + 1) → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length
    let tested (p : I) :=
      (((m + 1).factorial : ℂ) * v * (-1 : ℂ) ^ (m + 1) * ∏ i, A i (p.1 i)) *
        bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn p.1) p.2
    let Alloc := Σ r : ℕ, SourceRGVacuumColorDatum (r + 1) × (Fin (m + 1) → Fin (r + 1))
    let bbfRoot (p : I) : Alloc :=
      ⟨p.2.1, p.2.2.1, p.2.2.2.1 ∘ Fin.cast List.length_ofFn.symm⟩
    let Shape := SelectedPlaneShape (m := m + 1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    let shapeRoot (s : (Fin (m + 1) → Fin 3) × Shape) : Alloc :=
      ⟨s.2.r, packet9RouteBVacuumDatum s.2, fun i => (s.2.sourceSlots i).1⟩
    ∀ (F : (Fin (m + 1) → Fin 3) × Shape → ℂ),
      Summable (fun s => ‖F s‖) →
      (∀ e : Fin (m + 1) → CoefficientRgEdge,
        Summable (fun u => ‖bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn e) u‖)) →
      Summable (fun p : I => ‖tested p‖) →
      (∀ a : Alloc,
        (∑' s : (Fin (m + 1) → Fin 3) × {legs : ∀ i, Fin (a.2.1.degree i + 2) → SelectedPlaneLeg //
          ∀ i k, (legs i k).1.2 = a.2.1.color i k},
          F (s.1, (packet9RouteBVacuumShapeFibreEquiv a.2.1 a.2.2 s.2).val)) =
        ∑' p : {p // bbfRoot p = a}, tested p.val) →
      HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
        ((m + 1).factorial : ℂ) * v *
          P.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i))
        (∑' s, F s) := by
  intro Z Q P I tested Alloc bbfRoot Shape shapeRoot F hF hWord hTested hFibre
  have hBBF := packet9RouteBReferenceAllOrderBBF_hasSum D b g c V hfin j m A v hWord hTested
  have hShape := hF.of_norm.hasSum.tsum_fiberwise shapeRoot
  have hAlloc := (hBBF.1.tsum_fiberwise bbfRoot)
  have hGroups (a : Alloc) : (∑' s : {s // shapeRoot s = a}, F s.val) =
      ∑' p : {p // bbfRoot p = a}, tested p.val := by
    let E : ((Fin (m + 1) → Fin 3) ×
        {legs : ∀ i, Fin (a.2.1.degree i + 2) → SelectedPlaneLeg //
          ∀ i k, (legs i k).1.2 = a.2.1.color i k}) ≃ {s // shapeRoot s = a} :=
      (Equiv.prodCongr (Equiv.refl _) (packet9RouteBVacuumShapeFibreEquiv a.2.1 a.2.2)).trans
        { toFun := fun s => ⟨(s.1, s.2.val), s.2.property⟩
          invFun := fun s => ⟨s.val.1, ⟨s.val.2, s.property⟩⟩ }
    rw [← E.tsum_eq (fun s => F s.val)]
    exact hFibre a
  have hCompare := (hShape.congr_fun fun a => (hGroups a).symm).unique hAlloc
  rw [hBBF.2.tsum_eq] at hCompare
  rw [hCompare]
  exact hBBF.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
