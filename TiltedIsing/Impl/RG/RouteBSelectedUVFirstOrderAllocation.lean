-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstGroupedOrders

/-! # Restriction of scalar allocations to one logarithmic order -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem orderAllocation_tsum {I K : Type*} (order : I → ℕ) (alloc : I → K)
    (key : K) (n : ℕ) (f : I → ℂ)
    (hOrder : ∀ i, alloc i = key → order i = n) :
    (∑' i : {i : {i : I // order i = n} // alloc i.val = key}, f i.val.val) =
      ∑' i : {i : I // alloc i = key}, f i.val := by
  let e : {i : {i : I // order i = n} // alloc i.val = key} ≃
      {i : I // alloc i = key} :=
    { toFun i := ⟨i.val.val, i.property⟩
      invFun i := ⟨⟨i.val, hOrder i.val i.property⟩, i.property⟩
      left_inv i := Subtype.ext (Subtype.ext rfl)
      right_inv i := Subtype.ext rfl }
  exact e.tsum_eq (fun i => f i.val)

/-- A complete scalar allocation determines its logarithmic order. Equality
on each full allocation gives the nested order fibres used by the UV-first
limit, including the empty fibres at incompatible orders. -/
theorem routeB_orderScalarAllocation_eq_of_fullAllocation {m : ℕ}
    (physical : Packet9MarkedOccurrence m → ℂ)
    (tested : ((Fin m → Fin 3) ×
      SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) → ℂ) :
    let PhysicalOrder (n : ℕ) := {o : Packet9MarkedOccurrence m // o.2.2.1.r + 1 = n}
    let TestedOrder (n : ℕ) := {o : (Fin m → Fin 3) ×
      SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) // o.2.r + 1 = n}
    ∀ (n : ℕ) (key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))),
      (key.1 + 1 = n →
        (∑' o : {o : Packet9MarkedOccurrence m // routeBMarkedScalarAllocation o.2.2.1 = key},
          physical o.val) =
        ∑' o : {o : (Fin m → Fin 3) ×
          SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
          routeBMarkedScalarAllocation o.2 = key}, tested o.val) →
      (∑' o : {o : PhysicalOrder n // routeBMarkedScalarAllocation o.val.2.2.1 = key},
        physical o.val.val) =
      ∑' o : {o : TestedOrder n // routeBMarkedScalarAllocation o.val.2 = key},
        tested o.val.val := by
  intro PhysicalOrder TestedOrder n key hFull
  have hPhysical (o : Packet9MarkedOccurrence m) (h : routeBMarkedScalarAllocation o.2.2.1 = key) :
      o.2.2.1.r = key.1 := congrArg Sigma.fst h
  have hTested (o : (Fin m → Fin 3) × SelectedPlaneShape (m := m)
      (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) (h : routeBMarkedScalarAllocation o.2 = key) :
      o.2.r = key.1 := congrArg Sigma.fst h
  by_cases hn : key.1 + 1 = n
  · rw [orderAllocation_tsum _ _ key n physical (fun o h => (congrArg (· + 1) (hPhysical o h)).trans hn),
      orderAllocation_tsum _ _ key n tested (fun o h => (congrArg (· + 1) (hTested o h)).trans hn)]
    exact hFull hn
  · let : IsEmpty {o : PhysicalOrder n // routeBMarkedScalarAllocation o.val.2.2.1 = key} :=
      ⟨fun o => hn ((congrArg (· + 1) (hPhysical o.val.val o.property)).symm.trans o.val.property)⟩
    let : IsEmpty {o : TestedOrder n // routeBMarkedScalarAllocation o.val.2 = key} :=
      ⟨fun o => hn ((congrArg (· + 1) (hTested o.val.val o.property)).symm.trans o.val.property)⟩
    rw [tsum_empty, tsum_empty]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
