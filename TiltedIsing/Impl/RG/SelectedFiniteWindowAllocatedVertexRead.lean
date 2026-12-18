-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMixedOrders
import all TiltedIsing.Impl.Reference.PositionMaskedReads

/-! # Sector reads for the ordered two-source allocations -/

public section

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem allocationSlot_owner {m k : ℕ} (alloc : Fin m → Fin k) (h : Fin k)
    (a : Fin (finiteWindowAllocationDegree alloc h)) :
    alloc ((finiteWindowAllocationSlots alloc).symm ⟨h,a⟩) = h := by
  change ((Fintype.orderIsoFinOfCardEq {l : Fin m // alloc l = h} rfl a).val |> alloc) = h
  exact (Fintype.orderIsoFinOfCardEq {l : Fin m // alloc l = h} rfl a).property

private theorem groupedMixedVertex_coord {d k : ℕ} (X : (Fin 2 → ℂ) → Alg d)
    (i l h : Fin k) (u : Finset (Fin (4*d))) :
    let a : Fin 2 → Fin k := ![l,i]
    let n := finiteWindowAllocationDegree a h
    let slot (t : Fin n) := (finiteWindowAllocationSlots a).symm ⟨h,t⟩
    (basis d).coord u (finiteWindowGroupedMixedVertex k X i l h) =
      iteratedFDeriv ℂ n (fun t => (basis d).coord u (X t)) 0
        (fun t => Pi.single (slot t) 1) := by
  classical
  intro alloc n slot
  have hOwner (t : Fin n) : alloc (slot t) = h := allocationSlot_owner alloc h t
  have hStrict : StrictMono slot := finiteWindowAllocationSlots_strictMono alloc h
  have hCard : n = (if l = h then 1 else 0) + (if i = h then 1 else 0) := by
    dsimp only [n, alloc, finiteWindowAllocationDegree]
    rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
    rfl
  revert hOwner hStrict
  generalize hs : slot = slots
  clear hs slot
  clear_value n
  intro hOwner hStrict
  by_cases hl : l = h
  · by_cases hi : i = h
    · subst l
      subst i
      simp only [ite_true, Nat.reduceAdd] at hCard
      subst n
      have he : slots = id := hStrict.eq_id
      subst slots
      simp only [finiteWindowGroupedMixedVertex, ite_true, Function.update_self,
        Module.Basis.coord_apply, Module.Basis.repr_sum_self, id_eq, gmt20MixedDerivative]
    · subst l
      simp only [hi, ite_true, ite_false, Nat.add_zero] at hCard
      subst n
      have ht : slots 0 = 0 := by
        have H := hOwner 0
        change (![h,i] : Fin 2 → Fin k) (slots 0) = h at H
        rcases Fin.eq_zero_or_eq_succ (slots 0) with H0 | ⟨s,Hs⟩
        · exact H0
        · have : s = 0 := Subsingleton.elim _ _
          subst s
          simp [Hs, hi] at H
      simp only [finiteWindowGroupedMixedVertex, ite_eq_right (Ne.symm hi), Function.update_self,
        Module.Basis.coord_apply, Module.Basis.repr_sum_self, iteratedFDeriv_one_apply, ht]
  · by_cases hi : i = h
    · subst i
      simp only [hl, ite_true, ite_false, Nat.zero_add] at hCard
      subst n
      have ht : slots 0 = 1 := by
        have H := hOwner 0
        change (![l,h] : Fin 2 → Fin k) (slots 0) = h at H
        rcases Fin.eq_zero_or_eq_succ (slots 0) with H0 | ⟨s,Hs⟩
        · simp [H0, hl] at H
        · have : s = 0 := Subsingleton.elim _ _
          subst s
          exact Hs
      simp only [finiteWindowGroupedMixedVertex, ite_eq_right hl, Function.update_of_ne (Ne.symm hl),
        Function.update_self, Module.Basis.coord_apply, Module.Basis.repr_sum_self,
        iteratedFDeriv_one_apply, ht]
    · simp only [hl, hi, ite_false, Nat.zero_add] at hCard
      subst n
      by_cases he : l = i <;>
        simp [finiteWindowGroupedMixedVertex, he,
          Function.update_of_ne (Ne.symm hl), Function.update_of_ne (Ne.symm hi)]

/-- Ordered allocations use the sector jet along the source slots owned
by that vertex. In the repeated-vertex case those slots retain order
zero then one. -/
theorem finiteWindowGroupedMixedVertex_maskedCoord_eq_sectorJet
    (w : Window) (j k : ℕ)
    (X : (Fin 2 → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L))
    (i l h : Fin k) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let a : Fin 2 → Fin k := ![l,i]
    let n := finiteWindowAllocationDegree a h
    let slot (t : Fin n) := (finiteWindowAllocationSlots a).symm ⟨h,t⟩
    b.coord u (Q (finiteWindowGroupedMixedVertex k X i l h)) =
      iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0
        (fun t => Pi.single (slot t) 1) := by
  intro c Q b alloc n slot
  obtain ⟨a, ha, hQ⟩ := coord_receivingProjection c w.L j u
  rcases ha with ha | ha
  · have hZero (Z) : b.coord u (Q Z) = 0 := by rw [hQ, ha, zero_mul]
    simp only [hZero]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, zero_apply]
  · have hId (Z) : b.coord u (Q Z) = b.coord u Z := by rw [hQ, ha, one_mul]
    simp only [hId]
    exact groupedMixedVertex_coord X i l h u

/-- A signed sector read at each ordered source restriction supplies
the masked allocation reads for the mixed successor and scalar shell. -/
theorem finiteWindowGroupedMixedAllocation_hasSum_of_sectorJets
    (w : Window) (j k : ℕ) (U : SelectedPlaneWords)
    (col : Fin 2 → Fin 3) (q : Fin 2 → ℤ × ℤ)
    (X : (Fin 2 → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    (∀ (n : ℕ) (σ : Fin n → Fin 2), StrictMono σ → ∀ u,
      HasSum (fun p : SelectedScalarInputWord => b.coord u (Q
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (q ∘ σ) (U p.1.val n p.2 (col ∘ σ)))))
        (iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0
          (fun t => Pi.single (σ t) 1))) →
    ∀ (i l h : Fin k) u, HasSum (fun p : SelectedScalarInputWord => b.coord u
      (Q (finiteWindowAllocatedTransferWord w U col q (![l,i] : Fin 2 → Fin k) h p)))
      (b.coord u (Q (finiteWindowGroupedMixedVertex k X i l h))) := by
  intro c Q b hReads i l h u
  rw [finiteWindowGroupedMixedVertex_maskedCoord_eq_sectorJet w j k X i l h u]
  exact hReads _ _ (finiteWindowAllocationSlots_strictMono ![l,i] h) u

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
