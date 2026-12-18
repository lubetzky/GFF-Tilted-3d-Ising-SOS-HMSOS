-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchOccurrenceWeight

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedAddressMass

/-! # Untagged branch weights on the actual recursive occurrences -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5RemainderSlot (trimOccurrenceMass)

private theorem trimOccurrenceMass_product_all_eq {ι : Type} [Fintype ι]
    (D : KernelChart) (τ : ℝ) (A : ι → Item5AddressFamily) (F : Item5Cutoff)
    (v : (i : ι) → (A i).Ix) :
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    trimOccurrenceMass (Item5AddressFamily.product A) F w 1 v =
      ∏ i, trimOccurrenceMass (A i) F w 1 (v i) := by
  intro w
  let U := Item5AddressFamily.product A
  have hGate : v ∈ U.select F ↔ ∀ i, v i ∈ (A i).select F := Fintype.mem_piFinset
  by_cases hv : v ∈ U.select F
  · have hPart := hGate.mp hv
    have hprod := Item5AddressFamily.allSegmentsWeight_product D τ A v
    let W (i : ι) := w ((A i).ordinaryEndpoints (v i)) ((A i).wickLinks (v i)) ((A i).endpointLinks (v i))
    let C (i : ι) := (A i).coefficient (v i)
    calc
      _ = ‖U.coefficient v‖ₑ * w (U.ordinaryEndpoints v) (U.wickLinks v) (U.endpointLinks v) :=
        (ite_eq_left hv).trans (one_mul _)
      _ = ‖∏ i, C i‖ₑ * (∏ i, W i) := congrArg (‖∏ i, C i‖ₑ * ·) hprod
      _ = ∏ i, ‖C i‖ₑ * W i := by
        rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
          ← Finset.prod_mul_distrib]
        simp only [ofReal_norm]
      _ = _ := Finset.prod_congr rfl (fun i _ =>
        ((ite_eq_left (hPart i)).trans (one_mul _)).symm)
  · obtain ⟨i, hi⟩ := not_forall.mp (mt hGate.mpr hv)
    rw [show trimOccurrenceMass U F w 1 v = 0 from ite_eq_right hv]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- Bound an untagged branch before summing its recursive occurrences.
The complete signed Wick factor includes the sine displacements.
The current lines are charged at rate `κ + τ` and each descendant once. -/
theorem Item5CenteredAddress.trimOccurrenceMass_sourceBranch_all_le
    {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) :
    let s := infraredScale D.shell j
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let h := addr.2.1
    let A (i : Fin (r + 1)) :=
      let selected : Bool := match addr.2.2.2.2 with
        | .inl k => decide (i = k)
        | .inr _ => false
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] ∧ selected = false then some j else none
      Item5ChildRequest.addressList old new marked site
        (addr.childRequests (D := D) H H' Γ Γ' mask l x i)
    let w := Item5AddressFamily.allSegmentsWeight D τ
    ∀ v : (i : Fin (r + 1)) → (A i).Ix,
      trimOccurrenceMass (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked)
        F (w (fun _ => True))
        (ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (wickSpatialSites s (Fin.append x (anchor ∘ e.get)))))) v ≤
      (‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ *
        ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
          (wickLineSites h.2.val (Prod.snd ∘ z) k).1
          (wickLineSites h.2.val (Prod.snd ∘ z) k).2))) *
        ∏ i, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i))) *
            trimOccurrenceMass (A i) F (w (fun _ => True)) 1 (v i) := by
  intro s z h A w v
  let L := ‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ
  let U := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (wickSpatialSites s (Fin.append x (anchor ∘ e.get)))))
  let links := item5WickLinks j h.2.val (Prod.snd ∘ z)
  let Q := w (fun _ => True) [] links []
  let W := ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ z) k).1 (wickLineSites h.2.val (Prod.snd ∘ z) k).2))
  let V i := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i)))
  let tag : List (Option ℕ) → Prop := fun _ => True
  let P i := trimOccurrenceMass (A i) F (w tag) 1 (v i)
  have hx : (Prod.snd ∘ z) ∘ Fin.natAdd (q + q) = x := by
    funext k
    simp only [z, Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_right]
  have hgeom := item5_sourceBranch_exp_mul_links_le D j a h (Prod.snd ∘ z) e addr.1 hκ τ
  dsimp only at hgeom
  rw [hx] at hgeom
  change trimOccurrenceMass (((Item5AddressFamily.product A).scale
    (addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x)).withWickLinks links) F (w tag) U v ≤
      (L * W) * ∏ i, V i * P i
  calc
    _ = U * (Q * L * trimOccurrenceMass (Item5AddressFamily.product A) F (w tag) 1 v) :=
      Item5AddressFamily.trimOccurrenceMass_withWickLinks_scale D τ tag links
        (addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x) (Item5AddressFamily.product A) F U v
    _ = (U * Q) * (L * ∏ i, P i) := by
      rw [trimOccurrenceMass_product_all_eq]
      change U * (Q * L * ∏ i, P i) = _
      ac_rfl
    _ ≤ ((∏ i, V i) * W) * (L * ∏ i, P i) := mul_le_mul_left hgeom _
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
