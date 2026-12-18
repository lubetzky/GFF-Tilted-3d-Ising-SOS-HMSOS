-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRequests

/-! # The joined spatial charge on the actual untouched branch -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- Cover the actual untouched output by its retained child cover and
Wick lines at the current shell. The untagged and tagged estimates act
on the same original occurrence and the same recursive cutoff. -/
theorem trimOccurrenceMass_branch_joined_products (addr : Item5CenteredUnmarkedAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ)
    (tags : Set (Option ℕ)) :
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags
    let w := Item5AddressFamily.allSegmentsWeight D τ
    let s := infraredScale D.shell j
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let h := addr.2.1
    let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append x (anchor ∘ e.get)))))
    let L := ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ z) k).1 (wickLineSites h.2.val (Prod.snd ∘ z) k).2))
    let K := ‖addr.wickFactor (D := D) H Γ mask g l x‖ₑ
    let A := addr.requestFamily (D := D) H Γ mask l x earlier
    let C := addr.addressChildren (D := D) H Γ mask g l x earlier
    let V i := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i)))
    ∀ i : (k : Fin (r + 1)) → (A k).Ix,
      let mass k keep := V k * trimOccurrenceMass (A k) F (w keep) 1 (i k)
      trimOccurrenceMass C F (w all) W i ≤ (K * L) * ∏ k, mass k all ∧
      trimOccurrenceMass C F (w tagged) W i ≤ (K * L) *
        ∑ p, ∏ k, mass k (fun ts => k = p → tagged ts) := by
  intro all tagged w s z h W L K A C V i mass
  let Q := w all [] (item5WickLinks j h.2.val (Prod.snd ∘ z)) []
  have hx : (Prod.snd ∘ z) ∘ Fin.natAdd (q + q) = x := by
    funext k
    simp only [z, Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_right]
  have hgeom := item5_sourceBranch_exp_mul_links_le D j a h (Prod.snd ∘ z) e addr.1 hκ τ
  dsimp only at hgeom
  rw [hx] at hgeom
  have hcover : W * Q ≤ (∏ k, V k) * L := hgeom
  obtain ⟨hu, ht⟩ := addr.trimOccurrenceMass_branch_products H Γ mask g l x earlier F τ W tags i
  let U k := trimOccurrenceMass (A k) F (w all) 1 (i k)
  let T p k := trimOccurrenceMass (A k) F (w (fun ts => k = p → tagged ts)) 1 (i k)
  have charge (P : ENNReal) : W * (Q * K * P) ≤ (K * L) * ((∏ k, V k) * P) :=
    calc
      _ = (W * Q) * (K * P) := by ac_rfl
      _ ≤ ((∏ k, V k) * L) * (K * P) := mul_le_mul_left hcover _
      _ = _ := by ac_rfl
  constructor
  · change trimOccurrenceMass C F (w all) W i = W * (Q * K * ∏ k, U k) at hu
    refine hu.trans_le ((charge (∏ k, U k)).trans_eq ?_)
    rw [← Finset.prod_mul_distrib]
  · change trimOccurrenceMass C F (w tagged) W i ≤ W * (Q * K * ∑ p, ∏ k, T p k) at ht
    refine ht.trans ((charge (∑ p, ∏ k, T p k)).trans_eq ?_)
    apply congrArg (fun v => (K * L) * v)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.prod_mul_distrib.symm)

end TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress
