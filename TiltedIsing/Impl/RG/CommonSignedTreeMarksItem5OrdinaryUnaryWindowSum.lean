-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryWindow

import Mathlib.Tactic

/-! # The regular center sum at an actual inherited unary datum -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredAddress

variable {q n j : ℕ} {D : KernelChart}
  {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}

private theorem addressChildren_unary_of_inheritedMark
    (addr : Item5CenteredAddress a []) (H H' : Hist j)
    (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hm : addr.2.2.2.2 = .inl 0) :
    addr.addressChildren (D := D) H H' Γ Γ' mask g g l x old new marked =
      addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked := by
  have hw : addr.wickFactor (D := D) H H' Γ Γ' mask g g l x =
      addr.wickFactor (D := D) H H Γ Γ mask g g l x := by
    simp only [wickFactor, hm, item5WickMarkCovarianceFactor]
  have hreq (i : Fin 1) :
      addr.childRequests (D := D) H H' Γ Γ' mask l x i =
        addr.childRequests (D := D) H H Γ Γ mask l x i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [addr.childRequests_ordinary_inherited H H' hh Γ Γ' mask l x 0 hm,
      addr.childRequests_ordinary_inherited H H rfl Γ Γ mask l x 0 hm]
  simp only [addressChildren, hw, hreq]

/-- Once a complete unary center is fixed, at most one address can
contribute an inherited mark. The retained occurrence order and the
contraction center cutoff are kept in the bound. -/
theorem sum_cutoffMass_inheritedUnary_le
    (H H' : Hist j) (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (S : SourceWord → Finset Item5InputComponent)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (h : ChannelIx a) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let adj (z : Fin (q + q) → JetLeg × Pt) : Item5CenteredAddress a [] :=
      ⟨fun k => k.elim0, h, z, fun _ _ => .regular, .inl 0⟩
    (∑ v ∈ window (a := a) (e := []) Z S,
      (v.addressChildren (D := D) H H' Γ Γ' mask g g l x old new marked).cutoffMass F w) ≤
      ∑ z ∈ Z, ((adj z).addressChildren (D := D) H H Γ Γ mask g g l x old new marked).cutoffMass F w := by
  intro w adj
  let good (v : Item5CenteredAddress a []) : Prop :=
    v.2.2.2.2 = .inl 0 ∧ v.2.2.2.1 0 (Finset.mem_univ 0) = .regular
  let f (v : Item5CenteredAddress a []) :=
    (v.addressChildren (D := D) H H' Γ Γ' mask g g l x old new marked).cutoffMass F w
  let G (z : Fin (q + q) → JetLeg × Pt) :=
    ((adj z).addressChildren (D := D) H H Γ Γ mask g g l x old new marked).cutoffMass F w
  let W := window (a := a) (e := []) Z S
  have hz (v : Item5CenteredAddress a []) (hv : ¬ good v) : f v = 0 := by
    apply v.cutoffMass_ordinary_inherited_eq_zero H H' hh Γ Γ' mask g l x old new marked F τ keep
    intro i hi hc
    have he : i = 0 := Fin.ext (by omega)
    subst i
    exact hv ⟨hi, hc⟩
  have he (v : Item5CenteredAddress a []) (hv : good v) : v = adj v.2.2.1 := by
    have hs : v.2.1 = h := (unaryChannel_subsingleton a).allEq _ _
    rcases v with ⟨owner, hist, center, comp, mark⟩
    dsimp only at hs
    subst hist
    have hOwner : owner = (fun k : Fin ([] : SourceWord).length => k.elim0) := by
      funext k
      exact k.elim0
    have hComp : comp = fun _ _ => .regular := by
      funext k hk
      have hk₀ : k = 0 := Fin.ext (by omega)
      subst k
      exact hv.2
    dsimp only [good] at hv
    rw [hOwner, hComp, hv.1]
  change ∑ v ∈ W, f v ≤ ∑ z ∈ Z, G z
  calc
    _ = ∑ v ∈ W.filter good, f v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : good v
      · rw [ite_eq_left hv]
      · rw [ite_eq_right hv, hz v hv]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_injOn (fun v : Item5CenteredAddress a [] => v.2.2.1)
      · intro u hu v hv huv
        rw [he u (Finset.mem_filter.mp hu).2, he v (Finset.mem_filter.mp hv).2]
        exact congrArg adj huv
      · intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        exact ((mem_window Z S v).mp (Finset.mem_filter.mp hv).1).1
      · intro v hv
        have hgood := (Finset.mem_filter.mp hv).2
        change f v ≤ G v.2.2.1
        unfold f
        rw [v.addressChildren_unary_of_inheritedMark H H' hh Γ Γ' mask g l x old new marked hgood.1]
        exact le_of_eq (congrArg (fun u => (u.addressChildren (D := D) H H Γ Γ mask g g
          l x old new marked).cutoffMass F w) (he v hgood))
      · intro _ _ _
        exact bot_le

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
