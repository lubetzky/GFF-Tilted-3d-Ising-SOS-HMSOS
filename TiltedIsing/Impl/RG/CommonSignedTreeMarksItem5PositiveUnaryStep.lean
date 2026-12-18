-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryExterior
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryWindow
import Mathlib.Tactic

/-! # The positive-shell unary estimate at the actual source pin -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredAddress

private theorem localComponent_eq_last {D : KernelChart} {j : ℕ}
    (H H' : Hist j) (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord) (c : Item5InputComponent) :
    (Item5CenteredState.localState D).component H' Γ e c =
      (Item5CenteredState.localState D).component H Γ e c := by
  cases e with
  | nil => exact (ordinaryComponent_eq_last H H' hh Γ Γ c).symm
  | cons e es =>
    cases c <;> simp only [Item5CenteredState.component, KernelChart.z, hh]
    simp only [List.cons_ne_nil, and_false, ite_false, Item5CenteredState.prepared,
      KernelChart.sourceInput, Item5CenteredState.localState, KernelChart.z, hh]

/-- The actual row uses only the current history coordinate for its
primitive scalar factors. Earlier histories already enter through the
separate supplied recursive child families. -/
theorem addressChildren_eq_of_last {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j) (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (A B C : Item5RemainderSlot → Item5AddressFamily) :
    addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x A B C =
      addr.addressChildren (D := D) H H Γ Γ' mask g g' l x A B C := by
  have hc (f : SourceWord) (c : Item5InputComponent) :=
    localComponent_eq_last (D := D) H H' hh Γ' f c
  have hz : KernelChart.z H' = KernelChart.z H :=
    congrArg Prod.snd hh.symm
  have hw : addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x =
      addr.wickFactor (D := D) H H Γ Γ' mask g g' l x := by
    unfold wickFactor
    simp only [hc]
  have hreq (i : Fin (r + 1)) : addr.childRequests (D := D) H H' Γ Γ' mask l x i =
      addr.childRequests (D := D) H H Γ Γ' mask l x i := by
    simp only [childRequests, Item5CenteredState.childPart, hc, hz]
  simp only [addressChildren, hw, hreq]

end Item5CenteredAddress

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem sourceWickMarkMassAtPin_unary_toCanonical_le
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (κ b τ : ℝ) (m : ℕ) (y : Pt) (keep : List (Option ℕ) → Prop)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j) (hg : X.paired j = Y.paired j) :
    let H : Hist j := fun i => X.history i.val
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let Q (r : Item5RemainderSlot) :=
      ∑ d ∈ (F.1.lattice j).self r.degree,
        item5SourceUnaryRow r.word H (X.source j) (X.paired j)
          (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) F τ keep
          d.val (r.legs ∘ Fin.cast d.property) (r.positions ∘ Fin.cast d.property)
    X.sourceWickMarkMassAtPin Y F j true κ b τ m y keep ≤
      item5SourceAddressMassAtPin Q κ b s t m y := by
  intro H s t Q
  have hl : H (Fin.last j) = (fun i : Fin (j + 1) => Y.history i.val) (Fin.last j) := hh
  have hrow (r : Item5RemainderSlot) (i : Item5FieldRootAddress r.degree r.word) :
      i.2.addressChildren (D := D) H (fun k => Y.history k.val) (X.source j) (Y.source j)
        i.1.datum.mask (X.paired j).value (Y.paired j).value
        (fun k => r.legs (Fin.cast i.1.external_eq k))
        (fun k => r.positions (Fin.cast i.1.external_eq k))
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) =
      i.2.addressChildren (D := D) H H (X.source j) (X.source j)
        i.1.datum.mask (X.paired j).value (X.paired j).value
        (fun k => r.legs (Fin.cast i.1.external_eq k))
        (fun k => r.positions (Fin.cast i.1.external_eq k))
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) := by
    rw [← hΓ, ← hg]
    exact i.2.addressChildren_eq_of_last (D := D) H (fun k => Y.history k.val) hl _ _ _ _ _ _ _ _ _ _
  refine le_trans ?_ (item5_sourceAddressMassAtPin_exterior_eq D Q κ b s t m y).le
  unfold sourceWickMarkMassAtPin item5SourceAddressMassAtPin
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => mul_le_mul_right ?_ _
  apply Finset.sum_le_sum
  intro π _
  apply mul_le_mul_right
  let r : Item5RemainderSlot := ⟨List.ofFn e.val, n + 2, l, x⟩
  let p := (r.exteriorProbe D π).slot
  let I := ((Item5FieldRootAddress.window (e := p.word) D j (F.1.lattice j) p.positions).filter
    fun i => decide (i.1.siblings = 0) = true)
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let T (J : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
      (g : JetKernelOneStepPairingData D.p) (i : Item5FieldRootAddress p.degree p.word) :=
    (i.2.addressChildren (D := D) H J (X.source j) Γ i.1.datum.mask
      (X.paired j).value g.value (fun k => p.legs (Fin.cast i.1.external_eq k))
      (fun k => p.positions (Fin.cast i.1.external_eq k))
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w
  change (∑ i ∈ I, T (fun k => Y.history k.val) (Y.source j) (Y.paired j) i) ≤ Q p
  calc
    _ = ∑ i ∈ I, T H (X.source j) (X.paired j) i :=
      Finset.sum_congr rfl fun i _ => congrArg (fun A => A.cutoffMass F w) (hrow p i)
    _ ≤ _ := by
      unfold I
      rw [Finset.sum_filter]
      simp only [Item5FieldRootAddress.window, Finset.sum_sigma, Finset.sum_disjSum]
      simp [Item5FieldColor.siblings, Item5FieldColor.datum, Q, T, item5SourceUnaryRow,
        Function.comp_def]
      exact le_rfl

/-- The complete unary sum in the positive-shell induction has the same
constant as the ordinary unary sum, with the source scale factor
(2^{-(m+1)}). The bound holds for every cutoff and ordinary tag predicate. -/
theorem sourceWickMarkMassAtPin_unary_le_of_shellControl
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (τ : ℝ) (m : ℕ) (y : Pt)
    (keep : List (Option ℕ) → Prop)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j) (hg : X.paired j = Y.paired j)
    (g : JetKernelOneStepPairingData D.p)
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell j) c₁ cΓ)
    (hp : X.paired j = rescalePairing g (1 + (X.history j).2))
    (hz : (1 + (X.history j).2) ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (X.history j).2‖) + Real.sqrt cΓ / b ≤ 4 / 5) :
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let R (r : Item5RemainderSlot) := (X.addressRemainderChange Y j r).cutoffMass F w
    X.sourceWickMarkMassAtPin Y F j true κ b τ m y keep ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)) *
        item5SourceAddressMassAtPin R κ b s s m y := by
  intro s w R
  refine (X.sourceWickMarkMassAtPin_unary_toCanonical_le Y F j κ b τ m y keep hh hΓ hg).trans ?_
  unfold item5SourceAddressMassAtPin
  rw [infraredScale_succ, ENNReal.tsum_comm]
  conv_rhs => rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun e => ?_
  let H : Hist j := fun i => X.history i.val
  let u := List.ofFn e.val
  have hu : u ≠ [] := by simp [u, List.ofFn_succ]
  have huL : u.length = m + 1 := List.length_ofFn
  have huP (k : Fin (m + 1)) : anchor (u.get (Fin.cast huL.symm k)) = anchor (e.val k) := by
    simp only [u, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]
  have hsites (v : ℝ) {n : ℕ} (x : Fin n → Pt) :
      wickSpatialSites v (Fin.append x (anchor ∘ u.get)) =
        wickSpatialSites v (Fin.append x (anchor ∘ e.val)) := by
    ext z
    simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · exact ⟨Fin.castAdd _ k, by simp⟩
      · refine ⟨Fin.natAdd n (Fin.cast huL k), ?_⟩
        simpa only [Fin.append_right, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
          using congrArg (fun p : Pt => v • rgIntegerDisplacement p) (huP (Fin.cast huL k)).symm
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · exact ⟨Fin.castAdd _ k, by simp⟩
      · exact ⟨Fin.natAdd n (Fin.cast huL.symm k), by simp only [Fin.append_right,
          Function.comp_apply, huP]⟩
  have hpair : rescalePairing g (1 + KernelChart.z H) = X.paired j := hp.symm
  have hbudget := item5_sourceUnaryMass_le (D := D) u hu H (X.source j) S hκ hb hz hreserve
    (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) F τ keep
  dsimp only at hbudget
  simp only [item5SourceSlice, hsites, hpair, huL] at hbudget
  have hsplit (v : ℝ) (hv : 0 < v) (n k : ℕ) (L : ℝ) :
      ENNReal.ofReal (b ^ n / n.factorial * (v ^ (-engineeringDimension n (m + 1)) *
        (v ^ k * Real.exp L))) =
      ENNReal.ofReal (b ^ n * v ^ (-engineeringDimension n (m + 1)) / n.factorial) *
        ENNReal.ofReal (v ^ k * Real.exp L) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hspos : 0 < infraredScale D.shell j := S.scale_pos
  have htpos : 0 < infraredScale D.shell j / 2 := div_pos hspos (by norm_num)
  simpa only [s, w, R, H, u, ← ENNReal.tsum_mul_left, mul_assoc, hsplit _ hspos,
    hsplit _ htpos] using hbudget

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
