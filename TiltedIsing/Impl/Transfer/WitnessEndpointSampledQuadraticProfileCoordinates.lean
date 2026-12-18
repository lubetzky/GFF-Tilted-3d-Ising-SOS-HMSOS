-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticColorReadout
import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
import Mathlib.Tactic

/-! # Original site rows and fixed-colour occurrence coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. This bijection separates the labels of a retained
colour profile from the spatial rows. The complete word order remains
the original order under the occurrence enumeration. -/
@[expose] noncomputable def witnessEndpointSampledProfileRowsEquiv
    {m : ℕ} (d : JetKernelOneStepColorDatum m) (X : Type*) :
    {z : (i : Fin m) → Fin (d.degree i + 2) → JetLeg × X //
        (fun i k => decide ((z i k).1.1.val % 2 = 0)) = d.color} ≃
      {L : Fin (d.pairs + d.pairs + d.external) → JetLeg //
        ∀ i, (fun k => decide ((L ((d.family.words i).get k)).1.val % 2 = 0)) =
          fun k => d.color i (Fin.cast (d.length i) k)} ×
      ((i : Fin m) → Fin (d.family.words i).length → Unit × X) := by
  let W := jetKernelOneStepWordEquiv d.family JetLeg
  let length (i : Fin m) := finCongr (d.length i)
  let E : ((i : Fin m) → Fin (d.degree i + 2) → JetLeg × X) ≃
      (Fin (d.pairs + d.pairs + d.external) → JetLeg) ×
        ((i : Fin m) → Fin (d.family.words i).length → Unit × X) :=
    { toFun := fun z =>
        (W.symm (fun i k => (z i (length i k)).1), fun i k => ((), (z i (length i k)).2))
      invFun := fun e i k => (W e.1 i ((length i).symm k), (e.2 i ((length i).symm k)).2)
      left_inv := by
        intro z
        funext i k
        simp only [Equiv.apply_symm_apply, Prod.mk.eta]
      right_inv := by
        intro e
        dsimp only
        congr 1
        apply W.injective
        rw [Equiv.apply_symm_apply]
        funext i k
        simp only [Equiv.symm_apply_apply] }
  let Mask (L : Fin (d.pairs + d.pairs + d.external) → JetLeg) :=
    ∀ i, (fun k => decide ((W L i k).1.val % 2 = 0)) = fun k => d.color i (length i k)
  let pack :
      {p : (Fin (d.pairs + d.pairs + d.external) → JetLeg) ×
          ((i : Fin m) → Fin (d.family.words i).length → Unit × X) // Mask p.1} ≃
        {L // Mask L} × ((i : Fin m) → Fin (d.family.words i).length → Unit × X) :=
    { toFun := fun p => (⟨p.val.1, p.property⟩, p.val.2)
      invFun := fun p => ⟨(p.1.val, p.2), p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (E.subtypeEquiv (fun z => ?_)).trans pack
  change ((fun i k => decide ((z i k).1.1.val % 2 = 0)) = d.color) ↔
    ∀ i, (fun k => decide ((W (E z).1 i k).1.val % 2 = 0)) =
      fun k => d.color i (length i k)
  have h (i : Fin m) (k : Fin (d.family.words i).length) :
      W (E z).1 i k = (z i (length i k)).1 :=
    congrFun (congrFun (W.apply_symm_apply _) i) k
  constructor
  · intro hc i
    funext k
    rw [h]
    exact congrFun (congrFun hc i) (length i k)
  · intro hc
    funext i k
    have he := congrFun (hc i) ((length i).symm k)
    rwa [h, Equiv.apply_symm_apply] at he

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The labels and the spatial rows recover every
original slot, also when several slots share a site or a label. -/
theorem witnessEndpoint_sampledProfileRowsEquiv_apply
    {m : ℕ} (d : JetKernelOneStepColorDatum m) (X : Type*)
    (z : {z : (i : Fin m) → Fin (d.degree i + 2) → JetLeg × X //
        (fun i k => decide ((z i k).1.1.val % 2 = 0)) = d.color})
    (i : Fin m) (k : Fin (d.family.words i).length) :
    let e := witnessEndpointSampledProfileRowsEquiv d X z
    (e.1.val ((d.family.words i).get k), (e.2 i k).2) = z.val i (Fin.cast (d.length i) k) := by
  intro e
  refine Prod.ext ?_ rfl
  exact congrFun (congrFun
    ((jetKernelOneStepWordEquiv d.family JetLeg).apply_symm_apply
      (fun i k => (z.val i (Fin.cast (d.length i) k)).1)) i) k

/-- Reconstructing a site-word index from the profile coordinates preserves
the index at which the original marked or unmarked coefficient is read. -/
theorem witnessEndpoint_sampledProfile_siteWordIndex
    (Γ : AddSubgroup (ℤ × ℤ)) {m n : ℕ} (d : JetKernelOneStepColorDatum m)
    (f : Fin m → Fin (2 * n)) (hf : ∀ i, (f i).val = d.degree i)
    (z : {z : (i : Fin m) → Fin (d.degree i + 2) → JetLeg × ((ℤ × ℤ) ⧸ Γ) //
        (fun i k => decide ((z i k).1.1.val % 2 = 0)) = d.color})
    (i : Fin m) :
    let e := witnessEndpointSampledProfileRowsEquiv d ((ℤ × ℤ) ⧸ Γ) z
    let h := (d.length i).trans (congrArg (· + 2) (hf i).symm)
    let L (k : Fin (d.family.words i).length) := e.1.val ((d.family.words i).get k)
    (⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm
      (fun k => (L (Fin.cast h.symm k), (e.2 i (Fin.cast h.symm k)).2))⟩ :
      FiniteVolumeBBFSiteWordIndex Γ n) =
      ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm
        (fun k => z.val i (Fin.cast (congrArg (· + 2) (hf i)) k))⟩ := by
  intro e h L
  have heq (k : Fin ((f i).val + 2)) :
      (L (Fin.cast h.symm k), (e.2 i (Fin.cast h.symm k)).2) =
        z.val i (Fin.cast (congrArg (· + 2) (hf i)) k) := by
    have hrow := witnessEndpoint_sampledProfileRowsEquiv_apply d ((ℤ × ℤ) ⧸ Γ) z i (Fin.cast h.symm k)
    simpa only [L, e, Fin.cast_cast] using hrow
  exact congrArg (fun v : Fin ((f i).val + 2) → JetLeg × ((ℤ × ℤ) ⧸ Γ) =>
    (⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm v⟩ : FiniteVolumeBBFSiteWordIndex Γ n))
    (funext heq)

/-- The slot used by the signed readout is the original slot of its
complete word. This identifies the owner and the index simultaneously. -/
theorem witnessEndpoint_sampledProfile_slot
    {m : ℕ} (d : JetKernelOneStepColorDatum m)
    (j : Fin (d.pairs + d.pairs + d.external)) :
    let f i := d.degree i + 2
    let slot := jetKernelOneStepInputEnum f
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let σ := firstTreeBalancedRoleEnum role d.balanced
    slot.symm (σ j) = ⟨d.family.owner j,
      Fin.cast (d.length (d.family.owner j)) (d.family.wordSlot j)⟩ := by
  intro f slot role σ
  have h := witnessEndpoint_sampledColorWordCoordinates d
    (Y := JetKernelOneStepInputSlots f) (fun i k => ⟨i, k⟩)
    (d.family.owner j) (d.family.wordSlot j)
  change slot.symm (σ ((d.family.words (d.family.owner j)).get (d.family.wordSlot j))) = _ at h
  exact (congrArg (slot.symm ∘ σ) (d.family.get_wordSlot j)).symm.trans h

/-- Substituting the label and position rows in the ordered occurrence
coordinates recovers the input assignment used by the signed coefficient. -/
theorem witnessEndpoint_sampledProfile_occurrence
    {m : ℕ} (d : JetKernelOneStepColorDatum m) (X : Type*)
    (z : {z : (i : Fin m) → Fin (d.degree i + 2) → JetLeg × X //
        (fun i k => decide ((z i k).1.1.val % 2 = 0)) = d.color})
    (j : Fin (d.pairs + d.pairs + d.external)) :
    let f i := d.degree i + 2
    let slot := jetKernelOneStepInputEnum f
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let σ := firstTreeBalancedRoleEnum role d.balanced
    let p := witnessEndpointSampledProfileRowsEquiv d X z
    (p.1.val j, (p.2 (d.family.owner j) (d.family.wordSlot j)).2) =
      z.val (slot.symm (σ j)).1 (slot.symm (σ j)).2 := by
  intro f slot role σ p
  have h := witnessEndpoint_sampledProfileRowsEquiv_apply d X z (d.family.owner j)
    (d.family.wordSlot j)
  have hslot : slot.symm (σ j) =
      ⟨d.family.owner j, Fin.cast (d.length (d.family.owner j)) (d.family.wordSlot j)⟩ :=
    witnessEndpoint_sampledProfile_slot d j
  refine Eq.trans ?_ (h.trans (congrArg (fun s : JetKernelOneStepInputSlots f => z.val s.1 s.2) hslot.symm))
  exact congrArg (fun k => (p.1.val k, (p.2 (d.family.owner j) (d.family.wordSlot j)).2))
    (d.family.get_wordSlot j).symm

private theorem sum_profile_rows {A B Y E : Type*} [Fintype A] [Fintype B] [Fintype Y]
    [AddCommMonoid E] (mask : A → Prop) [DecidablePred mask]
    (coords : Y ≃ {a // mask a} × B) (term : A → B → E) :
    (∑ y, term (coords y).1.val (coords y).2) = ∑ a ∈ Finset.univ.filter mask, ∑ b, term a b := by
  calc
    _ = ∑ p : {a // mask a} × B, term p.1.val p.2 := coords.sum_comp _
    _ = ∑ a : {a // mask a}, ∑ b, term a.val b := Fintype.sum_prod_type _
    _ = _ := (Finset.sum_subtype (Finset.univ.filter mask)
      (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun a : A => ∑ b, term a b)).symm

/-- The fixed-profile sum splits into a sum over its occurrence labels and
a sum over positions. The summand may still carry its exterior sign. -/
theorem witnessEndpoint_sampledProfile_sum
    {m : ℕ} (d : JetKernelOneStepColorDatum m) {X E : Type*}
    [Fintype X] [AddCommMonoid E]
    (term : (Fin (d.pairs + d.pairs + d.external) → JetLeg) →
      ((i : Fin m) → Fin (d.family.words i).length → Unit × X) → E) :
    let Profile := {z : (i : Fin m) → Fin (d.degree i + 2) → JetLeg × X //
      (fun i k => decide ((z i k).1.1.val % 2 = 0)) = d.color}
    let mask (L : Fin (d.pairs + d.pairs + d.external) → JetLeg) :=
      ∀ i, (fun k => decide ((L ((d.family.words i).get k)).1.val % 2 = 0)) =
        fun k => d.color i (Fin.cast (d.length i) k)
    let coords := witnessEndpointSampledProfileRowsEquiv d X
    (∑ y : Profile, term (coords y).1.val (coords y).2) =
      ∑ L ∈ Finset.univ.filter mask, ∑ y, term L y := by
  intro Profile mask coords
  exact sum_profile_rows mask coords term

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Each complete-word profile fixes the colours of
all contracted slots of its signed occurrence family. -/
theorem witnessEndpoint_sampledProfile_fastColors
    {m : ℕ} (d : JetKernelOneStepColorDatum m)
    (L : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (hL : ∀ i, (fun k => decide ((L ((d.family.words i).get k)).1.val % 2 = 0)) =
      fun k => d.color i (Fin.cast (d.length i) k)) :
    (∀ i : Fin d.pairs, (L (Fin.castAdd d.external (Fin.castAdd d.pairs i))).1.val % 2 = 0) ∧
      (∀ i : Fin d.pairs, (L (Fin.castAdd d.external (Fin.natAdd d.pairs i))).1.val % 2 = 1) := by
  let f i := d.degree i + 2
  let slot := jetKernelOneStepInputEnum f
  let role := jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
  let σ := firstTreeBalancedRoleEnum role d.balanced
  let labels (i : Fin m) (j : Fin (f i)) := L (σ.symm (slot ⟨i, j⟩))
  have hc (i : Fin m) (j : Fin (f i)) :
      decide ((labels i j).1.val % 2 = 0) = d.color i j := by
    let k := Fin.cast (d.length i).symm j
    have he := congrFun (hL i) k
    have hslot := witnessEndpoint_sampledColorWordCoordinates d
      (fun i j => labels i j) i k
    change L (σ.symm (slot (slot.symm (σ ((d.family.words i).get k))))) =
      labels i (Fin.cast (d.length i) k) at hslot
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hslot
    rw [hslot] at he
    simpa only [k, Fin.cast_cast, Fin.cast_eq_self] using he
  have hr : jetKernelOneStepInputRole d.selection labels = role :=
    finiteVolumeBBF_inputRole_eq_of_color _ _ _ hc
  have hrole (k : Fin (d.pairs + d.pairs + d.external)) :
      role (σ k) = if (slot.symm (σ k)).2 ∈ (d.selection (slot.symm (σ k)).1).val then
        .external else if (L k).1.val % 2 = 0 then .fastBlack else .fastWhite := by
    refine (congrFun hr (σ k)).symm.trans ?_
    change (if (slot.symm (σ k)).2 ∈ (d.selection (slot.symm (σ k)).1).val then
      FirstTreeFieldRole.external else if (labels (slot.symm (σ k)).1 (slot.symm (σ k)).2).1.val % 2 = 0
      then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = _
    have hl : labels (slot.symm (σ k)).1 (slot.symm (σ k)).2 = L k := by
      simp only [labels, Sigma.eta, Equiv.apply_symm_apply]
      exact congrArg L (σ.symm_apply_apply k)
    rw [hl]
  constructor
  · intro i
    have hb := (hrole (Fin.castAdd d.external (Fin.castAdd d.pairs i))).symm.trans
      (firstTreeBalancedRoleEnum_black role d.balanced i)
    split at hb
    · contradiction
    · split at hb <;> simp_all
  · intro i
    have hw := (hrole (Fin.castAdd d.external (Fin.natAdd d.pairs i))).symm.trans
      (firstTreeBalancedRoleEnum_white role d.balanced i)
    split at hw
    · contradiction
    · split at hw
      · contradiction
      · omega

end TiltedIsing.Impl.Transfer
