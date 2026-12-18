-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceRequest
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedSiblingTransport

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateField

/-! # The recursive covariance operand under restoration of the source anchor -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)

private theorem unaryTable_reindex
    (site : Fin 1 → Option ℕ) (req : Fin 1 → List Item5ChildRequest)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (ζ z : ℂ) (links : List Item5WickLink)
    (h₀ : (site 0, req 0) = (none, siblingRequests true s 0 ζ))
    (site' : Pt → Fin 1 → Option ℕ) (req' : Pt → Fin 1 → List Item5ChildRequest)
    (z' : Pt → ℂ) (links' : Pt → List Item5WickLink)
    (hl : ∀ t, links' t = [])
    (h₁ : ∀ t, (site' t 0, req' t 0) = (none, siblingRequests true (s.translateSources t) 0 ζ))
    (hr : ∀ t i, List.Forall₂ (Translated t) (req i) (req' t i)) :
    let B (i : Fin 1) := addressList old new marked (site i) (req i)
    let A := ((Item5AddressFamily.product B).scale z).withWickLinks links
    ∃ E : Unit ⊕ (new s).Ix ≃ A.Ix,
      ∀ (t : Pt) (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
        (hm : Item5SlotTransport marked t) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (W : ENNReal) (a : Unit ⊕ (new s).Ix),
        let B' (i : Fin 1) := addressList old new marked (site' t i) (req' t i)
        let A' := ((Item5AddressFamily.product B').scale (z' t)).withWickLinks (links' t)
        let moved := (Equiv.piCongrRight fun i => translateAddressList ho hn hm
          (site i) (site' t i) (hr t i)) (E a)
        trimOccurrenceMass A' F w W moved =
          a.elim (fun _ => 0) (fun i => ‖z' t‖ₑ *
            (‖ζ‖ₑ * trimOccurrenceMass (new (s.translateSources t)) F w W (hn s i))) := by
  intro B A
  let E₀ : Unit ⊕ (new s).Ix ≃ (B 0).Ix :=
    siblingTableEquiv old new marked none true s 0 ζ h₀
  let P : ((i : Fin 1) → (B i).Ix) ≃ (B 0).Ix := Equiv.piUnique _
  refine ⟨E₀.trans P.symm, ?_⟩
  intro t ho hn hm F w W a B' A' moved
  let E₁ : Unit ⊕ (new (s.translateSources t)).Ix ≃ (B' 0).Ix :=
    siblingTableEquiv old new marked none true (s.translateSources t) 0 ζ (h₁ t)
  have hE : P.symm (E₀ a) 0 = E₀ a := P.apply_symm_apply _
  have hmove : moved 0 = E₁ (a.map id (hn s)) := by
    change translateAddressList ho hn hm (site 0) (site' t 0) (hr t 0) (P.symm (E₀ a) 0) = _
    rw [hE]
    have ht := translateAddressList_siblingTableEquiv ho hn hm none none true
      (s := s) (s' := s.translateSources t) rfl 0 0 ζ ζ h₀ (h₁ t) (hr t 0)
      id (hn s) (fun _ => HEq.rfl) a
    simpa only [E₀, E₁, Sum.map_id_id, id_eq] using ht
  have hmass := unaryProductWithLinks_occurrenceMass_eq B' (z' t) (links' t) (hl t) F w W moved
  have htable := trimOccurrenceMass_siblingTableEquiv old new marked none true
    (s.translateSources t) 0 ζ (h₁ t) F w W (a.map id (hn s))
  rw [hmove] at hmass
  change trimOccurrenceMass (B' 0) F w W (E₁ (a.map id (hn s))) = _ at htable
  refine hmass.trans ((congrArg (‖z' t‖ₑ * ·) htable).trans ?_)
  cases a with
  | inl => simp [addressFamily, Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
  | inr => rfl

private theorem unaryCovariance_occurrence_reindex_of_requests
    {D : KernelChart} {j q n : ℕ} {e : SourceWord} (he : e ≠ [])
    {f : GaussianOccurrenceFamily (Fin 1) (q + q + n)} (v : Item5CenteredAddress f e)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (mask : (i : Fin 1) → (Fin (f.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (ζ : ℂ)
    (h₀ : v.childRequests (D := D) H K Γ Γ' mask l x 0 = siblingRequests true s 0 ζ)
    (h₁ : ∀ t : Pt, ((translateWord t) v).childRequests (D := D) H K Γ Γ' mask l
      (fun i => x i + t) 0 = siblingRequests true (s.translateSources t) 0 ζ) :
    let A := v.addressChildren (r := 0) (D := D) H K Γ Γ' mask g g' l x old new marked
    ∃ E : Unit ⊕ (new s).Ix ≃ A.Ix,
      ∀ (t : Pt) (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
        (hm : Item5SlotTransport marked t) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (W : ENNReal) (a : Unit ⊕ (new s).Ix),
        let v' := translateWord t v
        let x' := fun i => x i + t
        let A' := v'.addressChildren (r := 0) (D := D) H K Γ Γ' mask g g' l x' old new marked
        let i' := v.translateChildAddresses (r := 0) (D := D) t H K Γ Γ' mask g g' l x ho hn hm (E a)
        trimOccurrenceMass A' F w W i' =
          a.elim (fun _ => 0) (fun i => ‖v'.wickFactor (D := D) H K Γ Γ' mask g g' l x'‖ₑ *
            (‖ζ‖ₑ * trimOccurrenceMass (new (s.translateSources t)) F w W (hn s i))) := by
  unfold addressChildren translateChildAddresses
  dsimp only
  refine unaryTable_reindex _ _ old new marked s ζ _ _ ?_ _ _ _ _ ?_ ?_
    (fun t i => v.childRequests_translateWord (D := D) t H K Γ Γ' mask l x i)
  · simp only [subword_fin_one, he, and_false, false_and, ite_false, h₀]
  · intro t
    exact List.length_eq_zero_iff.mp (List.length_ofFn.trans
      (renormalizedVertexBBF_residual_degree ((translateWord t) v).2.1.1.property
        ((translateWord t) v).2.1.2.val).1)
  · intro t
    have he' : e.map (item5TranslateSource t) ≠ [] := fun h => he (List.map_eq_nil_iff.mp h)
    simp only [subword_fin_one, he', and_false, false_and, ite_false, h₁ t]

open Classical in
/-- The child occurrence selected by a unary covariance mark is read at
the same relative index at every absolute source anchor. The other
request has zero mass, and the unique child carries all the tags and links. -/
theorem unaryCovariance_occurrence_reindex
    {D : KernelChart} {j : ℕ} {e : SourceWord} (he : e ≠ [])
    (d : JetKernelOneStepCanonicalSelfIndex) (v : Item5CenteredAddress d.datum.family e)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (hc : v.2.2.2.1 0 (Finset.mem_univ 0) = .regular)
    (k : Fin v.2.1.1.val.toList.length ⊕
      (Fin (d.datum.pairs - v.2.1.1.val.toList.length) ×
        Fin (d.datum.pairs - v.2.1.1.val.toList.length)))
    (hm : v.2.2.2.2 = .inr k)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) :
    let mask := d.datum.mask
    let s := v.childSlot l x 0
    let ζ := if mask 0 s.legs then (1 + KernelChart.z K)⁻¹ ^ (s.degree / 2) else 0
    let A := v.addressChildren (r := 0) (D := D) H K Γ Γ' mask g g' l x old new marked
    ∃ E : Unit ⊕ (new s).Ix ≃ A.Ix,
      ∀ (t : Pt) (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
        (hm : Item5SlotTransport marked t) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (W : ENNReal) (a : Unit ⊕ (new s).Ix),
        let v' := translateWord t v
        let x' := fun i => x i + t
        let A' := v'.addressChildren (r := 0) (D := D) H K Γ Γ' mask g g' l x' old new marked
        let i' := v.translateChildAddresses (r := 0) (D := D) t H K Γ Γ' mask g g' l x ho hn hm (E a)
        trimOccurrenceMass A' F w W i' =
          a.elim (fun _ => 0) (fun i => ‖v'.wickFactor (D := D) H K Γ Γ' mask g g' l x'‖ₑ *
            (‖ζ‖ₑ * trimOccurrenceMass (new (s.translateSources t)) F w W (hn s i))) := by
  intro mask s ζ A
  have hs := v.childRequests_unaryCovariance_eq_newRemainder (D := D) he d H K Γ Γ' l x hc k hm
  refine unaryCovariance_occurrence_reindex_of_requests (D := D) he v H K Γ Γ' g g' mask l x
    old new marked s ζ hs ?_
  intro t
  have he' : e.map (item5TranslateSource t) ≠ [] := fun h => he (List.map_eq_nil_iff.mp h)
  let s' := ((translateWord t) v).childSlot (n := d.datum.external) l (fun i => x i + t) 0
  have hslot : s' = s.translateSources t :=
    v.childSlot_translateWord (n := d.datum.external) t l x 0
  have hreq := ((translateWord t) v).childRequests_unaryCovariance_eq_newRemainder (D := D)
    he' d H K Γ Γ' l (fun i => x i + t) hc k hm
  let ζ' := if mask 0 s'.legs then (1 + KernelChart.z K)⁻¹ ^ (s'.degree / 2) else 0
  have hreq' : ((translateWord t) v).childRequests (D := D) (n := d.datum.external)
      H K Γ Γ' mask l (fun i => x i + t) 0 = siblingRequests true s' 0 ζ' := hreq
  have legs_congr {p q : Item5RemainderSlot} (h : p = q) : HEq p.legs q.legs := by
    subst q
    rfl
  have hlegEq : HEq s'.legs (s.translateSources t).legs := legs_congr hslot
  have hlegs : s'.legs = s.legs := eq_of_heq hlegEq
  have hdegreeEq : s'.degree = (s.translateSources t).degree :=
    congrArg Item5RemainderSlot.degree hslot
  have hdegree : s'.degree = s.degree := hdegreeEq
  have hζ : ζ' = ζ := by
    exact congrArg₂ (fun (y : Fin (d.datum.family.words 0).length → JetLeg) (n : ℕ) =>
      if mask 0 y then (1 + KernelChart.z K)⁻¹ ^ (n / 2) else 0) hlegs hdegree
  exact hreq'.trans (congrArg₂ (fun p a => siblingRequests true p 0 a) hslot hζ)

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
