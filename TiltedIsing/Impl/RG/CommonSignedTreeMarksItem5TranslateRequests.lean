-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceProbeTranslate
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateWickLabel
import Mathlib.Data.List.Forall2

/-! # Reindexing recursive requests without imposing covariance on their coefficients -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- An occurrence equivalence for arbitrary allocated words, prior to
pinning a positive source. Empty allocations use the same recursion. -/
abbrev Item5SlotTransport (A : Item5RemainderSlot → Item5AddressFamily) (t : Pt) :=
  ∀ s, (A s).Ix ≃ (A (s.translateSources t)).Ix

namespace Item5ChildRequest

/-- Request addresses depend on the kind and input query of each request.
Leaf coefficients may vary with the absolute source edge. -/
inductive Translated (t : Pt) : Item5ChildRequest → Item5ChildRequest → Prop
  | localTerm (z z' : ℂ) : Translated t (.localTerm z) (.localTerm z')
  | old (s : Item5RemainderSlot) (z z' : ℂ) :
      Translated t (.oldRemainder s z) (.oldRemainder (s.translateSources t) z')
  | new (s : Item5RemainderSlot) (z z' : ℂ) :
      Translated t (.newRemainder s z) (.newRemainder (s.translateSources t) z')
  | marked (s : Item5RemainderSlot) (z z' : ℂ) :
      Translated t (.markedRemainder s z) (.markedRemainder (s.translateSources t) z')

/-- Transport one translated leaf or remainder request. -/
noncomputable def translateAddress {old new marked : Item5RemainderSlot → Item5AddressFamily}
    {t : Pt} (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t) (site site' : Option ℕ)
    {a b : Item5ChildRequest} (h : Translated t a b) :
    (addressFamily old new marked site a).Ix ≃ (addressFamily old new marked site' b).Ix := by
  cases a <;> cases b <;> try (exfalso; cases h <;> done)
  · cases site <;> cases site' <;> exact Equiv.refl Unit
  · rename_i s _ s' _
    have hs : s' = s.translateSources t := by cases h; rfl
    subst s'
    cases site <;> cases site' <;> exact ho s
  · rename_i s _ s' _
    have hs : s' = s.translateSources t := by cases h; rfl
    subst s'
    cases site <;> cases site' <;> exact hn s
  · rename_i s _ s' _
    have hs : s' = s.translateSources t := by cases h; rfl
    subst s'
    cases site <;> cases site' <;> exact hm s

/-- The ordered list retains each recursive occurrence at its original
request index, including zero-coefficient requests. -/
noncomputable def translateAddressList {old new marked : Item5RemainderSlot → Item5AddressFamily}
    {t : Pt} (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t) (site site' : Option ℕ)
    {as bs : List Item5ChildRequest} (h : List.Forall₂ (Translated t) as bs) :
    (addressList old new marked site as).Ix ≃ (addressList old new marked site' bs).Ix :=
  Equiv.sigmaCongr (finCongr h.length_eq) fun i =>
    translateAddress ho hn hm site site' (h.get i.isLt ((finCongr h.length_eq) i).isLt)

end Item5ChildRequest

/-- Translating an ordered word commutes with allocation to a child. -/
theorem item5_subword_translate {r : ℕ} (e : SourceWord) (t : Pt)
    (owner : Fin e.length → Fin r) (i : Fin r) :
    subword (e.map (item5TranslateSource t))
      (fun k => owner (Fin.cast (List.length_map (as := e) (item5TranslateSource t)) k)) i =
      (subword e owner i).map (item5TranslateSource t) := by
  let f := item5TranslateSource t
  unfold subword
  rw [List.map_filterMap]
  have hlist :
      (List.ofFn fun k : Fin (e.map f).length =>
        (owner (Fin.cast (List.length_map (as := e) f) k), (e.map f).get k)) =
      (List.ofFn fun k : Fin e.length => (owner k, e.get k)).map
        (fun z => (z.1, f z.2)) := by
    rw [List.map_ofFn]
    refine (List.ofFn_congr (List.length_map (as := e) f) _).trans ?_
    congr 1
    funext k
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, List.get_eq_getElem,
      List.getElem_map]
    rfl
  change _ = _
  rw [hlist, List.filterMap_map]
  apply congrArg (fun a => List.filterMap a (List.ofFn fun k : Fin e.length => (owner k, e.get k)))
  funext z
  by_cases hz : z.1 = i <;> simp [hz, f]

/-- Translate all occurrences of a complete label by translating its
centers and retained positions. -/
theorem item5_occurrences_translate {q n : ℕ}
    (z : Fin (q + q) → JetLeg × Pt) (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    jetKernelOneStepOccurrences (item5TranslateCenters (q + q) t z) a (fun i => x i + t) =
      item5TranslateCenters (q + q + n) t (jetKernelOneStepOccurrences z a x) := by
  have hcenter (N : ℕ) (v : Fin N → JetLeg × Pt) (k : Fin N) :
      item5TranslateCenters N t v k = ((v k).1, (v k).2 + t) := rfl
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [jetKernelOneStepOccurrences, hcenter, Fin.append_left, Fin.append_right]

namespace Item5CenteredAddress

variable {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
  {e : SourceWord} {D : KernelChart} {j : ℕ}

/-- Simultaneously move the centers and translate the source allocation. -/
noncomputable def translateWord (t : Pt) :
    Item5CenteredAddress a e ≃ Item5CenteredAddress a (e.map (item5TranslateSource t)) :=
  Equiv.sigmaCongr (Equiv.arrowCongr (finCongr (List.length_map (as := e)
    (item5TranslateSource t))).symm (Equiv.refl _)) fun _ =>
      Equiv.sigmaCongrRight fun _ => Equiv.sigmaCongr (item5TranslateCenters (q + q) t)
        fun _ => Equiv.refl _

theorem childSlot_translateWord (addr : Item5CenteredAddress a e) (t : Pt)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    ((translateWord t) addr).childSlot l (fun k => x k + t) i =
      (addr.childSlot l x i).translateSources t := by
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let z' := jetKernelOneStepOccurrences (item5TranslateCenters (q + q) t addr.2.2.1)
    l (fun k => x k + t)
  change (⟨subword (e.map (item5TranslateSource t))
        (fun k => addr.1 (Fin.cast (List.length_map (as := e) (item5TranslateSource t)) k)) i,
      (a.words i).length, fun k => (z' ((a.words i).get k)).1,
      fun k => (z' ((a.words i).get k)).2⟩ : Item5RemainderSlot) =
    ⟨(subword e addr.1 i).map (item5TranslateSource t), (a.words i).length,
      fun k => (z ((a.words i).get k)).1, fun k => (z ((a.words i).get k)).2 + t⟩
  have hz : z' = item5TranslateCenters (q + q + n) t z :=
    item5_occurrences_translate addr.2.2.1 l x t
  rw [item5_subword_translate, hz]
  rfl

theorem childRequests_translateWord (addr : Item5CenteredAddress a e) (t : Pt)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    List.Forall₂ (Item5ChildRequest.Translated t)
      (addr.childRequests (D := D) H H' Γ Γ' mask l x i)
      (((translateWord t) addr).childRequests (D := D) H H' Γ Γ' mask l (fun k => x k + t) i) := by
  classical
  have hs := addr.childSlot_translateWord t l x i
  have hm : ((translateWord t) addr).2.2.2.2 = addr.2.2.2.2 := rfl
  simp only [childRequests, hs, hm]
  split
  · split
    · exact .cons (.localTerm ..) (.cons (.old ..) (.cons (.marked ..) .nil))
    · split
      · exact .cons (.localTerm ..) (.cons (.new ..) .nil)
      · exact .cons (.localTerm ..) (.cons (.old ..) .nil)
  · exact .cons (.localTerm ..) (.cons (.new ..) .nil)

end Item5CenteredAddress

namespace Item5CenteredUnmarkedAddress

variable {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
  {e : SourceWord} {D : KernelChart} {j : ℕ}

/-- The unchanged label has the same translation of source allocations
and centers as the marked label. -/
noncomputable def translateWord (t : Pt) :
    Item5CenteredUnmarkedAddress a e ≃ Item5CenteredUnmarkedAddress a (e.map (item5TranslateSource t)) :=
  Equiv.sigmaCongr (Equiv.arrowCongr (finCongr (List.length_map (as := e)
    (item5TranslateSource t))).symm (Equiv.refl _)) fun _ =>
      Equiv.sigmaCongrRight fun _ => Equiv.prodCongr (item5TranslateCenters (q + q) t)
        (Equiv.refl _)

theorem childSlot_translateWord (addr : Item5CenteredUnmarkedAddress a e) (t : Pt)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    ((translateWord t) addr).childSlot l (fun k => x k + t) i =
      (addr.childSlot l x i).translateSources t := by
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let z' := jetKernelOneStepOccurrences (item5TranslateCenters (q + q) t addr.2.2.1)
    l (fun k => x k + t)
  change (⟨subword (e.map (item5TranslateSource t))
        (fun k => addr.1 (Fin.cast (List.length_map (as := e) (item5TranslateSource t)) k)) i,
      (a.words i).length, fun k => (z' ((a.words i).get k)).1,
      fun k => (z' ((a.words i).get k)).2⟩ : Item5RemainderSlot) =
    ⟨(subword e addr.1 i).map (item5TranslateSource t), (a.words i).length,
      fun k => (z ((a.words i).get k)).1, fun k => (z ((a.words i).get k)).2 + t⟩
  have hz : z' = item5TranslateCenters (q + q + n) t z :=
    item5_occurrences_translate addr.2.2.1 l x t
  rw [item5_subword_translate, hz]
  rfl

theorem childRequests_translateWord (addr : Item5CenteredUnmarkedAddress a e) (t : Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    List.Forall₂ (Item5ChildRequest.Translated t)
      (addr.childRequests (D := D) H Γ mask l x i)
      (((translateWord t) addr).childRequests (D := D) H Γ mask l (fun k => x k + t) i) := by
  simp only [childRequests, addr.childSlot_translateWord t l x i]
  exact .cons (.localTerm ..) (.cons (.old ..) .nil)

end Item5CenteredUnmarkedAddress

end TiltedIsing.Impl.RG.Packet3
