-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedPairLaw
public import TiltedIsing.Impl.Interface.InterfaceMarkedFamilyBudgetBridge
public import TiltedIsing.Impl.Interface.InterfaceMarkedExceptionalUnion
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionConnection
public import TiltedIsing.Impl.Sos.ConditionalLocalityBallGeometry

/-! # The exceptional pair mass from the connection estimate

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]): the pair-law
mass of the exceptional pairs of a finite cutoff is bounded by the connecting-union estimate
(`interfacePerturbedConnection_le_of_two_alternatives`, i.e. `lem:connecting-union-budget`) applied
to the collections `ξ = (𝒳, ℳ)` of specified groups and marks of the two copies.

This file is generic: the group type, change sets and footprints are arbitrary.  The inputs that
the geometry and the renormalization side must supply are explicit hypotheses of
`interfacePerturbedPairMass_le_of_connection`: connectedness and overlap of footprints
(`gfoot`, `mfoot`), the per-group change count, the enhanced a priori budget `hbud`
(`eq:interface-perturbed-marked-two-copy-budget`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), and the witness alternative
`hwit` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Interface.QuotientBudget
open MeasureTheory Filter Topology
open scoped Classical ENNReal
noncomputable section

section Measure

/-- The probability mass function of a nonnegative weight family of total mass one on a finite
carrier. -/
def interfacePairPMF {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    (h1 : ∑ ω, f ω = 1) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (f ω))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => hf ω, h1, ENNReal.ofReal_one])

/-- The mass of an event under the pair law, as the `ENNReal` mass of the associated probability
mass function on the finite carrier. -/
theorem interfacePairPMF_toMeasure_apply {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (h1 : ∑ ω, f ω = 1)
    (E : Set Ω) :
    (interfacePairPMF f hf h1).toMeasure E = ENNReal.ofReal (∑ ω, if ω ∈ E then f ω else 0) := by
  unfold interfacePairPMF
  rw [PMF.toMeasure_apply_fintype, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω ∈ E <;> simp [Set.indicator, h, PMF.ofFintype_apply]
  · intro ω _
    split_ifs
    · exact hf ω
    · exact le_rfl

end Measure

section Cover

variable {α : Type*} [DecidableEq α] {C₀ : ℕ} (U : InterfacePerturbation C₀)
  (w : Option U.family.Sector) (compatible : α → α → Prop)
  (change : α → Finset (U.family.Plaquette w)) (observed : α → Prop) {n Θ₁ Θ₂ : ℕ+}

/-- **The exceptional event gives a long connected collection** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]):
on the exceptional event a connected union `U` of group footprints and mark footprints contains a
point of the observation set and a point outside the window, hence has normalized diameter at least
`⌈R/16⌉`; its objects form an admissible collection occurring in the pair. -/
theorem interfaceMarkedExceptional_cover
    (groups restricted : Finset α) (marks retained : Finset (U.family.Label w))
    (hg : restricted ⊆ groups) (hm : retained ⊆ marks)
    (gfoot : α → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (mfoot : U.family.Label w → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (o : FlatDiagonalTorus n Θ₁ Θ₂)
    (R : ℝ) (hA : A ⊆ sosTriangleBall n Θ₁ Θ₂ o (R / 2))
    (hgc : ∀ g ∈ groups, ((honeycombTorus n Θ₁ Θ₂).induce (gfoot g : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected)
    (hmc : ∀ x ∈ marks, ((honeycombTorus n Θ₁ Θ₂).induce (mfoot x : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected)
    (hogg : ∀ g ∈ groups, ∀ h ∈ groups, ¬ compatible g h → ((gfoot g : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∩ (gfoot h : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Nonempty)
    (hogm : ∀ g ∈ groups, ∀ x ∈ marks, (∃ p ∈ change g, p ∈ U.family.carrier w x) →
      ((gfoot g : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∩ (mfoot x : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Nonempty)
    (hobs : ∀ g ∈ groups, observed g → ∃ y ∈ gfoot g, y ∈ A)
    (hforg : ∀ g ∈ groups, g ∉ restricted →
      ∃ y ∈ gfoot g, y ∉ sosTriangleBall n Θ₁ Θ₂ o R)
    (hform : ∀ x ∈ marks, x ∉ retained →
      ∃ y ∈ mfoot x, y ∉ sosTriangleBall n Θ₁ Θ₂ o R)
    (left right : Finset α) (Ml Mr : Finset (U.family.Label w))
    (hl : left ⊆ groups) (hr : right ⊆ restricted) (hMl : Ml ⊆ marks) (hMr : Mr ⊆ retained)
    (hlc : (left : Set α).Pairwise compatible) (hrc : (right : Set α).Pairwise compatible)
    (hω : interfacePerturbedSwitchExceptional U.family w compatible change left right Ml Mr
      observed restricted retained) :
    ∃ x ∈ A, ∃ ξ : InterfaceMarkedObjects α U w,
      InterfaceMarkedObjects.Valid U w compatible change groups restricted marks retained ξ ∧
      (ξ.1.1 ⊆ left ∧ ξ.1.2 ⊆ Ml) ∧ (ξ.2.1 ⊆ right ∧ ξ.2.2 ⊆ Mr) ∧
      x ∈ interfaceMarkedUnion U w gfoot mfoot ξ ∧
      IsQPattern (interfaceMarkedUnion U w gfoot mfoot ξ) ∧
      ⌈R / 16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ (interfaceMarkedUnion U w gfoot mfoot ξ) := by
  obtain ⟨g₀, hg₀, hobs₀, a, hpath, hforbid⟩ :=
    interfacePerturbedExceptional_connected_of_event U.family w compatible change left right Ml Mr
      observed restricted retained hω
  let footprint : α ⊕ U.family.Label w → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
    Sum.elim gfoot mfoot
  have hlg : ∀ g ∈ left ∪ right, g ∈ groups := fun g hg' => by
    rcases Finset.mem_union.mp hg' with h | h
    · exact hl h
    · exact hg (hr h)
  have hmm : ∀ x ∈ Ml ∪ Mr, x ∈ marks := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact hMl h
    · exact hm (hMr h)
  obtain ⟨S, hSsub, hSconn, hg₀S, haS, hSmark⟩ :=
    interfacePerturbedSwitchComponent_union U.family w compatible change
      (honeycombTorus n Θ₁ Θ₂) footprint left right Ml Mr
      (by
        intro b hb
        rcases b with g | x
        · exact hgc g (hlg g (Finset.inl_mem_disjSum.mp hb))
        · exact hmc x (hmm x (Finset.inr_mem_disjSum.mp hb)))
      (by
        intro b c hbc
        rcases b with g | x <;> rcases c with h | y
        · obtain ⟨hgl, hhl, hnc⟩ := hbc
          exact hogg g (hlg g hgl) h (hlg h hhl) hnc
        · obtain ⟨hgl, hyl, hp⟩ := hbc
          exact hogm g (hlg g hgl) y (hmm y hyl) hp
        · exact (by simp [interfacePerturbedSwitchEdge] at hbc)
        · exact (by simp [interfacePerturbedSwitchEdge] at hbc))
      g₀ hg₀ a hpath
  -- the specified collection
  let SG := S.toLeft
  let SM := S.toRight
  have hSG : SG ⊆ left ∪ right := by
    intro g hgS
    have := hSsub (Finset.mem_toLeft.mp hgS)
    exact Finset.inl_mem_disjSum.mp this
  have hSM : SM ⊆ Ml ∪ Mr := by
    intro x hxS
    have := hSsub (Finset.mem_toRight.mp hxS)
    exact Finset.inr_mem_disjSum.mp this
  let ξ : InterfaceMarkedObjects α U w := ((SG ∩ left, SM ∩ Ml), (SG ∩ right, SM ∩ Mr))
  have hunion : interfaceMarkedUnion U w gfoot mfoot ξ = S.biUnion footprint := by
    unfold interfaceMarkedUnion
    ext t
    simp only [ξ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter, footprint]
    constructor
    · rintro (⟨g, hg1, ht⟩ | ⟨x, hx1, ht⟩)
      · have hgS : g ∈ SG := by
          rcases hg1 with h | h <;> exact h.1
        exact ⟨Sum.inl g, Finset.mem_toLeft.mp hgS, ht⟩
      · have hxS : x ∈ SM := by
          rcases hx1 with h | h <;> exact h.1
        exact ⟨Sum.inr x, Finset.mem_toRight.mp hxS, ht⟩
    · rintro ⟨s, hs, ht⟩
      rcases s with g | x
      · have hgSG : g ∈ SG := Finset.mem_toLeft.mpr hs
        refine Or.inl ⟨g, ?_, ht⟩
        rcases Finset.mem_union.mp (hSG hgSG) with h | h
        · exact Or.inl ⟨hgSG, h⟩
        · exact Or.inr ⟨hgSG, h⟩
      · have hxSM : x ∈ SM := Finset.mem_toRight.mpr hs
        refine Or.inr ⟨x, ?_, ht⟩
        rcases Finset.mem_union.mp (hSM hxSM) with h | h
        · exact Or.inl ⟨hxSM, h⟩
        · exact Or.inr ⟨hxSM, h⟩
  have hvalid : InterfaceMarkedObjects.Valid U w compatible change groups restricted marks
      retained ξ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Finset.inter_subset_right).trans hl
    · exact (Finset.inter_subset_right).trans hr
    · exact (Finset.inter_subset_right).trans hMl
    · exact (Finset.inter_subset_right).trans hMr
    · exact hlc.mono (by exact_mod_cast Finset.inter_subset_right)
    · exact hrc.mono (by exact_mod_cast Finset.inter_subset_right)
    · intro x hx
      have hxS : Sum.inr x ∈ S := by
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_toRight.mp (Finset.mem_inter.mp h).1
        · exact Finset.mem_toRight.mp (Finset.mem_inter.mp h).1
      obtain ⟨g, hgS, hedge⟩ := hSmark x hxS
      obtain ⟨hgl, _, hp⟩ := hedge
      refine ⟨g, ?_, hp⟩
      have hgSG : g ∈ SG := Finset.mem_toLeft.mpr hgS
      rcases Finset.mem_union.mp hgl with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hgSG, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hgSG, h⟩)
  obtain ⟨x, hxg, hxA⟩ := hobs g₀ (hlg g₀ hg₀) hobs₀
  have hsubU : ∀ g ∈ SG, gfoot g ⊆ S.biUnion footprint := fun g hgSG t ht =>
    Finset.mem_biUnion.mpr ⟨Sum.inl g, Finset.mem_toLeft.mp hgSG, ht⟩
  have hsubM : ∀ z ∈ SM, mfoot z ⊆ S.biUnion footprint := fun z hzSM t ht =>
    Finset.mem_biUnion.mpr ⟨Sum.inr z, Finset.mem_toRight.mp hzSM, ht⟩
  have hxU : x ∈ S.biUnion footprint := hsubU g₀ (Finset.mem_toLeft.mpr hg₀S) hxg
  have hpat : IsQPattern (S.biUnion footprint) := by
    refine ⟨⟨x, hxU⟩, ?_⟩
    convert hSconn
  have hy : ∃ y ∈ S.biUnion footprint, y ∉ sosTriangleBall n Θ₁ Θ₂ o R := by
    rcases a with h | z
    · have hf : h ∈ left ∧ h ∉ restricted := hforbid
      obtain ⟨y, hy1, hy2⟩ := hforg h (hlg h (Finset.mem_union_left _ hf.1)) hf.2
      exact ⟨y, hsubU h (Finset.mem_toLeft.mpr haS) hy1, hy2⟩
    · have hf : z ∈ Ml ∧ z ∉ retained := hforbid
      obtain ⟨y, hy1, hy2⟩ := hform z (hmm z (Finset.mem_union_left _ hf.1)) hf.2
      exact ⟨y, hsubM z (Finset.mem_toRight.mpr haS) hy1, hy2⟩
  obtain ⟨y, hyU, hyB⟩ := hy
  refine ⟨x, hxA, ξ, hvalid, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩,
    ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_, ?_, ?_⟩
  · rw [hunion]; exact hxU
  · rw [hunion]; exact hpat
  · rw [hunion]
    exact sosConnectionDiameter_ge_radius _ R
      (sosLocality_ballCrossing_diameter _ A o R hA hxA hxU hyU hyB)

end Cover

section Assembly

universe u

/-- **The exceptional pair mass from the connecting-union estimate** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]; `lem:connecting-union-budget`).
PROVEN UNDER FURTHER ASSUMPTIONS: the hypotheses `hgc`, `hmc`, `hcd`, `hogg`, `hogm` (connected
footprints that overlap along switch edges), `hbud` (the enhanced a priori budget
`eq:interface-perturbed-marked-two-copy-budget`) and `hwit` (the witness alternative, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`])
are the geometric and renormalization inputs; everything else (the probability envelopes of the
specified objects, the attached-mark bookkeeping, the cover of the exceptional event by connected
collections, the diameter and the passage from the measure to the finite sum) is proved here.
Constants: `C, c` depend only on `U`, `k` and `b`; the exponent is `c β^{3/10} R`. -/
theorem interfacePerturbedPairMass_le_of_connection {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (k : ℝ) (hk : 0 < k) (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (C₁ : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (n Θ₁ Θ₂ : ℕ+) {α : Type u} [DecidableEq α] (w : Option U.family.Sector)
        (compatible : α → α → Prop) (change : α → Finset (U.family.Plaquette w))
        (ref : Finset (U.family.Plaquette w)) (energy : α → ℝ) (observed : α → Prop)
        (groups restricted : Finset α) (marks retained : Finset (U.family.Label w))
        [Fintype (InterfacePerturbedMarkedState U.family w compatible groups marks)]
        [Fintype (InterfacePerturbedMarkedState U.family w compatible restricted retained)]
        (gfoot : α → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (mfoot : U.family.Label w → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (thin : α → Prop) (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (o : FlatDiagonalTorus n Θ₁ Θ₂) (R : ℝ)
        (bad : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → Prop),
      restricted ⊆ groups → retained ⊆ marks →
      A ⊆ sosTriangleBall n Θ₁ Θ₂ o (R / 2) →
      (∀ g ∈ groups, ((honeycombTorus n Θ₁ Θ₂).induce
        (gfoot g : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected) →
      (∀ x ∈ marks, ((honeycombTorus n Θ₁ Θ₂).induce
        (mfoot x : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected) →
      (∀ g ∈ groups, ∀ h ∈ groups, compatible g h → Disjoint (gfoot g) (gfoot h)) →
      (∀ g ∈ groups, ∀ h ∈ groups, ¬ compatible g h →
        ((gfoot g : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∩
          (gfoot h : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Nonempty) →
      (∀ g ∈ groups, ∀ x ∈ marks, (∃ p ∈ change g, p ∈ U.family.carrier w x) →
        ((gfoot g : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∩
          (mfoot x : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Nonempty) →
      (∀ g ∈ groups, observed g → ∃ y ∈ gfoot g, y ∈ A) →
      (∀ g ∈ groups, g ∉ restricted → ∃ y ∈ gfoot g, y ∉ sosTriangleBall n Θ₁ Θ₂ o R) →
      (∀ x ∈ marks, x ∉ retained → ∃ y ∈ mfoot x, y ∉ sosTriangleBall n Θ₁ Θ₂ o R) →
      (∀ g ∈ groups, ((change g).card : ℝ) ≤ 2 * ((gfoot g).card : ℝ) + energy g) →
      (∀ V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)), IsQPattern V →
        interfaceMarkedFamilySum U w compatible change gfoot energy thin β
          (k * β ^ (2 / 5 : ℝ) / 4) C₁ groups restricted marks retained V ≤
          Real.exp (b β * (V.card : ℝ))) →
      (∀ x ∈ A, ∀ ξ : InterfaceMarkedObjects α U w,
        InterfaceMarkedObjects.Valid U w compatible change groups restricted marks retained ξ →
        x ∈ interfaceMarkedUnion U w gfoot mfoot ξ →
        IsQPattern (interfaceMarkedUnion U w gfoot mfoot ξ) →
        ⌈R / 16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ (interfaceMarkedUnion U w gfoot mfoot ξ) →
        interfaceMarkedCost U w gfoot thin C₁ ξ <
          historyThinThreshold β / 2 * ((interfaceMarkedUnion U w gfoot mfoot ξ).card : ℝ) →
        bad x) →
      interfacePerturbedPairMass U w compatible change β ref energy groups restricted marks
          retained observed ≤
        C * A.card * Real.exp (-(c / 16) * β ^ (3 / 10 : ℝ) * R) +
          ∑ x ∈ A, referenceIndicator (bad x) := by
  obtain ⟨C, c, hC, hc, hconn⟩ := interfacePerturbedConnection_le_of_two_alternatives k hk b hb
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hconn, eventually_ge_atTop U.threshold, eventually_ge_atTop (1 : ℝ)]
    with β hβc hβt hβ1
  intro n Θ₁ Θ₂ α _ w compatible change ref energy observed groups restricted marks retained
    _ _ gfoot mfoot thin A o R bad hg hm hA hgc hmc hcd hogg hogm hobs hforg hform hchange hbud hwit
  set T := interfaceMarkedAdmissible U w compatible change groups restricted marks retained with hT
  have hpp0 := interfacePerturbedPairProbability_nonneg U w compatible change β ref energy groups
    restricted marks retained
  have hpp1 := interfacePerturbedPairProbability_sum U w compatible change β ref energy groups
    restricted marks retained
  letI : MeasurableSpace (InterfacePerturbedMarkedState U.family w compatible groups marks ×
    InterfacePerturbedMarkedState U.family w compatible restricted retained) := ⊤
  haveI : MeasurableSingletonClass (InterfacePerturbedMarkedState U.family w compatible groups
      marks × InterfacePerturbedMarkedState U.family w compatible restricted retained) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let pp := interfacePerturbedPairProbability U w compatible change β ref energy groups restricted
    marks retained
  let μ := (interfacePairPMF pp hpp0 hpp1).toMeasure
  have hμE (E : Set (InterfacePerturbedMarkedState U.family w compatible groups marks ×
      InterfacePerturbedMarkedState U.family w compatible restricted retained)) :
      μ E = ENNReal.ofReal (∑ ω, if ω ∈ E then pp ω else 0) :=
    interfacePairPMF_toMeasure_apply pp hpp0 hpp1 E
  let exceptional : Set (InterfacePerturbedMarkedState U.family w compatible groups marks ×
      InterfacePerturbedMarkedState U.family w compatible restricted retained) :=
    {ω | interfacePerturbedSwitchExceptional U.family w compatible change ω.1.1.1 ω.2.1.1
      ω.1.1.2 ω.2.1.2 observed restricted retained}
  let occurs : {ξ : InterfaceMarkedObjects α U w // ξ ∈ T} →
      Set (InterfacePerturbedMarkedState U.family w compatible groups marks ×
        InterfacePerturbedMarkedState U.family w compatible restricted retained) :=
    fun ξ => {ω | (ξ.1.1.1 ⊆ ω.1.1.1 ∧ ξ.1.1.2 ⊆ ω.1.1.2) ∧ (ξ.1.2.1 ⊆ ω.2.1.1 ∧ ξ.1.2.2 ⊆ ω.2.1.2)}
  have hmain := hβc n Θ₁ Θ₂ (fun ξ : {ξ : InterfaceMarkedObjects α U w // ξ ∈ T} =>
      interfaceMarkedUnion U w gfoot mfoot ξ.1) μ A ⌈R / 16⌉₊ bad exceptional occurs
    (fun ξ => interfaceMarkedEnvelope U w β gfoot energy ξ.1)
    (fun ξ => interfaceMarkedCost U w gfoot thin C₁ ξ.1)
    (fun ξ => interfaceMarkedEnvelope_nonneg U w β gfoot energy ξ.1)
    ?_ ?_ ?_ ?_
  · -- from the measure to the finite sum
    rw [hμE] at hmain
    have hbnn : 0 ≤ C * A.card * Real.exp (-c * β ^ (3 / 10 : ℝ) * (⌈R / 16⌉₊ : ℕ)) +
        ∑ x ∈ A, referenceIndicator (bad x) := by
      refine add_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.exp_pos _).le)
        (Finset.sum_nonneg fun x _ => ?_)
      unfold referenceIndicator
      split_ifs <;> norm_num
    have hM := (ENNReal.ofReal_le_ofReal_iff hbnn).mp hmain
    have hrp : 0 ≤ β ^ (3 / 10 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hβ1) _
    have hceil : R / 16 ≤ (⌈R / 16⌉₊ : ℝ) := Nat.le_ceil _
    have hexp : Real.exp (-c * β ^ (3 / 10 : ℝ) * (⌈R / 16⌉₊ : ℕ)) ≤
        Real.exp (-(c / 16) * β ^ (3 / 10 : ℝ) * R) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hceil (mul_nonneg hc.le hrp)
      nlinarith only [this]
    have hsum : interfacePerturbedPairMass U w compatible change β ref energy groups restricted
        marks retained observed = ∑ ω, if ω ∈ exceptional then pp ω else 0 := by
      unfold interfacePerturbedPairMass
      exact Finset.sum_congr rfl fun ω _ => by simp [exceptional, pp]
    rw [hsum]
    refine hM.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hexp
      (mul_nonneg hC.le (Nat.cast_nonneg _))) le_rfl
  · -- the probability envelope of the specified objects
    intro ξ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
      (mem_interfaceMarkedAdmissible U w compatible change groups restricted marks retained ξ.1).mp
        ξ.2
    rw [hμE]
    refine ENNReal.ofReal_le_ofReal ?_
    have hocc := interfacePerturbedPairProbability_occurs_le U w compatible change β ref energy
      groups restricted marks retained hβt (fun g => (gfoot g).card) ξ.1.1.1 ξ.1.2.1 ξ.1.1.2
      ξ.1.2.2 (fun g hg' => hchange g (h1 hg')) (fun g hg' => hchange g (hg (h2 hg')))
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) hocc
    simp only [occurs, Set.mem_setOf_eq, pp]
  · -- the enhanced a priori budget
    intro V hV
    exact (interfaceMarkedTsum_le_familySum U w compatible change gfoot mfoot energy thin β
      (k * β ^ (2 / 5 : ℝ) / 4) C₁ groups restricted marks retained hg hcd V).trans
      (ENNReal.ofReal_le_ofReal (hbud V hV))
  · -- the witness alternative
    intro x hx ξ hxU hU hdiam hQ
    exact hwit x hx ξ.1
      ((mem_interfaceMarkedAdmissible U w compatible change groups restricted marks retained
        ξ.1).mp ξ.2) hxU hU hdiam hQ
  · -- the cover of the exceptional event
    intro ω hω
    obtain ⟨x, hxA, ξ, hvalid, hocc1, hocc2, hxU, hpat, hdiam⟩ :=
      interfaceMarkedExceptional_cover U w compatible change observed groups restricted marks
        retained hg hm gfoot mfoot A o R hA hgc hmc hogg hogm hobs hforg hform ω.1.1.1 ω.2.1.1
        ω.1.1.2 ω.2.1.2 ω.1.2.1 ω.2.2.1 ω.1.2.2.1 ω.2.2.2.1 ω.1.2.2.2 ω.2.2.2.2 hω
    exact ⟨x, hxA, ⟨ξ, (mem_interfaceMarkedAdmissible U w compatible change groups restricted
      marks retained ξ).mpr hvalid⟩, ⟨⟨hocc1.1, hocc1.2⟩, ⟨hocc2.1, hocc2.2⟩⟩, hxU, hpat, hdiam⟩

end Assembly

end
end TiltedIsing.Impl.Interface
