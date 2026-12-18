-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedConnectionGeneric

/-! # The covariance connection mass from the connecting-union estimate

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]): for the covariance use two full copies and swap all
components meeting `A` unless one also meets `A'`. Off the connection event the switch changes the
sign of `(F₁ - F₂)(G₁ - G₂)` with unchanged weight (`interfacePerturbedMarkedCovariance_le`), so
only the connection event contributes, and, in the counting step of the proof, "In either event, the union `U` of group patterns and incident mark
footprints contains some `x ∈ A` and has diameter at least `r/2`". This file proves that enumeration bound: the pair-law mass of the
covariance connection event of a finite cutoff is at most
`C |A| exp(-(c/16) β^{3/10} r) + Σ_{x ∈ A} 1_{bad x}`, by the connecting-union estimate
(`interfacePerturbedConnection_le_of_two_alternatives`, i.e. `lem:connecting-union-budget`).

It is the covariance counterpart of `InterfaceMarkedConnectionGeneric`; the group type, change sets
and footprints are arbitrary, and the geometric and renormalization inputs are explicit hypotheses
(connected footprints, overlap along switch edges, per-group change count, the enhanced a priori
budget `hbud` of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], the witness alternative `hwit` of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Interface.QuotientBudget
open MeasureTheory Filter Topology
open scoped Classical ENNReal
noncomputable section

section Cover

variable {α : Type*} [DecidableEq α] {C₀ : ℕ} (U : InterfacePerturbation C₀)
  (w : Option U.family.Sector) (compatible : α → α → Prop)
  (change : α → Finset (U.family.Plaquette w)) {n Θ₁ Θ₂ : ℕ+}

/-- **A switch path gives an admissible connected collection** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
If the object `a` is joined to `g₀ ∈ left ∪ right` in the switch graph of two copies with groups in
`groups` and marks in `marks`, then there is an admissible collection `ξ` of present objects of the two
copies whose footprints have a connected union containing the footprints of `g₀` and of `a`. -/
theorem interfaceMarkedPath_cover
    (groups : Finset α) (marks : Finset (U.family.Label w))
    (gfoot : α → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (mfoot : U.family.Label w → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hgc : ∀ g ∈ groups, ((honeycombTorus n Θ₁ Θ₂).induce
      (gfoot g : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected)
    (hmc : ∀ x ∈ marks, ((honeycombTorus n Θ₁ Θ₂).induce
      (mfoot x : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected)
    (hogg : ∀ g ∈ groups, ∀ h ∈ groups, ¬ compatible g h →
      ((gfoot g : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∩
        (gfoot h : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Nonempty)
    (hogm : ∀ g ∈ groups, ∀ x ∈ marks, (∃ p ∈ change g, p ∈ U.family.carrier w x) →
      ((gfoot g : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∩
        (mfoot x : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Nonempty)
    (left right : Finset α) (Ml Mr : Finset (U.family.Label w))
    (hl : left ⊆ groups) (hr : right ⊆ groups) (hMl : Ml ⊆ marks) (hMr : Mr ⊆ marks)
    (hlc : (left : Set α).Pairwise compatible) (hrc : (right : Set α).Pairwise compatible)
    (g₀ : α) (hg₀ : g₀ ∈ left ∪ right) (a : α ⊕ U.family.Label w)
    (hpath : Relation.EqvGen (interfacePerturbedSwitchEdge U.family w compatible change
      (left ∪ right) (Ml ∪ Mr)) (.inl g₀) a) :
    ∃ ξ : InterfaceMarkedObjects α U w,
      InterfaceMarkedObjects.Valid U w compatible change groups groups marks marks ξ ∧
      (ξ.1.1 ⊆ left ∧ ξ.1.2 ⊆ Ml) ∧ (ξ.2.1 ⊆ right ∧ ξ.2.2 ⊆ Mr) ∧
      gfoot g₀ ⊆ interfaceMarkedUnion U w gfoot mfoot ξ ∧
      Sum.elim gfoot mfoot a ⊆ interfaceMarkedUnion U w gfoot mfoot ξ ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (interfaceMarkedUnion U w gfoot mfoot ξ :
          Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
  let footprint : α ⊕ U.family.Label w → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
    Sum.elim gfoot mfoot
  have hlg : ∀ g ∈ left ∪ right, g ∈ groups := fun g hg' => by
    rcases Finset.mem_union.mp hg' with h | h
    · exact hl h
    · exact hr h
  have hmm : ∀ x ∈ Ml ∪ Mr, x ∈ marks := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact hMl h
    · exact hMr h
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
  have hvalid : InterfaceMarkedObjects.Valid U w compatible change groups groups marks marks ξ := by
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
  have hsub : ∀ s ∈ S, footprint s ⊆ S.biUnion footprint := fun s hs t ht =>
    Finset.mem_biUnion.mpr ⟨s, hs, ht⟩
  refine ⟨ξ, hvalid, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩,
    ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_, ?_, ?_⟩
  · rw [hunion]
    exact hsub (Sum.inl g₀) hg₀S
  · rw [hunion]
    exact hsub a haS
  · rw [hunion]
    convert hSconn

end Cover

section Assembly

universe u

/-- The covariance connection mass of a finite cutoff: the pair-law mass of the pairs of two
independent normalized copies of the marked state on which the switch component of an observed group
contains a group observed from the second set (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). It is the right-hand side of
`interfacePerturbedMarkedCovariance_le`. -/
def interfacePerturbedCovarianceMass {α : Type*} [DecidableEq α] {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (w : Option U.family.Sector) (compatible : α → α → Prop)
    (change : α → Finset (U.family.Plaquette w)) (β : ℝ)
    (ref : Finset (U.family.Plaquette w)) (energy : α → ℝ) (groups : Finset α)
    (marks : Finset (U.family.Label w))
    [Fintype (InterfacePerturbedMarkedState U.family w compatible groups marks)]
    (observed observed₂ : α → Prop) : ℝ :=
  ∑ ω : InterfacePerturbedMarkedState U.family w compatible groups marks ×
      InterfacePerturbedMarkedState U.family w compatible groups marks,
    if interfacePerturbedCovarianceConnection U.family w compatible change ω.1.1.1 ω.2.1.1
        ω.1.1.2 ω.2.1.2 observed observed₂
    then interfacePerturbedPairProbability U w compatible change β ref energy groups groups
      marks marks ω else 0

/-- **The covariance connection mass from the connecting-union estimate** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] with
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). PROVEN UNDER FURTHER ASSUMPTIONS: the hypotheses `hgc`, `hmc`, `hcd`, `hogg`,
`hogm` (connected footprints that overlap along switch edges), `hbud` (the enhanced a priori budget
`eq:interface-perturbed-marked-two-copy-budget`) and `hwit` (the witness alternative, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`],
with diameter `⌈r/16⌉`) are the geometric and renormalization inputs; the separation of the
observation sets `hsep` (flat distance at least `r`) replaces the forbidden objects of the total
variation case: a connected union meeting both `A` and `A'` has covered diameter at least `r`.
Constants: `C, c` depend only on `U`, `k` and `b`; the exponent is `c β^{3/10} r / 16`. -/
theorem interfacePerturbedCovarianceMass_le_of_connection {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (k : ℝ) (hk : 0 < k) (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (C₁ : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (n Θ₁ Θ₂ : ℕ+) {α : Type u} [DecidableEq α] (w : Option U.family.Sector)
        (compatible : α → α → Prop) (change : α → Finset (U.family.Plaquette w))
        (ref : Finset (U.family.Plaquette w)) (energy : α → ℝ) (observed observed₂ : α → Prop)
        (groups : Finset α) (marks : Finset (U.family.Label w))
        [Fintype (InterfacePerturbedMarkedState U.family w compatible groups marks)]
        (gfoot : α → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (mfoot : U.family.Label w → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (thin : α → Prop) (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (r : ℝ) (bad : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → Prop),
      SosTriangleSetsSeparated A A' r →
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
      (∀ g ∈ groups, observed₂ g → ∃ y ∈ gfoot g, y ∈ A') →
      (∀ g ∈ groups, ((change g).card : ℝ) ≤ 2 * ((gfoot g).card : ℝ) + energy g) →
      (∀ V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)), IsQPattern V →
        interfaceMarkedFamilySum U w compatible change gfoot energy thin β
          (k * β ^ (2 / 5 : ℝ) / 4) C₁ groups groups marks marks V ≤
          Real.exp (b β * (V.card : ℝ))) →
      (∀ x ∈ A, ∀ ξ : InterfaceMarkedObjects α U w,
        InterfaceMarkedObjects.Valid U w compatible change groups groups marks marks ξ →
        x ∈ interfaceMarkedUnion U w gfoot mfoot ξ →
        IsQPattern (interfaceMarkedUnion U w gfoot mfoot ξ) →
        ⌈r / 16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ (interfaceMarkedUnion U w gfoot mfoot ξ) →
        interfaceMarkedCost U w gfoot thin C₁ ξ <
          historyThinThreshold β / 2 * ((interfaceMarkedUnion U w gfoot mfoot ξ).card : ℝ) →
        bad x) →
      interfacePerturbedCovarianceMass U w compatible change β ref energy groups marks
          observed observed₂ ≤
        C * A.card * Real.exp (-(c / 16) * β ^ (3 / 10 : ℝ) * r) +
          ∑ x ∈ A, referenceIndicator (bad x) := by
  obtain ⟨C, c, hC, hc, hconn⟩ := interfacePerturbedConnection_le_of_two_alternatives k hk b hb
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hconn, eventually_ge_atTop U.threshold, eventually_ge_atTop (1 : ℝ)]
    with β hβc hβt hβ1
  intro n Θ₁ Θ₂ α _ w compatible change ref energy observed observed₂ groups marks _
    gfoot mfoot thin A A' r bad hsep hgc hmc hcd hogg hogm hobs hobs₂ hchange hbud hwit
  set T := interfaceMarkedAdmissible U w compatible change groups groups marks marks with hT
  have hpp0 := interfacePerturbedPairProbability_nonneg U w compatible change β ref energy groups
    groups marks marks
  have hpp1 := interfacePerturbedPairProbability_sum U w compatible change β ref energy groups
    groups marks marks
  letI : MeasurableSpace (InterfacePerturbedMarkedState U.family w compatible groups marks ×
    InterfacePerturbedMarkedState U.family w compatible groups marks) := ⊤
  haveI : MeasurableSingletonClass (InterfacePerturbedMarkedState U.family w compatible groups
      marks × InterfacePerturbedMarkedState U.family w compatible groups marks) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let pp := interfacePerturbedPairProbability U w compatible change β ref energy groups groups
    marks marks
  let μ := (interfacePairPMF pp hpp0 hpp1).toMeasure
  have hμE (E : Set (InterfacePerturbedMarkedState U.family w compatible groups marks ×
      InterfacePerturbedMarkedState U.family w compatible groups marks)) :
      μ E = ENNReal.ofReal (∑ ω, if ω ∈ E then pp ω else 0) :=
    interfacePairPMF_toMeasure_apply pp hpp0 hpp1 E
  let exceptional : Set (InterfacePerturbedMarkedState U.family w compatible groups marks ×
      InterfacePerturbedMarkedState U.family w compatible groups marks) :=
    {ω | interfacePerturbedCovarianceConnection U.family w compatible change ω.1.1.1 ω.2.1.1
      ω.1.1.2 ω.2.1.2 observed observed₂}
  let occurs : {ξ : InterfaceMarkedObjects α U w // ξ ∈ T} →
      Set (InterfacePerturbedMarkedState U.family w compatible groups marks ×
        InterfacePerturbedMarkedState U.family w compatible groups marks) :=
    fun ξ => {ω | (ξ.1.1.1 ⊆ ω.1.1.1 ∧ ξ.1.1.2 ⊆ ω.1.1.2) ∧ (ξ.1.2.1 ⊆ ω.2.1.1 ∧ ξ.1.2.2 ⊆ ω.2.1.2)}
  have hmain := hβc n Θ₁ Θ₂ (fun ξ : {ξ : InterfaceMarkedObjects α U w // ξ ∈ T} =>
      interfaceMarkedUnion U w gfoot mfoot ξ.1) μ A ⌈r / 16⌉₊ bad exceptional occurs
    (fun ξ => interfaceMarkedEnvelope U w β gfoot energy ξ.1)
    (fun ξ => interfaceMarkedCost U w gfoot thin C₁ ξ.1)
    (fun ξ => interfaceMarkedEnvelope_nonneg U w β gfoot energy ξ.1)
    ?_ ?_ ?_ ?_
  · -- from the measure to the finite sum
    rw [hμE] at hmain
    have hbnn : 0 ≤ C * A.card * Real.exp (-c * β ^ (3 / 10 : ℝ) * (⌈r / 16⌉₊ : ℕ)) +
        ∑ x ∈ A, referenceIndicator (bad x) := by
      refine add_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.exp_pos _).le)
        (Finset.sum_nonneg fun x _ => ?_)
      unfold referenceIndicator
      split_ifs <;> norm_num
    have hM := (ENNReal.ofReal_le_ofReal_iff hbnn).mp hmain
    have hrp : 0 ≤ β ^ (3 / 10 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hβ1) _
    have hceil : r / 16 ≤ (⌈r / 16⌉₊ : ℝ) := Nat.le_ceil _
    have hexp : Real.exp (-c * β ^ (3 / 10 : ℝ) * (⌈r / 16⌉₊ : ℕ)) ≤
        Real.exp (-(c / 16) * β ^ (3 / 10 : ℝ) * r) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hceil (mul_nonneg hc.le hrp)
      nlinarith only [this]
    have hsum : interfacePerturbedCovarianceMass U w compatible change β ref energy groups marks
        observed observed₂ = ∑ ω, if ω ∈ exceptional then pp ω else 0 := by
      unfold interfacePerturbedCovarianceMass
      exact Finset.sum_congr rfl fun ω _ => by simp [exceptional, pp]
    rw [hsum]
    refine hM.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hexp
      (mul_nonneg hC.le (Nat.cast_nonneg _))) le_rfl
  · -- the probability envelope of the specified objects
    intro ξ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
      (mem_interfaceMarkedAdmissible U w compatible change groups groups marks marks ξ.1).mp ξ.2
    rw [hμE]
    refine ENNReal.ofReal_le_ofReal ?_
    have hocc := interfacePerturbedPairProbability_occurs_le U w compatible change β ref energy
      groups groups marks marks hβt (fun g => (gfoot g).card) ξ.1.1.1 ξ.1.2.1 ξ.1.1.2
      ξ.1.2.2 (fun g hg' => hchange g (h1 hg')) (fun g hg' => hchange g (h2 hg'))
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) hocc
    simp only [occurs, Set.mem_setOf_eq, pp]
  · -- the enhanced a priori budget
    intro V hV
    exact (interfaceMarkedTsum_le_familySum U w compatible change gfoot mfoot energy thin β
      (k * β ^ (2 / 5 : ℝ) / 4) C₁ groups groups marks marks subset_rfl hcd V).trans
      (ENNReal.ofReal_le_ofReal (hbud V hV))
  · -- the witness alternative
    intro x hx ξ hxU hU hdiam hQ
    exact hwit x hx ξ.1
      ((mem_interfaceMarkedAdmissible U w compatible change groups groups marks marks
        ξ.1).mp ξ.2) hxU hU hdiam hQ
  · -- the cover of the covariance connection event
    intro ω hω
    obtain ⟨g₂, hg₂, hobs₂g, hmv⟩ := hω
    have hsel : interfacePerturbedSwitchSelection U.family w compatible change
        (ω.1.1.1 ∪ ω.2.1.1) (ω.1.1.2 ∪ ω.2.1.2) observed (.inl g₂) = true := hmv
    simp only [interfacePerturbedSwitchSelection, decide_eq_true_iff] at hsel
    obtain ⟨g₀, hg₀, hobs₀, hpath⟩ := hsel
    have hlg : ∀ g ∈ ω.1.1.1 ∪ ω.2.1.1, g ∈ groups := fun g hg' => by
      rcases Finset.mem_union.mp hg' with h | h
      · exact ω.1.2.1 h
      · exact ω.2.2.1 h
    obtain ⟨ξ, hvalid, hocc1, hocc2, hfg₀, hfa, hconnU⟩ :=
      interfaceMarkedPath_cover U w compatible change groups marks gfoot mfoot hgc hmc hogg hogm
        ω.1.1.1 ω.2.1.1 ω.1.1.2 ω.2.1.2 ω.1.2.1 ω.2.2.1 ω.1.2.2.1 ω.2.2.2.1 ω.1.2.2.2 ω.2.2.2.2
        g₀ hg₀ (.inl g₂) hpath
    obtain ⟨x, hxg, hxA⟩ := hobs g₀ (hlg g₀ hg₀) hobs₀
    obtain ⟨y, hyg, hyA'⟩ := hobs₂ g₂ (hlg g₂ hg₂) hobs₂g
    have hxU : x ∈ interfaceMarkedUnion U w gfoot mfoot ξ := hfg₀ hxg
    have hyU : y ∈ interfaceMarkedUnion U w gfoot mfoot ξ := hfa hyg
    have hpat : IsQPattern (interfaceMarkedUnion U w gfoot mfoot ξ) := ⟨⟨x, hxU⟩, hconnU⟩
    refine ⟨x, hxA, ⟨ξ, (mem_interfaceMarkedAdmissible U w compatible change groups groups marks
      marks ξ).mpr hvalid⟩, ⟨⟨hocc1.1, hocc1.2⟩, ⟨hocc2.1, hocc2.2⟩⟩, hxU, hpat, ?_⟩
    apply sosConnectionDiameter_ge_radius
    have hd := sosLocality_separatedUnion_diameter _ A A' r hsep hxA hxU hyA' hyU
    have hd0 : 0 ≤ periodicCoveredDiameter n Θ₁ Θ₂ (interfaceMarkedUnion U w gfoot mfoot ξ) :=
      Metric.diam_nonneg
    linarith

end Assembly

end

end TiltedIsing.Impl.Interface

/-!
## Statement — covariance connection mass (conditional helper, NOT a source result)

Source: the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "For covariance use two full copies. Off a connection from `A` to `A'`, the swap reverses `(F_1-F_2)(G_1-G_2)`" and "In either event, the union `U` of group patterns
  and incident mark footprints contains some `x ∈ A` and has diameter at least `r/2`"; enumeration in the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`] (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), `lem:connecting-union-budget`.
* `interfaceMarkedPath_cover` (PROVEN): a switch path from `g₀ ∈ left ∪ right` to an object `a` gives an
  admissible collection `ξ` (each copy a compatible subfamily, every mark attached to a changed
  plaquette of a specified group) whose footprints have a connected union containing those of `g₀` and
  `a`. Generic group type; hypotheses: connected footprints, overlap along switch edges (`hogg`, `hogm`).
* `interfacePerturbedCovarianceMass` (definition): the pair-law mass, in two independent copies of the
  normalized marked state of the cutoff `(groups, marks)`, of the covariance connection event
  `interfacePerturbedCovarianceConnection`.
* `interfacePerturbedCovarianceMass_le_of_connection` (PROVEN UNDER FURTHER ASSUMPTIONS: `hgc, hmc, hcd,
  hogg, hogm, hobs, hobs₂, hchange`, the enhanced budget `hbud` and the witness alternative `hwit`):
  `C, c > 0` depending only on `(U, k, b)` (C₁ fixed) such that for `β` large every cutoff has covariance
  mass at most `C|A| exp(-(c/16) β^{3/10} r) + Σ_{x∈A} 1_{bad x}`, for `A`, `A'` with
  `SosTriangleSetsSeparated A A' r` (a connected union meeting both has covered diameter at least `r`,
  `sosLocality_separatedUnion_diameter`). Same proof structure as `interfacePerturbedPairMass_le_of_connection`.
-/
