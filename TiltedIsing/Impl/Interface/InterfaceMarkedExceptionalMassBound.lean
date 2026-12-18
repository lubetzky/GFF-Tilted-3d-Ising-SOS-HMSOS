-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedConnectionGeneric
public import TiltedIsing.Impl.Interface.InterfaceMarkedLawMeasures

/-! # The exceptional pair mass of the finite cutoffs of the interface marked law

See the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]: the pair-switch exceptional mass of the finite cutoffs
`interfaceMarkedExceptionalMass` is bounded, uniformly in the cutoff, by the connecting-union
estimate, and hence the event total variation between the complete law and the window law is.

CONDITIONAL HELPERS (names `..._of_connection`): they take as hypothesis the bundle
`InterfaceMarkedConnectionInputs` of the inputs of the connecting-union estimate. Its seven geometric
fields (`conn_group`, `conn_mark`, `compat_disjoint`, `change_footprint`, `forbidden_group`,
`forbidden_mark`, `change_card`) are PROVED, one theorem each, in `InterfaceMarkedInputsGroups`,
`InterfaceMarkedInputsChange`, `InterfaceMarkedInputsMarks` and assembled in
`InterfaceMarkedInputsAssembly` (`interfaceMarkedConnectionInputs_of_budget_witness`) from the
witness-enlargement specification; `budget` is reduced to the rooted shifted activity bound in
`InterfaceMarkedInputsBudget`; `witness` (the six-class verification) is not proved.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface.QuotientBudget
open scoped Classical symmDiff ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Footprints

variable {n Θ₁ Θ₂ : ℕ+}

/-- The triangle footprint of a finite set of oriented faces: the union of the two quotient
triangles of each face. -/
def interfaceFaceFootprint (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  P.biUnion fun q => interfaceQuotientPlaquetteTriangles q.1

theorem mem_interfaceFaceFootprint {P : Finset (InterfaceFaceOf n Θ₁ Θ₂)}
    {t : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} :
    t ∈ interfaceFaceFootprint P ↔ ∃ q ∈ P, t ∈ interfaceQuotientPlaquetteTriangles q.1 := by
  unfold interfaceFaceFootprint
  simp only [Finset.mem_biUnion]

/-- Face-incompatible patterns have overlapping triangle footprints (an elementary face has two
triangles). -/
theorem interfaceFaceFootprint_overlap {P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)}
    (h : ¬ Disjoint P Q) :
    ((interfaceFaceFootprint P : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∩
      (interfaceFaceFootprint Q : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Nonempty := by
  obtain ⟨q, hqP, hqQ⟩ := Finset.not_disjoint_iff.mp h
  have hT : (interfaceQuotientPlaquetteTriangles q.1).Nonempty := by
    apply Finset.card_pos.mp
    rw [show (interfaceQuotientPlaquetteTriangles q.1).card = 2 from
      interfaceQuotientPlaquetteTriangles_card _]
    decide
  obtain ⟨t, ht⟩ := hT
  exact ⟨t, mem_interfaceFaceFootprint.mpr ⟨q, hqP, ht⟩, mem_interfaceFaceFootprint.mpr ⟨q, hqQ, ht⟩⟩

end Footprints

section Bound

/-- The enhanced a priori budget input of the connecting-union estimate (tex
`eq:interface-perturbed-marked-two-copy-budget`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): for every finite lists of genuine
groups and labels and every `Q`-pattern `V`, the enhanced marked family sum on `V` is at most
`exp(b(β)|V|)`, `b(β) → 0`. It is the output of
`interfacePerturbedMarkedFamilyBudget_of_rootBound` once the rooted shifted activity bound
(`InterfaceRootedGroupActivityBound`, `InterfaceMarkedInputsBudget`) is available. -/
def InterfaceMarkedBudgetInput {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (thin : Finset (Finset (InterfaceAtomOf M)) → Prop)
    (k : ℝ) (b : ℝ → ℝ) (C₁ β : ℝ) : Prop :=
  ∀ (L₁ L₂ : Finset (Finset (Finset (InterfaceAtomOf M))))
      (J₁ J₂ : Finset (U.family.Label (interfacePhysicalContactWorld U hn M.1))),
      (∀ g ∈ L₁, interfaceGenuineGroup enl g) → L₂ ⊆ L₁ → J₂ ⊆ J₁ →
      ∀ V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)), IsQPattern V →
        interfaceMarkedFamilySum U (interfacePhysicalContactWorld U hn M.1)
          (fun g g' => Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl g'))
          (interfaceGroupContactChange' U hn M.1 M.2)
          (fun g => interfaceFaceFootprint (mixedFamilyPattern enl g))
          interfacePerturbedGroupEnergy thin β (k * β ^ (2 / 5 : ℝ) / 4) C₁ L₁ L₂ J₁ J₂ V ≤
          Real.exp (b β * (V.card : ℝ))

/-- The witness alternative of the connecting-union estimate (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): a connected
`Q`-pattern union through `x ∈ A` of diameter at least `⌈R/16⌉` and cost below
`(historyThinThreshold β / 2)` times its size forces the bad event at `x`. This is the six-class
verification of `prop:sos-conditional-locality` for the interface groups and marks; it concerns the
concrete witness family of the RG side. -/
def InterfaceMarkedWitnessInput {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (mfoot : U.family.Label (interfacePhysicalContactWorld U hn M.1) →
      Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (thin : Finset (Finset (InterfaceAtomOf M)) → Prop)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (R : ℝ)
    (bad : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → Prop) (C₁ β : ℝ) : Prop :=
  ∀ (L₁ L₂ : Finset (Finset (Finset (InterfaceAtomOf M))))
      (J₁ J₂ : Finset (U.family.Label (interfacePhysicalContactWorld U hn M.1))),
      (∀ g ∈ L₁, interfaceGenuineGroup enl g) → L₂ ⊆ L₁ → J₂ ⊆ J₁ →
      ∀ x ∈ A, ∀ ξ : InterfaceMarkedObjects (Finset (Finset (InterfaceAtomOf M))) U
        (interfacePhysicalContactWorld U hn M.1),
      InterfaceMarkedObjects.Valid U (interfacePhysicalContactWorld U hn M.1)
        (fun g g' => Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl g'))
        (interfaceGroupContactChange' U hn M.1 M.2) L₁ L₂ J₁ J₂ ξ →
      x ∈ interfaceMarkedUnion U (interfacePhysicalContactWorld U hn M.1)
        (fun g => interfaceFaceFootprint (mixedFamilyPattern enl g)) mfoot ξ →
      IsQPattern (interfaceMarkedUnion U (interfacePhysicalContactWorld U hn M.1)
        (fun g => interfaceFaceFootprint (mixedFamilyPattern enl g)) mfoot ξ) →
      ⌈R / 16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ (interfaceMarkedUnion U
        (interfacePhysicalContactWorld U hn M.1)
        (fun g => interfaceFaceFootprint (mixedFamilyPattern enl g)) mfoot ξ) →
      interfaceMarkedCost U (interfacePhysicalContactWorld U hn M.1)
        (fun g => interfaceFaceFootprint (mixedFamilyPattern enl g)) thin C₁ ξ <
        historyThinThreshold β / 2 * ((interfaceMarkedUnion U
          (interfacePhysicalContactWorld U hn M.1)
          (fun g => interfaceFaceFootprint (mixedFamilyPattern enl g)) mfoot ξ).card : ℝ) →
      bad x

/-- The inputs of the connecting-union estimate for one instance (the hypotheses of
`interfaceMarkedExceptionalMass_le_of_connection`), bundled: connected footprints of genuine groups
(`conn_group`) and of marks (`conn_mark`); compatible genuine groups have disjoint triangle footprints
(`compat_disjoint`); a plaquette changed by a genuine group and met by a mark lies in the group's
footprint (`change_footprint`); forbidden groups and marks leave the ball (`forbidden_group`,
`forbidden_mark`); the per-group change count `|change g| ≤ 2|P(g)| + E(g)` (`change_card`); the enhanced a priori budget `eq:interface-perturbed-marked-two-copy-budget` for finite
lists of genuine groups (`budget`; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]); the witness alternative (`witness`; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The geometric fields are proved in `InterfaceMarkedInputsGroups`/`Change`/`Marks`/`Assembly`; `budget` is
`InterfaceMarkedBudgetInput` and `witness` is `InterfaceMarkedWitnessInput`, not proved here. -/
structure InterfaceMarkedConnectionInputs {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (keep₂ : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
    (mfoot : U.family.Label (interfacePhysicalContactWorld U hn M.1) →
      Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (thin : Finset (Finset (InterfaceAtomOf M)) → Prop)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (o : FlatDiagonalTorus n Θ₁ Θ₂) (R : ℝ)
    (bad : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → Prop)
    (k : ℝ) (b : ℝ → ℝ) (C₁ β : ℝ) : Prop where
  conn_group : ∀ g, interfaceGenuineGroup enl g → ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (mixedFamilyPattern enl g) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected
  conn_mark : ∀ x, ((honeycombTorus n Θ₁ Θ₂).induce
      (mfoot x : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected
  compat_disjoint : ∀ g, interfaceGenuineGroup enl g → ∀ h, interfaceGenuineGroup enl h →
      Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl h) →
      Disjoint (interfaceFaceFootprint (mixedFamilyPattern enl g))
        (interfaceFaceFootprint (mixedFamilyPattern enl h))
  change_footprint : ∀ g, interfaceGenuineGroup enl g → ∀ x,
      (∃ p ∈ interfaceGroupContactChange' U hn M.1 M.2 g,
        p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x) →
      ((interfaceFaceFootprint (mixedFamilyPattern enl g) :
          Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∩
        (mfoot x : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Nonempty
  forbidden_group : ∀ g, interfaceGenuineGroup enl g → ¬ (mixedFamilyPattern enl g ⊆ W) →
      ∃ y ∈ interfaceFaceFootprint (mixedFamilyPattern enl g),
        y ∉ sosTriangleBall n Θ₁ Θ₂ o R
  forbidden_mark : ∀ x, ¬ keep₂ x → ∃ y ∈ mfoot x, y ∉ sosTriangleBall n Θ₁ Θ₂ o R
  change_card : ∀ g, interfaceGenuineGroup enl g →
      ((interfaceGroupContactChange' U hn M.1 M.2 g).card : ℝ) ≤
        2 * ((interfaceFaceFootprint (mixedFamilyPattern enl g)).card : ℝ) +
          interfacePerturbedGroupEnergy g
  budget : InterfaceMarkedBudgetInput U hn M enl thin k b C₁ β
  witness : InterfaceMarkedWitnessInput U hn M enl mfoot thin A R bad C₁ β

/-- **The exceptional pair mass of the finite cutoffs** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), PROVEN UNDER FURTHER
ASSUMPTIONS (`..._of_connection`): for `β` large, every cutoff (finite list of groups of the history
carrier and finite list of labels) has exceptional pair mass at most
`C|A| exp(-(c/16) β^{3/10} R) + Σ_{x∈A} 1_{bad x}`, with `C, c` depending only on `U, k, b`.
The hypotheses (all uniform over genuine groups and labels, hence over the cutoff) are the inputs of
the connecting-union estimate: `hgc`, `hmc` connected footprints; `hcd` compatible groups have disjoint
triangle footprints; `hogm` a plaquette changed by a group lies in its footprint (mark overlap);
`hforg`, `hform` forbidden objects leave the ball; `hchange` the per-group change count; `hbud` the enhanced a priori budget
`eq:interface-perturbed-marked-two-copy-budget` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), for arbitrary finite lists of
genuine groups; `hwit` the witness alternative (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceMarkedExceptionalMass_le_of_connection {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (k : ℝ) (hk : 0 < k) (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (C₁ : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (keep₂ : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
        (mfoot : U.family.Label (interfacePhysicalContactWorld U hn M.1) →
          Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (thin : Finset (Finset (InterfaceAtomOf M)) → Prop)
        (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (o : FlatDiagonalTorus n Θ₁ Θ₂) (R : ℝ)
        (bad : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → Prop),
      A ⊆ sosTriangleBall n Θ₁ Θ₂ o (R / 2) →
      InterfaceMarkedConnectionInputs U hn M enl W keep₂ mfoot thin A o R bad k b C₁ β →
      ∀ (G : Finset (Finset (Finset (InterfaceAtomOf M))))
        (J : Finset (U.family.Label (interfacePhysicalContactWorld U hn M.1))),
        interfaceMarkedExceptionalMass U hn M.1 M.2 β enl (interfacePerturbedWindowVisible A)
          ((G.filter (interfaceGenuineGroup enl)).filter (fun _ => True))
          ((G.filter (interfaceGenuineGroup enl)).filter
            (fun g => mixedFamilyPattern enl g ⊆ W))
          (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M.1)
            (fun _ => True) J)
          (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M.1) keep₂ J) ≤
          C * A.card * Real.exp (-(c / 16) * β ^ (3 / 10 : ℝ) * R) +
            ∑ x ∈ A, referenceIndicator (bad x) := by
  obtain ⟨C, c, hC, hc, hgen⟩ := interfacePerturbedPairMass_le_of_connection.{0} U k hk b hb C₁
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hgen] with β hβ
  intro n Θ₁ Θ₂ hn M enl W keep₂ mfoot thin A o R bad hA hin G J
  obtain ⟨hgc, hmc, hcd, hogm, hforg, hform, hchange, hbud, hwit⟩ := hin
  let G₁ := (G.filter (interfaceGenuineGroup enl)).filter (fun _ => True)
  let G₂ := (G.filter (interfaceGenuineGroup enl)).filter (fun g => mixedFamilyPattern enl g ⊆ W)
  let J₁ := interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M.1)
    (fun _ => True) J
  let J₂ := interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M.1) keep₂ J
  have hG₂ : G₂ ⊆ G₁ := fun g hg' =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hg').1, trivial⟩
  have hJ₂ : J₂ ⊆ J₁ := by
    intro x hx
    simp only [J₁, J₂, interfaceFiniteLabels, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, trivial⟩
  have hgen₁ : ∀ g ∈ G₁, interfaceGenuineGroup enl g := fun g hg' =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hg').1).2
  haveI h₁ := interfacePerturbedMarkedState_finite U.family (interfacePhysicalContactWorld U hn M.1)
    (fun g g' : Finset (Finset (InterfaceAtomOf M)) =>
      Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl g')) G₁ J₁
  haveI h₂ := interfacePerturbedMarkedState_finite U.family (interfacePhysicalContactWorld U hn M.1)
    (fun g g' : Finset (Finset (InterfaceAtomOf M)) =>
      Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl g')) G₂ J₂
  letI : Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M.1)
    (fun g g' : Finset (Finset (InterfaceAtomOf M)) =>
      Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl g')) G₁ J₁) := Fintype.ofFinite _
  letI : Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M.1)
    (fun g g' : Finset (Finset (InterfaceAtomOf M)) =>
      Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl g')) G₂ J₂) := Fintype.ofFinite _
  have key := hβ n Θ₁ Θ₂ (interfacePhysicalContactWorld U hn M.1)
    (fun g g' : Finset (Finset (InterfaceAtomOf M)) =>
      Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl g'))
    (interfaceGroupContactChange' U hn M.1 M.2)
    (interfacePhysicalContactFaces U hn M.1 M.2 (interfaceReferenceSurface M))
    interfacePerturbedGroupEnergy
    (fun g => interfacePerturbedWindowVisible A (mixedFamilyPattern enl g))
    G₁ G₂ J₁ J₂ (fun g => interfaceFaceFootprint (mixedFamilyPattern enl g)) mfoot thin A o R bad
    hG₂ hJ₂ hA
    (fun g hg' => hgc g (hgen₁ g hg')) (fun x _ => hmc x)
    (fun g hg' h hh' => hcd g (hgen₁ g hg') h (hgen₁ h hh'))
    (fun g _ h _ hnc => interfaceFaceFootprint_overlap hnc)
    (fun g hg' x _ hp => hogm g (hgen₁ g hg') x hp)
    (by
      intro g _ ⟨q, hq, t, ht, htA⟩
      exact ⟨t, mem_interfaceFaceFootprint.mpr ⟨q, hq, ht⟩, htA⟩)
    (by
      intro g hg' hgn
      refine hforg g (hgen₁ g hg') fun hsub => hgn ?_
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hg').1, hsub⟩)
    (by
      intro x hx hxn
      refine hform x fun hk => hxn ?_
      simp only [J₁, J₂, interfaceFiniteLabels, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hk⟩)
    (fun g hg' => hchange g (hgen₁ g hg'))
    (fun V hV => hbud G₁ G₂ J₁ J₂ hgen₁ hG₂ hJ₂ V hV)
    (fun x hx ξ hv hxU hU hd hQ => hwit G₁ G₂ J₁ J₂ hgen₁ hG₂ hJ₂ x hx ξ hv hxU hU hd hQ)
  exact key

/-- **Clause (1) of the quenched conditional locality, modulo the connection inputs**
(Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]).  PROVEN UNDER FURTHER ASSUMPTIONS
(`InterfaceMarkedConnectionInputs`, and `hcover`, part (i) of `InterfaceWitnessEnlargementSpec`):
for `β` large, the event total variation between the complete law and the window law
(`interfaceWindowMeasure` with window faces `W`, retained labels `keep₂`) is at most
`C|A| exp(-(c/16) β^{3/10} R) + Σ_{x∈A} 1_{bad x}`.  With `W = interfacePerturbedWindowFaces ..` and
`keep₂ = interfacePerturbedRetainClosedContactInWindow ..` this is the restricted-kernel clause.
The hypothesis `hmass` of `interfaceEventTV_complete_window_le_of_exceptionalMass` is discharged by
`interfaceMarkedExceptionalMass_le_of_connection` (uniform in the cutoff), and the budget finiteness
by `interfaceUnweightedShiftedSum_ne_top`. -/
theorem interfaceEventTV_complete_window_le_of_connection {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (k : ℝ) (hk : 0 < k) (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (C₁ : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enl B)
        (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (keep₂ : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
        (mfoot : U.family.Label (interfacePhysicalContactWorld U hn M.1) →
          Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (thin : Finset (Finset (InterfaceAtomOf M)) → Prop)
        (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (o : FlatDiagonalTorus n Θ₁ Θ₂) (R : ℝ)
        (bad : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → Prop),
      A ⊆ sosTriangleBall n Θ₁ Θ₂ o (R / 2) →
      InterfaceMarkedConnectionInputs U hn M enl W keep₂ mfoot thin A o R bad k b C₁ β →
      interfaceEventTV (interfaceCompleteMeasure U β hn M enl A)
          (interfaceWindowMeasure U β hn M keep₂ enl W (interfacePerturbedWindowVisible A)) ≤
        ENNReal.ofReal (C * A.card * Real.exp (-(c / 16) * β ^ (3 / 10 : ℝ) * R) +
          ∑ x ∈ A, referenceIndicator (bad x)) := by
  obtain ⟨C, c, hC, hc, hmass⟩ := interfaceMarkedExceptionalMass_le_of_connection U k hk b hb C₁
  obtain ⟨β₀, hβ₀⟩ := interfaceUnweightedShiftedSum_ne_top U
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hmass, eventually_ge_atTop β₀, eventually_ge_atTop U.threshold]
    with β hm hβ₀' hβt
  intro n Θ₁ Θ₂ hn M enl hcover W keep₂ mfoot thin A o R bad hA hin
  exact interfaceEventTV_complete_window_le_of_exceptionalMass U β hn M hβt
    (hβ₀ β hβ₀') enl hcover W keep₂ A _
    (Filter.Eventually.of_forall fun j => hm hn M enl W keep₂ mfoot thin A o R bad hA hin j.1 j.2)

end Bound

end
end TiltedIsing.Impl.Interface

/-!
## `interfaceMarkedExceptionalMass_le_of_connection` and
`interfaceEventTV_complete_window_le_of_connection` (conditional helpers, NOT source results)

Source: the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]); connecting-union estimate
`lem:connecting-union-budget` (as `interfacePerturbedConnection_le_of_two_alternatives`).

Quantifier order: `U` (perturbation), `k > 0`, `b : ℝ → ℝ` with `b → 0`, `C₁`; then constants `C, c > 0`
depending only on `(U, k, b)` (through the labelled connecting-union budget); then `∀ᶠ β` (including
`U.threshold ≤ β` and, in the TV theorem, `β ≥ β₀` of `interfaceUnweightedShiftedSum_ne_top`); then
every torus `n Θ₁ Θ₂`, tiling `M`, enlargement `enl`, window `W`, retained labels `keep₂`, mark
footprints `mfoot`, thin predicate, observation set `A ⊆ B(o, R/2)`, radius `R`, bad predicate; then the
bundle `InterfaceMarkedConnectionInputs`; conclusion: the exceptional pair mass of EVERY finite
cutoff (resp. the event total variation of the complete and the window law) is at most
`C |A| exp(-(c/16) β^{3/10} R) + Σ_{x∈A} 1_{bad x}`.

Premises (all in `InterfaceMarkedConnectionInputs`; the seven geometric ones are proved for the concrete
window, retained labels and mark footprints in `InterfaceMarkedInputsAssembly`, the last two are not):
connected triangle footprints of
genuine groups and of marks; compatible genuine groups have disjoint footprints; a plaquette changed by
a group and met by a mark lies in the group footprint; forbidden groups and marks leave the ball;
`|change g| ≤ 2|P(g)| + E(g)` for genuine `g`; the enhanced a priori budget
`eq:interface-perturbed-marked-two-copy-budget` for finite lists of genuine groups (obtainable from
`interfacePerturbedMarkedFamilyBudget_of_rootBound` once the rooted shifted-activity bound of
`prop:interface-mixed-envelopes` is available); the witness alternative (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The TV theorem
also takes `hcover` (part (i) of `InterfaceWitnessEnlargementSpec`). Discharged here: probability
envelopes of specified groups and marks (deletion, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), attached-mark bookkeeping, the cover
of the exceptional event by connected collections and its diameter, face-overlap implies footprint
overlap, the measure-to-sum conversion, uniformity in the cutoff.
-/
