-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsMarks

/-! # Connection inputs of the interface marked law: the geometric fields, discharged

See the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]. Assembly of the geometric fields of
`InterfaceMarkedConnectionInputs` (connected footprints of groups and marks, compatible groups have
disjoint footprints, changed plaquettes lie in the footprints, forbidden groups and marks leave the
ball, the per-group change count) from the witness-enlargement specification
(`InterfaceWitnessEnlargementSpec`), for the concrete window `W = interfacePerturbedWindowFaces`,
retained labels `keep₂ = interfacePerturbedRetainClosedContactInWindow` and mark footprints
`interfaceMarkFootprint`. What remains as hypotheses is exactly `InterfaceMarkedBudgetInput` and
`InterfaceMarkedWitnessInput`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical symmDiff ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Fields

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- **Field `forbidden_group`** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): a group whose enlarged pattern is not
contained in the window faces `interfacePerturbedWindowFaces φ T` has a footprint triangle outside
`T` (its pattern consists of reference faces, and a reference face is a window face exactly when
both its triangles lie in `T`). -/
theorem interfaceGroup_forbidden {enl : Finset Atom → Finset Face}
    (hE : InterfaceEnlargementProps enl) (g : Finset (Finset Atom))
    (T : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (h : ¬ mixedFamilyPattern enl g ⊆ interfacePerturbedWindowFaces φ T) :
    ∃ y ∈ interfaceFaceFootprint (mixedFamilyPattern enl g), y ∉ T := by
  obtain ⟨q, hq, hqW⟩ := Finset.not_subset.mp h
  have hqref : q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ := by
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe]
    exact interfaceGroupPattern_mem_reference hE g hq
  have hnot : ¬ interfaceQuotientPlaquetteTriangles q.1 ⊆ T := by
    intro hsub
    exact hqW (Finset.mem_filter.mpr ⟨hqref, hsub⟩)
  obtain ⟨y, hy, hyT⟩ := Finset.not_subset.mp hnot
  exact ⟨y, mem_interfaceFaceFootprint.mpr ⟨q, hq, hy⟩, hyT⟩

/-- **Field `change_footprint`** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: a mark meets every neighboring group
footprint): a plaquette changed by a regrouped group and carried by a label has a footprint triangle
common to the group and the label. -/
theorem interfaceGroup_markFootprint_meets {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    {enl : Finset Atom → Finset Face} (hE : InterfaceEnlargementProps enl)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    {g : Finset (Finset Atom)} (hg : g ∈ interfaceHistoryGroups enl X)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M))
    (hx : ∃ p ∈ interfaceGroupContactChange' U hn M hM g,
      p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M) x) :
    ((interfaceFaceFootprint (mixedFamilyPattern enl g) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ∩
      (interfaceMarkFootprint U hn M hM φ x :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Nonempty := by
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨t, ht, htm⟩ := interfacePerturbedMarkTriangles_overlap_of_changedPlaquette U hn M hM x
    (interfaceFaceFootprint (mixedFamilyPattern enl g)) p hpx
    (interfaceGroupContactChange'_triangles_subset U hn M hM hE X hg hp)
  exact ⟨t, ht, Finset.mem_coe.mpr
    (interfacePerturbedMarkTriangles_subset_markFootprint U hn M hM φ x (Finset.mem_coe.mp htm))⟩

end Fields

section Assembly

/-- **The geometric fields of `InterfaceMarkedConnectionInputs`, discharged.** For the concrete
window `W = interfacePerturbedWindowFaces (interfaceReferenceSurface M) B(o, R)`, retained labels
`keep₂ = interfacePerturbedRetainClosedContactInWindow ..` and mark footprints `interfaceMarkFootprint`,
the seven geometric fields (`conn_group`, `conn_mark`, `compat_disjoint`, `change_footprint`,
`forbidden_group`, `forbidden_mark`, `change_card`) are PROVEN from the three unconditional properties
`hE: InterfaceEnlargementProps` of the enlargement (clauses (i), (iv) and the reference-face clause, which
hold unconditionally for the concrete enlargement ); the bundle is assembled from them and the two
remaining inputs `hbudget` (`InterfaceMarkedBudgetInput`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) and `hwitness`
(`InterfaceMarkedWitnessInput`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). PROVEN UNDER FURTHER ASSUMPTIONS
(`hE`, `hbudget`, `hwitness`). -/
theorem interfaceMarkedConnectionInputs_of_budget_witness {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {enlarge : InterfaceSixClassEnlargement}
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (hE : InterfaceEnlargementProps (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) (enlarge U β M))
    (thin : Finset (Finset (InterfaceAtomOf M)) → Prop)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (o : FlatDiagonalTorus n Θ₁ Θ₂) (R : ℝ)
    (bad : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → Prop) (k : ℝ) (b : ℝ → ℝ) (C₁ : ℝ)
    (hbudget : InterfaceMarkedBudgetInput U hn M (enlarge U β M) thin k b C₁ β)
    (hwitness : InterfaceMarkedWitnessInput U hn M (enlarge U β M)
      (interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M)) thin A R bad C₁ β) :
    InterfaceMarkedConnectionInputs U hn M (enlarge U β M)
      (interfacePerturbedWindowFaces (interfaceReferenceSurface M)
        (sosTriangleBall n Θ₁ Θ₂ o R))
      (interfacePerturbedRetainClosedContactInWindow U hn M.1 M.2 (interfaceReferenceSurface M)
        (sosTriangleBall n Θ₁ Θ₂ o R))
      (interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M)) thin A o R bad k b C₁ β := by
  have hφ' := sosPhysicalImageReference_monotone M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hbudget, hwitness⟩
  · rintro g ⟨X, hX⟩
    exact interfaceGroup_footprint_connected hE _ hX
  · intro x
    exact interfaceMarkFootprint_connected U hn M.1 M.2 _ x
  · intro g _ h _ hgh
    exact interfaceGroup_footprints_disjoint hE hφ' g h hgh
  · rintro g ⟨X, hX⟩ x hx
    exact interfaceGroup_markFootprint_meets U hn M.1 M.2 hE X hX x hx
  · intro g _ hg
    exact interfaceGroup_forbidden hE g _ hg
  · intro x hx
    exact interfaceMarkFootprint_forbidden U hn M.1 M.2 _ _ x hx
  · rintro g ⟨X, hX⟩
    exact interfaceGroupContactChange'_card_le U hn M.1 M.2 hE X hX

/-- **Clause (1) of the quenched conditional locality, with the geometric inputs discharged**
(Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]; the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). PROVEN UNDER FURTHER ASSUMPTIONS: `hE` (the unconditional
properties of the enlargement), `hbudget` (`InterfaceMarkedBudgetInput`) and
`hwitness` (`InterfaceMarkedWitnessInput`). For `β` large and every torus, tiling `M`, observation
set `A ⊆ B(o, R/2)`: the event total variation between `interfaceCompleteMeasure` and the restricted
kernel `interfaceRestrictedMeasure` (window `B(o, R)`, labels retained when their closure lies in
the window) is at most `C|A| exp(-(c/16) β^{3/10} R) + Σ_{x∈A} 1_{bad x}`. -/
theorem interfaceEventTV_complete_restricted_le_of_budget_witness {C₀ : ℕ}
    (U : InterfacePerturbation C₀)
    {enlarge : InterfaceSixClassEnlargement}
    (k : ℝ) (hk : 0 < k) (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (C₁ : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (thin : Finset (Finset (InterfaceAtomOf M)) → Prop)
        (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (o : FlatDiagonalTorus n Θ₁ Θ₂) (R : ℝ)
        (bad : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → Prop),
      A ⊆ sosTriangleBall n Θ₁ Θ₂ o (R / 2) →
      InterfaceEnlargementProps (φ := interfaceReferenceSurface M)
        (hφ := sosPhysicalImageReference_monotone M) (enlarge U β M) →
      InterfaceMarkedBudgetInput U hn M (enlarge U β M) thin k b C₁ β →
      InterfaceMarkedWitnessInput U hn M (enlarge U β M)
        (interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M)) thin A R bad C₁ β →
      interfaceEventTV (interfaceCompleteMeasure U β hn M (enlarge U β M) A)
          (interfaceRestrictedMeasure U β hn M (enlarge U β M) o R A) ≤
        ENNReal.ofReal (C * A.card * Real.exp (-(c / 16) * β ^ (3 / 10 : ℝ) * R) +
          ∑ x ∈ A, referenceIndicator (bad x)) := by
  obtain ⟨C, c, hC, hc, hgen⟩ := interfaceEventTV_complete_window_le_of_connection U k hk b hb C₁
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hgen] with β hβ
  intro n Θ₁ Θ₂ hn M thin A o R bad hA hE hbud hwit
  exact hβ hn M (enlarge U β M) hE.cover _ _
    (interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M)) thin A o R bad hA
    (interfaceMarkedConnectionInputs_of_budget_witness U β hn M hE thin A o R bad k b C₁ hbud hwit)

end Assembly

end
end TiltedIsing.Impl.Interface

/-!
## Statement — the nine inputs of the connecting-union estimate (the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`])

Per field of `InterfaceMarkedConnectionInputs` (instance: `U`, `3 ≤ n`, `M: RootingVolumeTorusTiling`,
`enl = enlarge U β M`, `W = interfacePerturbedWindowFaces (interfaceReferenceSurface M) B(o,R)`,
`keep₂ = interfacePerturbedRetainClosedContactInWindow ..`, `mfoot = interfaceMarkFootprint ..`):
* `conn_group` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]): `interfaceGroup_footprint_connected`
 (`InterfaceMarkedInputsGroups`); uses `interfaceExpandedFootprint_connected` and clause (iv) of the spec.
* `conn_mark` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): `interfaceMarkFootprint_connected` (`InterfaceMarkedInputsMarks`); uses
 `carrier_connected`, `interfacePerturbedMarkTriangles_connected`, `interfaceClosureFace_meets_markTriangles`.
* `compat_disjoint` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): `interfaceGroup_footprints_disjoint`; uses the quotient perfect
 matching property `interfaceReferenceFaces_triangles_disjoint` and `enlarge ⊆ reference faces` (spec (iii)).
* `change_footprint` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): `interfaceGroup_markFootprint_meets`; uses
 `interfaceGroupContactChange'_triangles_subset` (changed cubes of a group are owned by its atoms,
 `interfaceGroupSurface_owner`, whose projections lie in the expanded footprints,
 `interfaceAtom_changedCube_projection`; spec (i)).
* `forbidden_group` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): `interfaceGroup_forbidden`; `forbidden_mark` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]):
 `interfaceMarkFootprint_forbidden`.
* `change_card`: `interfaceGroupContactChange'_card_le`; uses
 `interfaceHistory_symmetricDifferenceBound`, `interfaceBudgetComposeHistory_energy`,
 `interfaceBudgetComposeHistory_footprintsIn`, `interfaceFaceFootprint_card_of_reference`.
* `budget` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): `InterfaceMarkedBudgetInput`; reduced, in `InterfaceMarkedInputsBudget`
 (`interfaceMarkedBudgetInput_of_rootBound`), to the rooted shifted activity bound
 `InterfaceRootedGroupActivityBound` (Proposition 3.26 [`prop:interface-mixed-envelopes`], RG side).
* `witness` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): `InterfaceMarkedWitnessInput`, NOT proved (six-class verification of
 `prop:sos-conditional-locality` for the concrete `𝒲_n^U`; RG side).
Premise of every geometric theorem: `InterfaceEnlargementProps` of the enlargement (cover, reference faces,
connectedness; clauses (i), (iv) and the reference-face clause, unconditional for the concrete
enlargement; clause (iii), the witness of size at least `historyBudget β`, is
NOT used here). Quantifier order of the assembled TV theorem: `U`, `enlarge`, `k > 0`, `b → 0`, `C₁`;
then `C, c > 0` (depending on `U, k, b`); then `∀ᶠ β`; then every torus, tiling `M`, `thin`, `A ⊆ B(o,R/2)`,
`o`, `R`, `bad`; then `hE`, `hbudget`, `hwitness`. `bad` is a free predicate (in the quenched statement it is
`B_x^U(c_w R r)`); `thin` is a free predicate (the geometric `thin` label). The radius `R` here is the ball
radius, called `r` in `InterfacePerturbedConditionalLocalityStatement`.
-/
