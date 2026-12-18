-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceHistoryBudget
public import TiltedIsing.Impl.Interface.InterfacePerturbedConditionalLocalityStatement

/-! # Interim specification of the six-class witness family and the enlargement 

§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The witness family `𝒲_n^U` depends on the
perturbation `U` and on `β`; the geometric enlargement of an expanded component is its pattern
`Q_r` if the component is not low-cost (`|Q_r| ≤ B E_r`, `B = interfaceHistoryBudget β`), and `Q_r` together
with the faces carried by a six-class witness of size at least `B` otherwise. These are the
types and the specification that the conditional helpers take as a hypothesis
instead of free parameters. The concrete family and enlargement are produced on the RG side
(the proof of Theorem 4.7 [`thm:history-rg-input`]); nothing here constructs them.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical
open scoped InterfaceDiscreteMeasurable
noncomputable section

/-- The witness family `𝒲_n^U` of the source (§4 [`sec:model-grassmann`]): sets of edges of the diagonal torus,
depending on the perturbation `U` and on `β`. -/
abbrev InterfaceSixClassFamily :=
  ∀ {C₀ : ℕ} (_U : InterfacePerturbation C₀) (_β : ℝ) (n Θ₁ Θ₂ : ℕ+),
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))

/-- The enlargement of an expanded component (a finite family of atoms over the reference of a
physical tiling) by its six-class witness. -/
abbrev InterfaceSixClassEnlargement :=
  ∀ {C₀ : ℕ} (_U : InterfacePerturbation C₀) (_β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
    Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂)

/-- A quotient oriented face is carried by a set of edges of the diagonal torus when the two
quotient triangles of its plaquette are the endpoints of one of the edges. -/
def InterfaceFaceCarriedBy {n Θ₁ Θ₂ : ℕ+}
    (E : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (q : InterfaceFaceOf n Θ₁ Θ₂) : Prop :=
  ∃ e ∈ E, ∀ v ∈ e, v ∈ interfaceQuotientPlaquetteTriangles q.1

/-- The footprint `Q_r` of an expanded component: the union of the expanded patterns of its
atoms. -/
def interfaceExpandedComponentPattern {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) : Finset (InterfaceFaceOf n Θ₁ Θ₂) :=
  mixedFamilyPattern interfacePerturbedExpandedPattern B

/-- The excess `E_r` of an expanded component: the sum of the allocated energies of its atoms. -/
def interfaceExpandedComponentExcess {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) : ℝ :=
  ∑ a ∈ B, interfaceProposedGroupEnergy a

/-- Low cost (§4 [`sec:model-grassmann`]): `|Q_r| > B E_r` with `B = interfaceHistoryBudget β`. -/
def InterfaceExpandedComponentLowCost {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (B : Finset (InterfaceAtomOf M)) : Prop :=
  interfaceHistoryBudget β * interfaceExpandedComponentExcess M B <
    (interfaceExpandedComponentPattern M B).card

/-- INTERIM SPECIFICATION of the enlargement: (i) the enlargement contains the
expanded pattern; (ii) off low-cost components it equals the expanded pattern; (iii) on a low-cost
component, the added set is the set of faces carried by a six-class member of the witness family of
size at least `historyBudget β` that meets the component's pattern (§4 [`sec:model-grassmann`]). -/
def InterfaceWitnessEnlargementSpec (Wfam : InterfaceSixClassFamily)
    (enlarge : InterfaceSixClassEnlargement) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (B : Finset (InterfaceAtomOf M)),
    interfaceExpandedComponentPattern M B ⊆ enlarge U β M B ∧
    (¬ InterfaceExpandedComponentLowCost β M B →
      enlarge U β M B = interfaceExpandedComponentPattern M B) ∧
    (InterfaceExpandedComponentLowCost β M B →
      ∃ W ∈ Wfam U β n Θ₁ Θ₂, historyBudget β ≤ W.card ∧
        (∃ q ∈ interfaceExpandedComponentPattern M B, InterfaceFaceCarriedBy W q) ∧
        ∀ q, q ∈ enlarge U β M B ↔
          q ∈ interfaceExpandedComponentPattern M B ∨ InterfaceFaceCarriedBy W q)

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `InterfaceWitnessEnlargementSpec`

Source: §4 [`sec:model-grassmann`] (low-cost components `|Q_r| > B E_r` are enlarged by the six-class witness and
overlaps regrouped) and §4 [`sec:model-grassmann`] (`𝒲_n^U`, patterns of size at least `B` with the six-class
representation). `InterfaceSixClassFamily` takes the perturbation and `β`
(`Wfam U β n Θ₁ Θ₂`). `InterfaceSixClassEnlargement` takes `U`, `β`, the physical tiling `M` and an
expanded component (a finset of atoms). The spec says: pattern ⊆ enlargement; equality off low-cost;
on low-cost the added faces are exactly those carried by a witness `W ∈ Wfam` of size at least
`historyBudget β` that meets the pattern. Reading choices: (a) `B = historyBudget β`;
(b) "carried by" is the edge/triangle-endpoint dictionary `InterfaceFaceCarriedBy`; (c) the added set
is the full set of faces carried by `W` (not only those near the component); (d) existence of the
witness is part of the spec (so the empty enlargement and the empty family are excluded on low-cost
components). This is a specification only; the concrete family and enlargement are the RG side's.
-/
