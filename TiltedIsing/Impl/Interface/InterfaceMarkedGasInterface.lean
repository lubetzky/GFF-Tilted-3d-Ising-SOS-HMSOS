-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasBudget
public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassMarkedConcrete
public import TiltedIsing.Impl.Interface.InterfaceInputPrimitive
public import TiltedIsing.Impl.Interface.InterfacePerturbedAbsoluteHistoryMobius
public import TiltedIsing.Impl.Interface.InterfaceGroupChangeDisjoint

/-! # The corrected signed marked gas of groups at the interface objects

§3.3.8 [`sec:interface-perturbed-absolute-history`] (the components, the two kinds of marks, their weights and footprints),
Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`] ("We may therefore regroup these signed terms by the connected groups defined before `lem:interface-perturbed-anchored-lifting`" ... "all copies of a repeated label have
the same footprint, so their factorial belongs to a single group").

`interfaceMarkedGasData U hn M β t` is the abstract gas `GasData` (`InterfaceMarkedGasAbstract.lean`) at the
concrete interface objects:

* components: expanded components `B` (finite sets of base components that are their own overlap partition),
  weight `e^{-t E(B)}` (`interfaceExpandedComponentExcess`), footprint the six-class enlargement
  `interfaceWitnessEnlargement U β M B` (geometry held at `β`, weights at `t`: Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]);
* labels: the contact labels `X` of the physical cylinder, footprint `interfaceMarkFaces` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]);
* marks of a label `X`: the reference marks `(X,p)`, `p ∈ φ ∩ N_X`, of weight `a_t(X)/|φ ∩ N_X|`
  (§3.3.8 [`sec:interface-perturbed-absolute-history`]), requiring no component; and the interaction marks `(X,V)`, `V` a nonempty finite set of
  expanded components each of whose footprints meets the footprint of `X`, of weight `a_t(X) D_X(V)` with the
  Möbius coefficient `D_X(V) = ∑_{T ⊆ V} (-1)^{|V|-|T|} h_X(I_T)` (§3.3.8 [`sec:interface-perturbed-absolute-history`]); the interface `I_T` is
  computed by toggling the changed faces of the components of `T` on the reference contact faces, which is
  the corrected toggle identity `interfaceContactToggleIdentity'`.

NB.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The gas components: expanded components, i.e. nonempty compatible finite sets of base components which
are a single block of their own expanded overlap partition (§3.3.8 [`sec:interface-perturbed-absolute-history`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
abbrev InterfaceGasComp : Type :=
  {B : Finset (InterfaceAtomOf M) // B.Nonempty ∧ InterfaceAtomsCompatible B ∧
    interfacePerturbedExpandedComponents B = {B}}

/-- The contact plaquettes changed by one expanded component (a group consisting of that block). -/
def interfaceCompChange (B : InterfaceGasComp M) :
    Finset (U.family.Plaquette (interfacePhysicalContactWorld U hn M.1)) :=
  interfaceGroupContactChange' U hn M.1 M.2 ({B.1} : Finset (Finset (InterfaceAtomOf M)))

/-- The contact plaquettes of the interface `I_T` obtained from the reference by the components of `T`
(toggle of the changed faces, §3.3.8 [`sec:interface-perturbed-absolute-history`]). -/
def interfaceCompToggled (T : Finset (InterfaceGasComp M)) :
    Finset (U.family.Plaquette (interfacePhysicalContactWorld U hn M.1)) :=
  interfacePhysicalContactFaces U hn M.1 M.2 (interfaceReferenceSurface M) ∆
    T.biUnion (interfaceCompChange U hn M)

/-- The contact indicator `h_X(I_T)` (`1` iff the carrier of `X` meets `I_T`). -/
def interfaceCompContact (x : InterfaceContactLabelOf U hn M) (T : Finset (InterfaceGasComp M)) : ℤ :=
  if ∃ p ∈ interfaceCompToggled U hn M T, p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x
  then 1 else 0

/-- The Möbius coefficient `D_X(V) = ∑_{T ⊆ V} (-1)^{|V|-|T|} h_X(I_T)` (§3.3.8 [`sec:interface-perturbed-absolute-history`]). -/
def interfaceCompMobius (x : InterfaceContactLabelOf U hn M) (V : Finset (InterfaceGasComp M)) : ℤ :=
  interfacePerturbedMobiusCoefficient (interfaceCompContact U hn M x) V

/-- A component touches a label when the footprint of the component meets the footprint of the label. -/
def InterfaceGasTouching (β : ℝ) (x : InterfaceContactLabelOf U hn M) (B : InterfaceGasComp M) : Prop :=
  ¬ Disjoint (interfaceWitnessEnlargement U β M B.1) (interfaceMarkFaces U hn M x)

/-- The reference marks `(X,p)` of a label `X`: the plaquettes of the reference contact faces in the carrier
of `X` (§3.3.8 [`sec:interface-perturbed-absolute-history`]). -/
abbrev InterfaceGasRefMark (x : InterfaceContactLabelOf U hn M) : Type :=
  {p // p ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x}

/-- The interaction marks `(X,V)` of a label `X`: nonempty sets of components all touching `X`. -/
abbrev InterfaceGasIntMark (β : ℝ) (x : InterfaceContactLabelOf U hn M) : Type :=
  {V : Finset (InterfaceGasComp M) // V.Nonempty ∧ ∀ B ∈ V, InterfaceGasTouching U hn M β x B}

/-- **The corrected signed marked gas** at the interface objects (geometry at `β`, weights at `t`). -/
def interfaceMarkedGasData (β t : ℝ) : GasData (InterfaceFaceOf n Θ₁ Θ₂) where
  Comp := InterfaceGasComp M
  Lab := InterfaceContactLabelOf U hn M
  Mk x := InterfaceGasRefMark U hn M x ⊕ InterfaceGasIntMark U hn M β x
  cf B := interfaceWitnessEnlargement U β M B.1
  lf := interfaceMarkFaces U hn M
  compat B B' := Disjoint (interfaceExpandedComponentPattern M B.1)
    (interfaceExpandedComponentPattern M B'.1)
  compat_of_disjoint B B' h :=
    Finset.disjoint_of_subset_left (interfaceWitnessEnlargement_cover U β M B.1)
      (Finset.disjoint_of_subset_right (interfaceWitnessEnlargement_cover U β M B'.1) h)
  cw B := Real.exp (-t * interfaceExpandedComponentExcess M B.1)
  mw x m := match m with
    | Sum.inl _ => contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x /
        ((interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).card : ℝ)
    | Sum.inr v => contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
        (interfaceCompMobius U hn M x v.1 : ℝ)
  req x m := match m with
    | Sum.inl _ => ∅
    | Sum.inr v => v.1
  req_overlap x m B hB := by
    rcases m with r | v
    · exact absurd hB (Finset.notMem_empty _)
    · exact v.2.2 B hB

/-- **Corrected marked group activity** (replaces `interfaceInputMarkedGroupActivity`): the weight of a
group, i.e. of an overlap-connected configuration of components and marks.  It is the product over exactly
the objects of the group: a reference mark enters a group only through footprint overlap. -/
def interfaceMarkedGroupActivity' (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config) : ℝ :=
  (interfaceMarkedGasData U hn M β t).weight g

/-- The signed coefficient of the pattern `P`: the sum of the activities of the groups with pattern `P`. -/
def interfaceMarkedPatternCoefficient (β t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) : ℝ :=
  (interfaceMarkedGasData U hn M β t).coeff P

/-- The absolute envelope of the pattern `P`: the sum of the absolute activities of the groups with
pattern `P` (§4 [`sec:model-grassmann`]). -/
def interfaceMarkedPatternEnvelope (β t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) : ℝ≥0∞ :=
  (interfaceMarkedGasData U hn M β t).envelope P

/-- **The primitive sum is an exact hard-core gas of groups** (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]): the sum of the weights of
all configurations of the corrected gas is the sum over finite families of separated groups of the product of
the group activities.  PROVEN (a reindexing; the identification of this gas sum with the positive primitive
completion is the separate statement `InterfaceMarkedGasPrimitiveIdentity`). -/
theorem interfaceMarkedGas_factorization (β t : ℝ) :
    ∑' c : (interfaceMarkedGasData U hn M β t).Config, (interfaceMarkedGasData U hn M β t).weight c =
      ∑' 𝒢 : {𝒢 : Finset (interfaceMarkedGasData U hn M β t).Config //
          ValidFamily (interfaceMarkedGasData U hn M β t).ov 𝒢},
        ∏ g ∈ 𝒢.1, interfaceMarkedGroupActivity' U hn M β t g :=
  (interfaceMarkedGasData U hn M β t).weight_tsum_eq

/-- The coefficient of a pattern is dominated by its absolute envelope. -/
theorem interfaceMarkedPatternCoefficient_le (β t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    ENNReal.ofReal |interfaceMarkedPatternCoefficient U hn M β t P| ≤
      interfaceMarkedPatternEnvelope U hn M β t P :=
  (interfaceMarkedGasData U hn M β t).ofReal_abs_coeff_le P

/-- **The gas is the primitive sum** (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`], `prop:interface-perturbed-absolute-history`
first sentence and `st:interface-completion-gas`): the positive primitive completion of the physical sector of `M`
(the sum over complete histories of `e^{-tE + U_t(I)}`) is the partition function of the corrected gas at `β = t`.
Its proof needs (a) the exponential expansion of `e^{U_t(I_X)}` into reference and interaction marks (contact
sharing, the finite Möbius identity `interfacePerturbedMobius_nonempty_eq`, absolute convergence), (b) the bijection
of complete histories with families of pairwise compatible expanded components (`interfaceHistoryGroups` for the
minimal enlargement, `interfaceHistory_of_compatibleGroups`), (c) the vanishing assertion and the attachment lemma
(a changed face of a component lies in its expanded footprint). It is proved for all sufficiently large
`t` by `interfaceMarkedGas_primitiveIdentity` (`InterfaceMarkedGasPrimitiveIdentity.lean`). -/
def InterfaceMarkedGasPrimitiveIdentity (β t : ℝ) : Prop :=
  ENNReal.ofReal (∑' c : (interfaceMarkedGasData U hn M β t).Config,
      (interfaceMarkedGasData U hn M β t).weight c) =
    interfaceInputPositivePrimitiveCompletion (φ := interfaceReferenceSurface M) U t hn M.1 M.2
      (sosPhysicalImageReference_monotone M)

end
end TiltedIsing.Impl.Interface

/-!
## Statement

* Source: §3.3.8 [`sec:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
* `interfaceMarkedGasData U hn M β t : GasData (InterfaceFaceOf n Θ₁ Θ₂)`.  Quantifier order: `U`, `hn : 3 ≤ n`,
  the physical tiling `M` (reference `φ = interfaceReferenceSurface M`), geometry parameter `β`, weight
  temperature `t`.  No premise.
* `interfaceMarkedGroupActivity'`, `interfaceMarkedPatternCoefficient`, `interfaceMarkedPatternEnvelope`: the
  corrected group activity, coefficient and absolute envelope (the first replaces
  `interfaceInputMarkedGroupActivity`; consumers of the old definition: only
  a module not included in this release through `interfaceInputLiftedPatternCoefficient`).
* `interfaceMarkedGas_factorization`, `interfaceMarkedPatternCoefficient_le`: PROVEN, no premise.
* `InterfaceMarkedGasPrimitiveIdentity`: a closed `Prop`, proved for all sufficiently large `t` by
  `interfaceMarkedGas_primitiveIdentity` (`InterfaceMarkedGasPrimitiveIdentity.lean`).
-/
