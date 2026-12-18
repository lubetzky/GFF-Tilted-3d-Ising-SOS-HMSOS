-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceInputData
public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletionIdentity
public import TiltedIsing.Impl.Interface.HistoryContactVariation
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPositiveMarks

/-! # Contact marks on the actual three-stage interface carrier

Definitions for `st:interface-completion-gas` and
`eq:interface-perturbed-all-sector-absolute-budget`, Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
Each subfamily is evaluated using the actual complete history obtained by
component deletion; all contact labels live on the physical cylinder of the
matching, so the same-cylinder equivalence applies without changing the
label carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Finite actual base-component carrier of a complete three-stage history.
The graph vertices are the lower-history components and the third-stage
defects from `CompleteInterfaceHistory` (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-/
noncomputable def interfaceInputComponents
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    Finset (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent := by
  classical
  letI : Fintype (InterfaceBaseObject X.lower X.verticalDefects) := Fintype.ofFinite _
  letI : Fintype (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent :=
    Fintype.ofFinite _
  exact Finset.univ

/-- The actual selected three-stage history for a finite set of base
components, supplied by the independent-deletion constructor.
-/
noncomputable def interfaceInputSubfamilyHistory
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (T : Finset (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ :=
  Classical.choose (interfaceComponents_independentDeletion_innerData X (fun C => C ∈ T))

/-- The actual surface associated with a subfamily. The empty subfamily is
the source reference `φ`; nonempty subfamilies use the interface rebuilt by
the three-stage component-deletion constructor.
-/
noncomputable def interfaceInputSubfamilySurface
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (T : Finset (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    PeriodicTorusSurface n Θ₁ Θ₂ :=
  if T = ∅ then φ else (interfaceInputSubfamilyHistory X T).periodicInterface

/-- Contact indicator of one subfamily's actual three-step image, on the
label carrier of a matching's physical cylinder.
-/
noncomputable def interfaceInputSubfamilyContact {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (T : Finset (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) : ℝ :=
  contactIndicator U.family (interfacePhysicalContactWorld U hn M) x
    (interfacePhysicalContactFaces U hn M hM (interfaceInputSubfamilySurface X T))

/-- Inclusion–exclusion coefficient of the contact indicator for a finite
set of actual history components (§3.3.8 [`sec:interface-perturbed-absolute-history`]). -/
noncomputable def interfaceInputMobiusDifference {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (V : Finset (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) : ℝ :=
  ∑ T ∈ V.powerset,
    (-1 : ℝ) ^ (V.card - T.card) * interfaceInputSubfamilyContact U hn M hM X T x

/-- The absolute Möbius coefficient of one contact label is bounded by the
number of its subset terms (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). Each
contact indicator is either zero or one, so the triangle inequality gives
the factor `2^|V|`. -/
theorem interfaceInputMobiusDifference_abs_le {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (V : Finset (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) :
    |interfaceInputMobiusDifference U hn M hM X V x| ≤ 2 ^ V.card := by
  classical
  unfold interfaceInputMobiusDifference
  calc
    |∑ T ∈ V.powerset,
        (-1 : ℝ) ^ (V.card - T.card) *
          interfaceInputSubfamilyContact U hn M hM X T x| ≤
      ∑ T ∈ V.powerset,
        |(-1 : ℝ) ^ (V.card - T.card) *
          interfaceInputSubfamilyContact U hn M hM X T x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ V.powerset, 1 := by
      apply Finset.sum_le_sum
      intro T hT
      simp only [abs_mul, abs_pow]
      have hcontact : |interfaceInputSubfamilyContact U hn M hM X T x| ≤ 1 := by
        simp only [interfaceInputSubfamilyContact, contactIndicator]
        split_ifs <;> norm_num
      have hone : |(-1 : ℝ)| ^ (V.card - T.card) = 1 := by norm_num
      rw [hone, one_mul]
      exact hcontact
    _ = 2 ^ V.card := by simp

private theorem interfaceInput_sum_two_pow_card_powerset
    {α : Type*} [DecidableEq α] (S : Finset α) :
    (∑ T ∈ S.powerset, (2 : ℝ) ^ T.card) = 3 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have hsecond :
        (∑ T ∈ S.powerset, (2 : ℝ) ^ (insert a T).card) =
          2 * ∑ T ∈ S.powerset, (2 : ℝ) ^ T.card := by
      calc
        (∑ T ∈ S.powerset, (2 : ℝ) ^ (insert a T).card) =
            ∑ T ∈ S.powerset, 2 * (2 : ℝ) ^ T.card := by
          apply Finset.sum_congr rfl
          intro T hT
          have hat : a ∉ T := fun hmem => ha (Finset.mem_powerset.mp hT hmem)
          rw [Finset.card_insert_of_notMem hat, pow_succ]
          ring
        _ = 2 * ∑ T ∈ S.powerset, (2 : ℝ) ^ T.card := by rw [← Finset.mul_sum]
    rw [hsecond]
    have hcombine :
        (∑ T ∈ S.powerset, (2 : ℝ) ^ T.card) +
          2 * (∑ T ∈ S.powerset, (2 : ℝ) ^ T.card) =
          3 * (∑ T ∈ S.powerset, (2 : ℝ) ^ T.card) := by ring
    rw [hcombine, ih, Finset.card_insert_of_notMem ha, pow_succ]
    ring

/-- The full absolute inclusion–exclusion envelope for one label is at most
`3^|V|-1`: the coefficient for each nonempty subfamily costs at most
`2^|T|`, and the finite powerset sum is evaluated exactly. This is the
combinatorial part of the all-sector budget proof at Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. -/
theorem interfaceInputMobiusTotal_abs_le {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) :
    (∑ V ∈ (interfaceInputComponents X).powerset.erase ∅,
      |interfaceInputMobiusDifference U hn M hM X V x|) ≤
        3 ^ (interfaceInputComponents X).card - 1 := by
  classical
  let S := interfaceInputComponents X
  have hsum := interfaceInput_sum_two_pow_card_powerset S
  have hmembership : ∅ ∈ S.powerset := Finset.empty_mem_powerset S
  have hdecomp : S.powerset = insert ∅ (S.powerset.erase ∅) :=
    (Finset.insert_erase hmembership).symm
  have hpow :
      (∑ V ∈ S.powerset.erase ∅, (2 : ℝ) ^ V.card) = 3 ^ S.card - 1 := by
    rw [hdecomp, Finset.sum_insert (Finset.notMem_erase _ _)] at hsum
    simp only [Finset.card_empty, pow_zero] at hsum
    linarith
  calc
    _ ≤ ∑ V ∈ S.powerset.erase ∅, (2 : ℝ) ^ V.card := by
      apply Finset.sum_le_sum
      intro V hV
      exact interfaceInputMobiusDifference_abs_le U hn M hM X V x
    _ = 3 ^ S.card - 1 := hpow

/-- An interaction mark consists of one actual cylinder label and a
nonempty finite set of base-history components. -/
abbrev InterfaceInputInteractionMark {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :=
  {p : U.family.Label (interfacePhysicalContactWorld U hn M) ×
      Finset (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent //
    p.2.Nonempty}

/-- Signed weight of an interaction mark, with the source coefficient,
mass, and exact Möbius difference (§3.3.8 [`sec:interface-perturbed-absolute-history`]).
-/
noncomputable def interfaceInputInteractionMarkWeight {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (m : InterfaceInputInteractionMark U hn M X) : ℝ :=
  contactActivity U.family t (interfacePhysicalContactWorld U hn M) m.1.1 *
    interfaceInputMobiusDifference U hn M hM X m.1.2 m.1.1

/-- The actual reference contact-carrier intersection for one label. -/
noncomputable def interfaceInputReferenceCarrier {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) :
    Finset (U.family.Plaquette (interfacePhysicalContactWorld U hn M)) :=
  interfacePhysicalContactFaces U hn M hM φ ∩
    U.family.carrier (interfacePhysicalContactWorld U hn M) x

/-- A reference mark is an actual carrier plaquette of the reference
configuration together with the label that charges it.
-/
abbrev InterfaceInputReferenceMark {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) :=
  {p : U.family.Label (interfacePhysicalContactWorld U hn M) ×
      U.family.Plaquette (interfacePhysicalContactWorld U hn M) //
    p.2 ∈ interfaceInputReferenceCarrier (φ := φ) U hn M hM p.1}

/-- Weight of a reference mark. Division by the size of the complete
reference/carrier intersection is the source normalization
(§3.3.8 [`sec:interface-perturbed-absolute-history`]).
-/
noncomputable def interfaceInputReferenceMarkWeight {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (m : InterfaceInputReferenceMark U hn M hM φ) : ℝ :=
  contactActivity U.family t (interfacePhysicalContactWorld U hn M) m.1.1 /
    ((interfaceInputReferenceCarrier (φ := φ) U hn M hM m.1.1).card : ℝ)

/-- The anchored positive-mark estimate on the actual physical matching
cylinder, obtained by instantiating the source's all-sector estimate at the
sector selected by `M` (eq. (6.34) [`eq:interface-perturbed-positive-mark-budget`]). -/
theorem interfaceInput_physicalCylinderAnchoredMarkBudget {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ c₀ C c β₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
          (M : TorusTiling n Θ₁ Θ₂)
          (p : U.family.Plaquette (interfacePhysicalContactWorld U hn M)),
          (∑' x, if p ∈ U.family.carrier
              (interfacePhysicalContactWorld U hn M) x then
            ENNReal.ofReal (interfacePositiveMarkWeight U.family β
              (interfacePhysicalContactWorld U hn M) x *
              Real.exp (c₀ * β *
                (U.family.mass (interfacePhysicalContactWorld U hn M) x : ℝ)))
            else 0) ≤ ENNReal.ofReal (C * Real.exp (-c * β)) := by
  obtain ⟨c₀, C, c, β₀, hc₀, hC, hc, hbound⟩ :=
    interfacePerturbedPositiveMarkBudget U
  refine ⟨c₀, C, c, β₀, hc₀, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ hn M p
  exact hbound β hβ (interfacePhysicalContactWorld U hn M) p

end
end TiltedIsing.Impl.Interface
end

/-!
## Source statements

* `interfaceInputComponents` is the finite set of components of the actual lower-plus-third-stage
 overlap graph, matching the source component family at Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
* `interfaceInputSubfamilyHistory` retains the three-stage history obtained by independently
 deleting all components outside `T`; its provider is the compiled deletion identity.
* `interfaceInputSubfamilySurface` implements `I_∅ = φ` and the actual selected history surface
 for nonempty subfamilies, as in §3.3.8 [`sec:interface-perturbed-absolute-history`].
* `interfaceInputSubfamilyContact` evaluates the contact indicator using physical faces and the
 matching-cylinder label carrier, with cylinder identifications packaged in
 `InterfaceInputData`.
* `interfaceInputMobiusDifference` is the finite subset sum
 `D_X(V) = ∑_{T⊆V} (-1)^{|V|-|T|} h_X(I_T)` from §3.3.8 [`sec:interface-perturbed-absolute-history`].
* `interfaceInputMobiusDifference_abs_le` bounds one label's inclusion–exclusion coefficient by `2^|V|`, using that each contact indicator is zero or one; this is the per-label estimate used in the same-argument all-sector budget at Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
* `interfaceInputMobiusTotal_abs_le` sums that bound over nonempty component subfamilies and evaluates the powerset sum as `3^|X|-1`; this gives the finite combinatorial envelope before applying the activity and auxiliary-history budgets at Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
* `InterfaceInputInteractionMark` and `interfaceInputInteractionMarkWeight` are the actual
 `(X,V)` mark and `b_X D_X(V) exp(-t m_X)` from §3.3.8 [`sec:interface-perturbed-absolute-history`].
* `InterfaceInputReferenceMark` and `interfaceInputReferenceMarkWeight` are the `(X,p)` mark and
 its carrier-size normalization from §3.3.8 [`sec:interface-perturbed-absolute-history`].
* `interfaceInput_physicalCylinderAnchoredMarkBudget` instantiates the positive mark budget at
 the actual physical matching cylinder, retaining the source's uniform constants and the
 matching's plaque and label carriers.
-/
