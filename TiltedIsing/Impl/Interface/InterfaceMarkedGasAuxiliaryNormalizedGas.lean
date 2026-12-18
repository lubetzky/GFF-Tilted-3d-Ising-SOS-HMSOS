-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNormalizedMarks
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAbstract
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryAttachment
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryAbsoluteBudget
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryChangeCard
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReferenceGroups
public import TiltedIsing.Impl.Interface.ContactSharing

/-! # The signed gas on an actual auxiliary matching cylinder -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Face" => U.family.Plaquette (some s)
local notation "ref" => auxiliaryReference S₀

/-- The contact-carrier footprint of an isolated auxiliary block. -/
def auxiliaryNormalizedBlockFootprint (B : AuxiliaryNormalizedBlock S₀) : Finset Face :=
  auxiliaryWindowContactFaces U s (auxiliaryHistoryExpandedFaces B.val)

/-- Reference incidences and interaction labels of the auxiliary marked gas. -/
abbrev AuxiliaryNormalizedMarkLabel :=
  AuxiliaryReferenceMark U s ⊕ U.family.Label (some s)

/-- The entire reference footprint assigned to a normalized mark. -/
def auxiliaryNormalizedMarkFootprint : AuxiliaryNormalizedMarkLabel U s → Finset Face :=
  Sum.elim (auxiliaryReferenceMarkFootprint U s) fun x =>
    (interfaceContactClosurePattern U (some s) (interfacePerturbedContactFaces U s ref) x).image Subtype.val

/-- An interaction mark requires a nonempty set of isolated blocks each meeting its footprint. -/
def AuxiliaryNormalizedMarkDecoration : AuxiliaryNormalizedMarkLabel U s → Type
  | .inl _ => PUnit
  | .inr x => {J : Finset (AuxiliaryNormalizedBlock S₀) // J.Nonempty ∧
      ∀ B ∈ J, ¬ Disjoint (auxiliaryNormalizedBlockFootprint U s B)
        (auxiliaryNormalizedMarkFootprint U s (.inr x))}

/-- Actual normalized blocks and attached labels give a signed marked hard-core gas
on the matching's own contact plaquette carrier. -/
abbrev auxiliaryNormalizedGasData (t : ℝ) : GasData Face where
  Comp := AuxiliaryNormalizedBlock S₀
  Lab := AuxiliaryNormalizedMarkLabel U s
  Mk := AuxiliaryNormalizedMarkDecoration U s
  cf := auxiliaryNormalizedBlockFootprint U s
  lf := auxiliaryNormalizedMarkFootprint U s
  compat A B := Disjoint (auxiliaryHistoryExpandedFaces A.val) (auxiliaryHistoryExpandedFaces B.val)
  compat_of_disjoint := by
    intro A B h
    apply Finset.disjoint_left.mpr
    intro q hA hB
    unfold auxiliaryNormalizedBlockFootprint auxiliaryWindowContactFaces at h
    exact Finset.disjoint_left.mp h (Finset.mem_image_of_mem _ hA) (Finset.mem_image_of_mem _ hB)
  cw B := Real.exp (-t * B.val.history.excess)
  mw x := match x with
    | .inl a => fun _ => auxiliaryReferenceMarkWeight U s t a
    | .inr x => fun J => auxiliaryNormalizedInteractionWeight U s t J.val x
  req x := match x with
    | .inl _ => fun _ => ∅
    | .inr _ => fun J => J.val
  req_overlap := by
    rintro (x | x) m B hB
    · exact (Finset.notMem_empty _ hB).elim
    · exact m.2.2 B hB

/-- The footprint of an actual history block agrees with that of its normalized copy. -/
theorem auxiliaryBlockMarkFootprint_normalize
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s)) (K : ↥(auxiliaryHistoryExpandedComponents X)) :
    auxiliaryBlockMarkFootprint U s X K.val =
      auxiliaryNormalizedBlockFootprint U s (auxiliaryIsolatedBlock (S := U.sectorEquiv s) X hS K) := by
  exact congrArg (auxiliaryWindowContactFaces U s)
    (auxiliaryIsolatedBlock_window (S := U.sectorEquiv s) X hS K).symm

/-- Every actual nonzero interaction mark gives an eligible normalized decoration. -/
def auxiliaryInteractionMark_normalizedDecoration
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s)) {t : ℝ}
    (m : AuxiliaryInteractionMark U s X) (hm : auxiliaryInteractionWeight U s X t m ≠ 0) :
    AuxiliaryNormalizedMarkDecoration U s (.inr m.2) := by
  have hJ := Finset.mem_erase.mp m.1.2
  refine ⟨auxiliaryNormalizeSubfamily (S := U.sectorEquiv s) hS X m.1.val, ?_, ?_⟩
  · apply Finset.card_pos.mp
    rw [auxiliaryNormalizeSubfamily_card (S := U.sectorEquiv s) hS X _ (Finset.mem_powerset.mp hJ.2)]
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ.1)
  · intro B hB
    obtain ⟨K, hK, rfl⟩ := (mem_auxiliaryNormalizeSubfamily (S := U.sectorEquiv s) hS X m.1.val B).mp hB
    rw [← auxiliaryBlockMarkFootprint_normalize U s hS X K]
    intro hd
    apply auxiliaryInteractionMark_meets U s X hS m hm hK
    exact hd

/-- Eligibility of an original marked occurrence is read on its normalized
required blocks. Reference incidences are always eligible. -/
def AuxiliaryActualMarkEligible
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s)) :
    AuxiliaryReferenceMark U s ⊕ AuxiliaryInteractionMark U s X → Prop
  | .inl _ => True
  | .inr m => ∀ B ∈ auxiliaryNormalizeSubfamily (S := U.sectorEquiv s) hS X m.1.val,
      ¬ Disjoint (auxiliaryNormalizedBlockFootprint U s B)
        (auxiliaryNormalizedMarkFootprint U s (.inr m.2))

/-- An original ineligible mark has zero weight. -/
theorem auxiliaryActualMark_weight_zero_of_ineligible
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s)) (t : ℝ)
    (m : AuxiliaryReferenceMark U s ⊕ AuxiliaryInteractionMark U s X)
    (hm : ¬ AuxiliaryActualMarkEligible U s hS X m) :
    m.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryInteractionWeight U s X t) = 0 := by
  rcases m with m | m
  · exact (hm trivial).elim
  · by_contra h
    exact hm (auxiliaryInteractionMark_normalizedDecoration U s hS X m h).2.2

variable (t : ℝ)

local notation "G" => auxiliaryNormalizedGasData U s t

/-- A normalized mark over a block collection has all its required blocks in that collection. -/
abbrev AuxiliaryNormalizedMarkOn (F : Finset (AuxiliaryNormalizedBlock S₀)) :=
  {m : (Σ x : (G).Lab, (G).Mk x) // (G).req m.1 m.2 ⊆ F}

/-- Moving to normalized block indices preserves exactly the eligible mark occurrences. -/
def auxiliaryEligibleMarkEquiv
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s)) :
    {m : AuxiliaryReferenceMark U s ⊕ AuxiliaryInteractionMark U s X //
      AuxiliaryActualMarkEligible U s hS X m} ≃
      AuxiliaryNormalizedMarkOn U s t (auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS X) := by
  let e := auxiliaryNormalizedSubfamilyEquiv (S := U.sectorEquiv s) hS X
  have hnonempty (a : AuxiliaryInteractionSupport X) :
      (e a).val.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (e a).2).1
  have hsubset (a : AuxiliaryInteractionSupport X) :
      (e a).val ⊆ auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS X :=
    Finset.mem_powerset.mp (Finset.mem_erase.mp (e a).2).2
  refine Equiv.ofBijective (fun a => match a with
    | ⟨.inl m, _⟩ => ⟨⟨.inl m, PUnit.unit⟩, Finset.empty_subset _⟩
    | ⟨.inr m, hm⟩ => ⟨⟨.inr m.2, ⟨(e m.1).val, hnonempty m.1, hm⟩⟩, hsubset m.1⟩) ?_
  constructor
  · rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ he
    · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj (congrArg (fun v => v.val.1) he)))
    · cases congrArg (fun v => v.val.1) he
    · cases congrArg (fun v => v.val.1) he
    · have hl := Sum.inr.inj (congrArg (fun v => v.val.1) he)
      rcases a with ⟨a, x⟩
      rcases b with ⟨b, y⟩
      change x = y at hl
      subst y
      have hh := congrArg (fun v : AuxiliaryNormalizedMarkOn U s t
          (auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS X) =>
        (G).req v.val.1 v.val.2) he
      change (e a).val = (e b).val at hh
      have h := e.injective (Subtype.ext hh)
      exact Subtype.ext (congrArg (fun c => Sum.inr (c, x)) h)
  · rintro ⟨⟨r | x, m⟩, hm⟩
    · cases m
      exact ⟨⟨.inl r, trivial⟩, rfl⟩
    · let J : ↥((auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS X).powerset.erase ∅) :=
        ⟨m.val, Finset.mem_erase.mpr ⟨m.2.1.ne_empty, Finset.mem_powerset.mpr hm⟩⟩
      let a := e.symm J
      have he : (e a).val = m.val := congrArg Subtype.val (e.apply_symm_apply J)
      have hgood : AuxiliaryActualMarkEligible U s hS X (.inr (a, x)) := by
        change ∀ B ∈ (e a).val, _
        rw [he]
        exact m.2.2
      refine ⟨⟨.inr (a, x), hgood⟩, Subtype.ext ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext he))

/-- Normalizing an eligible occurrence preserves its signed mark activity. -/
theorem auxiliaryEligibleMarkEquiv_weight
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (m : {m : AuxiliaryReferenceMark U s ⊕ AuxiliaryInteractionMark U s X //
      AuxiliaryActualMarkEligible U s hS X m}) :
    let a := auxiliaryEligibleMarkEquiv U s t hS X m
    (G).mw a.val.1 a.val.2 =
      m.val.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryInteractionWeight U s X t) := by
  rcases m with ⟨m | m, hm⟩
  · rfl
  · exact (auxiliaryInteractionWeight_normalize U s hS X t m).symm

end
end TiltedIsing.Impl.Interface
