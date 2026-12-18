-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReference
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasDecomposition
public import TiltedIsing.Impl.Interface.ContactSharing

/-! # Group activities in an auxiliary sector with no vertical lozenges -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open MarkedGas
open scoped Classical ENNReal

noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

/-- A label's footprint on its own matching surface is the tiling closure of its projected
carrier (the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]). All reference incidences of that label have the same footprint. -/
def auxiliaryReferenceMarkFootprint (m : AuxiliaryReferenceMark U s) :
    Finset (U.family.Plaquette (some s)) :=
  (interfaceContactClosurePattern U (some s)
    (interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))) m.1).image
      Subtype.val

/-- The overlap relation of reference marks in the cylinder of their matching. -/
def AuxiliaryReferenceMarkOverlap (m m' : AuxiliaryReferenceMark U s) : Prop :=
  ¬ Disjoint (auxiliaryReferenceMarkFootprint U s m) (auxiliaryReferenceMarkFootprint U s m')

/-- The activity of a reference-mark configuration, with its multiplicity factorials
(Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
def auxiliaryReferenceConfigWeight (t : ℝ) (c : AuxiliaryReferenceMark U s →₀ ℕ) : ℝ :=
  c.prod fun m l => auxiliaryReferenceMarkWeight U s t m ^ l / (l.factorial : ℝ)

/-- When the matching has no vertical lozenges, the actual primitive completion equals the
sum over disjoint groups of reference marks on the matching's own cylinder. -/
theorem auxiliaryReferenceGroups_completion_noVertical (t : ℝ) (ht : U.threshold ≤ t)
    (h : Lozenge.lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2 = 0) :
    Summable (fun F : {F : Finset (AuxiliaryReferenceMark U s →₀ ℕ) //
      ValidFamily (AuxiliaryReferenceMarkOverlap U s) F} =>
      ‖∏ g ∈ F.1, auxiliaryReferenceConfigWeight U s t g‖) ∧
    ENNReal.ofReal (∑' F : {F : Finset (AuxiliaryReferenceMark U s →₀ ℕ) //
      ValidFamily (AuxiliaryReferenceMarkOverlap U s) F},
      ∏ g ∈ F.1, auxiliaryReferenceConfigWeight U s t g) =
      interfacePerturbedPositivePrimitiveCompletion U s t := by
  let ov := AuxiliaryReferenceMarkOverlap U s
  let w := auxiliaryReferenceConfigWeight U s t
  have hsymm : OvSymm ov := fun m m' h₁ h₂ => h₁ h₂.symm
  have hmul (a b : AuxiliaryReferenceMark U s →₀ ℕ) (hsep : Separated ov a b) :
      w (a + b) = w a * w b := by
    have hd : Disjoint a.support b.support := Finset.disjoint_left.mpr fun m ha hb =>
      (hsep m ha m hb).1 rfl
    exact Finsupp.prod_add_index_of_disjoint hd _
  have hone : w 0 = 1 := by simp [w, auxiliaryReferenceConfigWeight]
  have hsum : (∑' c, w c) =
      ∑' F : {F : Finset (AuxiliaryReferenceMark U s →₀ ℕ) // ValidFamily ov F},
        ∏ g ∈ F.1, w g := by
    rw [markedGas_tsum_eq ov hsymm w]
    exact tsum_congr fun F => familyConfig_prod ov w hmul hone F.1 F.2
  obtain ⟨hs, heq⟩ := auxiliaryReferenceMark_completion_noVertical U s t ht h
  constructor
  · have hs' : Summable (fun c => ‖w c‖) := hs
    refine ((markedGasFamilyEquiv ov hsymm).summable_iff.mpr hs').congr fun F => ?_
    exact congrArg norm (familyConfig_prod ov w hmul hone F.1 F.2)
  change ENNReal.ofReal (∑' F : {F : Finset (AuxiliaryReferenceMark U s →₀ ℕ) //
    ValidFamily ov F}, ∏ g ∈ F.1, w g) = _
  rw [← hsum]
  exact heq

end
end TiltedIsing.Impl.Interface

/-!
## `auxiliaryReferenceGroups_completion_noVertical`

```lean
theorem auxiliaryReferenceGroups_completion_noVertical {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ) (ht : U.threshold ≤ t)
    (h : Lozenge.lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2 = 0) :
    Summable (fun F : {F : Finset (AuxiliaryReferenceMark U s →₀ ℕ) //
      ValidFamily (AuxiliaryReferenceMarkOverlap U s) F} =>
      ‖∏ g ∈ F.1, auxiliaryReferenceConfigWeight U s t g‖) ∧
    ENNReal.ofReal (∑' F : {F : Finset (AuxiliaryReferenceMark U s →₀ ℕ) //
      ValidFamily (AuxiliaryReferenceMarkOverlap U s) F},
      ∏ g ∈ F.1, auxiliaryReferenceConfigWeight U s t g) =
      interfacePerturbedPositivePrimitiveCompletion U s t
```

* Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`], zero-vertical branch. `s` is the matching's auxiliary sector,
  `h` says that its vertical orientation count is zero, and `ht` places
  the weight temperature in the anchored-norm regime.
* `ValidFamily` indexes finite families of connected groups with pairwise
  separated reference footprints. Each activity is a product over the incidences
  in that group and includes the factorial for each multiplicity.
* The conclusion gives absolute summability and identifies the signed grouped
  sum with the positive primitive completion on the same matching cylinder.
-/
