-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPositivePrimitive
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSignedExp
import TiltedIsing.Impl.Interface.ContactVariation

/-! # Reference marks on the cylinder of an auxiliary matching -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

/-- The incidences of a contact label with the reference of its own matching sector
(§3.3.8 [`sec:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
def auxiliaryReferenceMarkSites (x : U.family.Label (some s)) :
    Finset (U.family.Plaquette (some s)) :=
  interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) ∩
    U.family.carrier (some s) x

/-- A reference mark records both the contact label and its reference incidence. -/
abbrev AuxiliaryReferenceMark :=
  Σ x, {p // p ∈ auxiliaryReferenceMarkSites U s x}

/-- Each incidence receives an equal share of its label's activity. -/
def auxiliaryReferenceMarkWeight (t : ℝ) (m : AuxiliaryReferenceMark U s) : ℝ :=
  contactActivity U.family t (some s) m.1 / (auxiliaryReferenceMarkSites U s m.1).card

private theorem auxiliaryReferenceMark_tsum_fibre (t : ℝ) (x : U.family.Label (some s)) :
    (∑' p : {p // p ∈ auxiliaryReferenceMarkSites U s x},
      auxiliaryReferenceMarkWeight U s t ⟨x, p⟩) =
      restrictedContactTerm U.family t (some s) (fun _ => True)
        (interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))) x := by
  let I := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
  let A := auxiliaryReferenceMarkSites U s x
  have hiff : (∃ p, p ∈ I ∧ p ∈ U.family.carrier (some s) x) ↔ A.Nonempty := by
    simp [A, I, auxiliaryReferenceMarkSites, Finset.Nonempty]
  change (∑' p : {p // p ∈ A}, contactActivity U.family t (some s) x / (A.card : ℝ)) = _
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  change (A.card : ℝ) * (contactActivity U.family t (some s) x / (A.card : ℝ)) =
    restrictedContactTerm U.family t (some s) (fun _ => True) I x
  by_cases hA : A.Nonempty
  · have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
    simp only [restrictedContactTerm, contactIndicator, ite_eq_left trivial, ite_eq_left (hiff.mpr hA), mul_one]
    field_simp
  · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hcontact := mt hiff.mp hA
    simp [hempty, restrictedContactTerm, contactIndicator, hcontact]

/-- Splitting the label activity among its reference incidences preserves the contact energy
and yields an absolutely summable family on every auxiliary cylinder. -/
theorem auxiliaryReferenceMark_sum (t : ℝ) (ht : U.threshold ≤ t) :
    Summable (fun m : AuxiliaryReferenceMark U s => |auxiliaryReferenceMarkWeight U s t m|) ∧
      (∑' m : AuxiliaryReferenceMark U s, auxiliaryReferenceMarkWeight U s t m) =
        interfacePerturbedEnergy U s t (auxiliaryReference (U.sectorEquiv s)) ∧
      (∑' m : AuxiliaryReferenceMark U s, |auxiliaryReferenceMarkWeight U s t m|) ≤
        (interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))).card *
          (U.normC * Real.exp (-U.normc * t)) := by
  let I := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
  let f := restrictedContactTerm U.family t (some s) (fun _ => True) I
  have hvariation :=
    interfaceContactVariation U.family U.normC U.normc U.threshold
      U.normC_pos U.normc_pos U.threshold_pos U.contactNormBound t ht (some s)
      (fun _ => True) (fun _ => True) I I
  have hf : Summable f := hvariation.2.2.2.2.2.1
  have hinner (x : U.family.Label (some s)) :
      (∑' p : {p // p ∈ auxiliaryReferenceMarkSites U s x},
        ENNReal.ofReal |auxiliaryReferenceMarkWeight U s t ⟨x, p⟩|) =
        ENNReal.ofReal |f x| := by
    let A := auxiliaryReferenceMarkSites U s x
    have heq := auxiliaryReferenceMark_tsum_fibre U s t x
    change (∑' _ : {p // p ∈ A}, contactActivity U.family t (some s) x / (A.card : ℝ)) =
      f x at heq
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul] at heq
    change (∑' _ : {p // p ∈ A}, ENNReal.ofReal
      |contactActivity U.family t (some s) x / (A.card : ℝ)|) = _
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← heq,
      abs_mul (A.card : ℝ) (contactActivity U.family t (some s) x / (A.card : ℝ)),
      abs_of_nonneg (show (0 : ℝ) ≤ A.card from Nat.cast_nonneg _)]
  have hfinite : (∑' m : AuxiliaryReferenceMark U s,
      ENNReal.ofReal |auxiliaryReferenceMarkWeight U s t m|) ≠ ⊤ := by
    rw [ENNReal.tsum_sigma' (fun m : AuxiliaryReferenceMark U s =>
      ENNReal.ofReal |auxiliaryReferenceMarkWeight U s t m|)]
    simp_rw [hinner]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => abs_nonneg (f x)) hf.abs]
    exact ENNReal.ofReal_ne_top
  have habs : Summable (fun m : AuxiliaryReferenceMark U s => |auxiliaryReferenceMarkWeight U s t m|) := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal hfinite
  refine ⟨habs, ?_, ?_⟩
  · rw [habs.of_abs.tsum_sigma]
    simp_rw [auxiliaryReferenceMark_tsum_fibre]
    simp [restrictedContactTerm, interfacePerturbedEnergy, interfaceContactFunctional]
  · have habsEq : (∑' m : AuxiliaryReferenceMark U s, |auxiliaryReferenceMarkWeight U s t m|) =
        ∑' x, |f x| := by
      rw [habs.tsum_sigma' (fun x => habs.sigma_factor x)]
      apply tsum_congr
      intro x
      have h := congrArg ENNReal.toReal (hinner x)
      rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at h
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
    rw [habsEq]
    exact hvariation.2.1

/-- In the sector with no vertical lozenges the primitive completion is the
absolutely convergent reference-mark gas (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryReferenceMark_completion_noVertical (t : ℝ) (ht : U.threshold ≤ t)
    (h : lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2 = 0) :
    Summable (fun c : AuxiliaryReferenceMark U s →₀ ℕ =>
      ‖c.prod (fun m l => auxiliaryReferenceMarkWeight U s t m ^ l / (l.factorial : ℝ))‖) ∧
    ENNReal.ofReal (∑' c : AuxiliaryReferenceMark U s →₀ ℕ,
      c.prod (fun m l => auxiliaryReferenceMarkWeight U s t m ^ l / (l.factorial : ℝ))) =
      interfacePerturbedPositivePrimitiveCompletion U s t := by
  obtain ⟨hsum, heq, _⟩ := auxiliaryReferenceMark_sum U s t ht
  obtain ⟨hconfig, hexp⟩ := MarkedGas.tsum_config_eq_exp _ hsum
  refine ⟨hconfig, ?_⟩
  rw [hexp, heq, interfacePerturbedPositivePrimitiveCompletion_of_noVertical U s t h]

end
end TiltedIsing.Impl.Interface

/-!
## `auxiliaryReferenceMark_completion_noVertical`

```lean
theorem auxiliaryReferenceMark_completion_noVertical {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ) (ht : U.threshold ≤ t)
    (h : lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2 = 0) :
    Summable (fun c : AuxiliaryReferenceMark U s →₀ ℕ =>
      ‖c.prod (fun m l => auxiliaryReferenceMarkWeight U s t m ^ l / (l.factorial : ℝ))‖) ∧
    ENNReal.ofReal (∑' c : AuxiliaryReferenceMark U s →₀ ℕ,
      c.prod (fun m l => auxiliaryReferenceMarkWeight U s t m ^ l / (l.factorial : ℝ))) =
      interfacePerturbedPositivePrimitiveCompletion U s t
```

* This is the reference-mark expansion in the `N₃ = 0` branch of Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
* The sector and its perturbation are `s` and `U`. The temperature is in the
  anchored-norm regime `U.threshold ≤ t`.
* Each reference incidence is an index of the multiplicity function `c`.
  `l.factorial` accounts for repetitions. The first conjunct proves absolute
  summability and the second identifies the signed sum with the primitive completion.
-/
