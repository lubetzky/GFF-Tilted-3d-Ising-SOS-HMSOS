-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ContactVariation
public import TiltedIsing.Impl.Interface.Perturbation

/-!
# Contact sharing over closure patterns

This is the equal-share identity in the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`].  A closure pattern is
the set of reference faces whose projected lozenges meet the projected plaquette carrier.  Since
it is a subset of the finite reference interface, pattern regrouping is a finite partition.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge

noncomputable local instance {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (w : Option U.family.Sector) : DecidableEq (U.family.Plaquette w) := Classical.decEq _

/-- The tiling closure of a projected carrier inside a finite reference interface. A face is in
the closure exactly when its projected lozenge shares an elementary triangle with the full
projected label carrier (the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]). Its triangle image is computed
from the planar projection or, in an auxiliary sector, modulo the diagonal period lattice.
This removes dependence on the arbitrary `liftOne` representative of a quotient face. -/
noncomputable def interfacePlaquetteMeetsProjectedCarrier {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (w : Option U.family.Sector)
    (p : U.family.Plaquette w) (x : U.family.Label w) : Prop := by
  classical
  cases w with
  | none =>
      exact ∃ q, q ∈ U.projectedPlaquetteTriangles none p ∧
        q ∈ U.projectedCarrier none x
  | some s =>
      let S := U.sectorEquiv s
      exact ∃ q, q ∈ U.projectedPlaquetteTriangles (some s) p ∧
        ∃ v, v ∈ U.projectedCarrier (some s) x ∧
          ∃ d : diagonalLattice S.n S.Θ₁ S.Θ₂, translateHex d.val q = v

/-- The source's closure relation is a quotient relation in an auxiliary sector: the contact-face
triangles and the label's own connected-lift projection agree after a diagonal period translation.
The projection of every `Γ_M` period is its diagonal period, by `matchingPeriodHom_projection`.
Source: the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]. -/
noncomputable def interfaceContactClosurePattern {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (w : Option U.family.Sector) (I : Finset (U.family.Plaquette w))
    (x : U.family.Label w) : Finset {p // p ∈ I} := by
  classical
  exact I.attach.filter fun p =>
    interfacePlaquetteMeetsProjectedCarrier U w p.1 x

/-- The contact faces of a label in a finite interface, `I ∩ N_X`. -/
noncomputable def interfaceContactFaces {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (w : Option F.Sector) (I : Finset (F.Plaquette w)) (x : F.Label w) :
    Finset (F.Plaquette w) := by
  classical
  exact I.filter fun p => p ∈ F.carrier w x

/-- The share assigned to a contact face, namely `a_t(X) / |I ∩ N_X|`. -/
noncomputable def interfaceContactFaceShare {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (I : Finset (F.Plaquette w))
    (x : F.Label w) (p : F.Plaquette w) : ℝ := by
  classical
  let C := interfaceContactFaces F w I x
  exact if p ∈ C then contactActivity F t w x / (C.card : ℝ) else 0

/-- The total of the equal shares assigned to one label's contact faces. -/
noncomputable def interfaceLabelContactShareSum {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (I : Finset (F.Plaquette w))
    (x : F.Label w) : ℝ := by
  classical
  exact ∑ p ∈ interfaceContactFaces F w I x,
    contactActivity F t w x / ((interfaceContactFaces F w I x).card : ℝ)

/-- The equal shares of a label sum to its activity times the contact indicator. -/
theorem interfaceLabelContactShareSum_eq_term {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (I : Finset (F.Plaquette w)) (x : F.Label w) :
    interfaceLabelContactShareSum F t w I x =
      contactActivity F t w x * contactIndicator F w x I := by
  classical
  let C := interfaceContactFaces F w I x
  have hcontact : (∃ p, p ∈ I ∧ p ∈ F.carrier w x) ↔ C.Nonempty := by
    constructor
    · rintro ⟨p,hpI,hpX⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hpI,hpX⟩⟩
    · rintro ⟨p,hp⟩
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hsum : interfaceLabelContactShareSum F t w I x =
      if C.Nonempty then contactActivity F t w x else 0 := by
    by_cases hC : C.Nonempty
    · have hcard : (C.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr hC).ne'
      unfold interfaceLabelContactShareSum
      change (∑ p ∈ C, contactActivity F t w x / (C.card : ℝ)) = _
      simp only [if_pos hC]
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard]
    · have hCeq : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      unfold interfaceLabelContactShareSum
      change (∑ p ∈ C, contactActivity F t w x / (C.card : ℝ)) = _
      rw [if_neg hC, hCeq]
      simp
  have hIndicator : contactIndicator F w x I =
      (if C.Nonempty then (1 : ℝ) else 0) := by
    unfold contactIndicator
    simp only [hcontact]
  rw [hsum, hIndicator]
  by_cases hC : C.Nonempty <;> simp [hC]

/-- Restrict the share sum to a chosen label family. -/
noncomputable def restrictedInterfaceLabelShareSum {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (t : ℝ) (w : Option F.Sector)
    (keep : F.Label w → Prop) (I : Finset (F.Plaquette w)) (x : F.Label w) : ℝ := by
  classical
  exact if keep x then interfaceLabelContactShareSum F t w I x else 0

/-- The restricted share total is the restricted contact summand. -/
theorem restrictedInterfaceLabelShareSum_eq_term {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (t : ℝ) (w : Option F.Sector)
    (keep : F.Label w → Prop) (I : Finset (F.Plaquette w)) (x : F.Label w) :
    restrictedInterfaceLabelShareSum F t w keep I x =
      restrictedContactTerm F t w keep I x := by
  classical
  by_cases hk : keep x
  · simp [restrictedInterfaceLabelShareSum, restrictedContactTerm, hk,
      interfaceLabelContactShareSum_eq_term]
  · simp [restrictedInterfaceLabelShareSum, restrictedContactTerm, hk]

/-- The pattern potential assigned to one finite closure pattern is the sum of the shares from
labels having that closure. -/
noncomputable def interfacePatternPotential {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (t : ℝ) (w : Option U.family.Sector) (keep : U.family.Label w → Prop)
    (I : Finset (U.family.Plaquette w)) (P : Finset {p // p ∈ I}) : ℝ := by
  classical
  letI : Countable (U.family.Label w) := U.family.countableLabel w
  exact ∑' x : {x : U.family.Label w //
      interfaceContactClosurePattern U w I x = P},
    restrictedInterfaceLabelShareSum U.family t w keep I x.1

/-- Sharing the restricted contact weight equally among contact faces and regrouping by the
tiling closure pattern preserves the restricted contact energy. -/
private theorem interfaceContactSharingIdentity_restricted {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (ht : U.threshold ≤ t)
    (w : Option U.family.Sector) (keep : U.family.Label w → Prop)
    (I : Finset (U.family.Plaquette w)) :
    restrictedContactEnergy U.family t w keep I =
      ∑' P : Finset {p // p ∈ I}, interfacePatternPotential U t w keep I P := by
  classical
  let F := U.family
  have hC : 0 < U.normC := U.normC_pos
  have hc : 0 < U.normc := U.normc_pos
  have ht₀ : 0 < U.threshold := U.threshold_pos
  have hNorm : interfaceContactNorm U.normC U.normc U.threshold F := U.contactNorm
  let α := Finset {p // p ∈ I}
  let pattern (x : F.Label w) : α := interfaceContactClosurePattern U w I x
  let g (x : F.Label w) : ℝ := restrictedInterfaceLabelShareSum F t w keep I x
  let Fiber (P : α) := {x : F.Label w // pattern x = P}
  let e : (Σ P, Fiber P) ≃ F.Label w :=
    { toFun := fun z => z.2.1
      invFun := fun x => ⟨pattern x, ⟨x, rfl⟩⟩
      left_inv := by
        rintro ⟨P, ⟨x, hx⟩⟩
        subst P
        rfl
      right_inv := by intro x; rfl }
  have hEnergy := interfaceContactVariation F U.normC U.normc U.threshold hC hc ht₀
    hNorm t ht w keep
    (fun _ => True) I I
  have hSummableTerm : Summable (restrictedContactTerm F t w keep I) :=
    hEnergy.2.2.2.2.2.1
  have hSummableG : Summable g := by
    refine hSummableTerm.congr ?_
    intro x
    exact (restrictedInterfaceLabelShareSum_eq_term F t w keep I x).symm
  have hSummableFiber (P : α) : Summable (fun x : Fiber P => g x.1) := by
    exact hSummableG.subtype _
  let f : (Σ P, Fiber P) → ℝ := fun z => g z.2.1
  have hSummableSigma : Summable f := by
    exact (Equiv.summable_iff e).2 hSummableG
  have hSigma := hSummableSigma.tsum_sigma
  have hReindex : (∑' z : (Σ P, Fiber P), f z) = ∑' x, g x := e.tsum_eq g
  calc
    restrictedContactEnergy F t w keep I = ∑' x, g x := by
      apply tsum_congr
      intro x
      exact (restrictedInterfaceLabelShareSum_eq_term F t w keep I x).symm
    _ = ∑' z : (Σ P, Fiber P), f z := hReindex.symm
    _ = ∑' P, ∑' x : Fiber P, g x.1 := hSigma
    _ = ∑' P : α, interfacePatternPotential U t w keep I P := by
      apply tsum_congr
      intro P
      rfl

/-- Sharing each touching label's weight equally among its contact faces and regrouping by the
tiling closure pattern preserves the full contact energy (the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]).
The pattern is the set of reference faces whose projected lozenges meet the label projection. -/
theorem interfaceContactSharingIdentity {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (t : ℝ) (ht : U.threshold ≤ t) (w : Option U.family.Sector)
    (I : Finset (U.family.Plaquette w)) :
    restrictedContactEnergy U.family t w (fun _ => True) I =
      ∑' P : Finset {p // p ∈ I},
        interfacePatternPotential U t w (fun _ => True) I P := by
  exact interfaceContactSharingIdentity_restricted U t ht w (fun _ => True) I

end TiltedIsing.Impl.Interface

end
