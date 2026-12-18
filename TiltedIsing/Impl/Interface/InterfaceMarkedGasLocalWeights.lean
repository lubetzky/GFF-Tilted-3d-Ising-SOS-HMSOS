-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasLocalReindex

/-! # Local transport of marked gas weights -/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open scoped Classical
noncomputable section

/-- A local equivalence preserving object weights and validity preserves the full
configuration weight, including the factorials for repeated marks. -/
theorem GasData.weight_supportedConfigEquiv {Face : Type} (G H : GasData Face)
    (A : Set G.Obj) (B : Set H.Obj) (e : A ≃ B)
    (c : {c : G.Config // ↑c.support ⊆ A})
    (hv : G.Valid c.1 ↔ H.Valid (supportedConfigEquiv A B e c).1)
    (hw : ∀ a : A, ∀ l, G.objWeight a.1 l = H.objWeight (e a).1 l) :
    G.weight c.1 = H.weight (supportedConfigEquiv A B e c).1 := by
  let d := supportedConfigEquiv A B e c
  have hp : c.1.prod G.objWeight = d.1.prod H.objWeight := by
    unfold Finsupp.prod
    refine Finset.prod_bij' (fun a ha => (e ⟨a, c.2 ha⟩).1)
      (fun b hb => (e.symm ⟨b, d.2 hb⟩).1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact (supportedConfigEquiv_mem_support A B e c ⟨a, c.2 ha⟩).mpr ha
    · intro b hb
      have h := (supportedConfigEquiv_mem_support A B e c (e.symm ⟨b, d.2 hb⟩)).mp
      exact h (by simpa [d] using hb)
    · intro a ha
      simp
    · intro b hb
      simp
    · intro a ha
      rw [← supportedConfigEquiv_apply A B e c ⟨a, c.2 ha⟩]
      exact hw ⟨a, c.2 ha⟩ _
  change (if G.Valid c.1 then c.1.prod G.objWeight else 0) =
    (if H.Valid d.1 then d.1.prod H.objWeight else 0)
  change G.Valid c.1 ↔ H.Valid d.1 at hv
  by_cases h : G.Valid c.1
  · simp only [h, hv.mp h, if_true, hp]
  · have h' : ¬ H.Valid d.1 := fun hd => h (hv.mpr hd)
    simp only [h, h', if_false]

/-- A footprint and weight preserving local object equivalence transports
coefficients once it also preserves validity of configurations at the pattern. -/
theorem GasData.coeff_eq_of_localObjects {Face : Type} (G H : GasData Face)
    (P : Finset Face)
    (e : {o // G.foot o ⊆ P} ≃ {o // H.foot o ⊆ P})
    (hf : ∀ o, G.foot o.1 = H.foot (e o).1)
    (hw : ∀ o l, G.objWeight o.1 l = H.objWeight (e o).1 l)
    (hv : ∀ g : G.GroupsAt P, G.Valid g.1 ↔
      H.Valid (supportedConfigEquiv _ _ e ⟨g.1, G.group_support_subset P g⟩).1) :
    G.coeff P = H.coeff P := by
  apply coeff_eq_of_groupEquiv G H P (G.groupsAtEquivOfLocalObjects H P e hf)
  intro g
  exact G.weight_supportedConfigEquiv H _ _ e ⟨g.1, G.group_support_subset P g⟩ (hv g) hw

/-- A local transport preserving the selection also transports the corresponding
part of the absolute envelope. -/
theorem GasData.selectedEnvelope_eq_of_localObjects {Face : Type} (G H : GasData Face)
    (P : Finset Face)
    (e : {o // G.foot o ⊆ P} ≃ {o // H.foot o ⊆ P})
    (hf : ∀ o, G.foot o.1 = H.foot (e o).1)
    (hw : ∀ o l, G.objWeight o.1 l = H.objWeight (e o).1 l)
    (hv : ∀ g : G.GroupsAt P, G.Valid g.1 ↔
      H.Valid (supportedConfigEquiv _ _ e ⟨g.1, G.group_support_subset P g⟩).1)
    (S : G.GroupsAt P → Prop) (T : H.GroupsAt P → Prop)
    (hs : ∀ g, S g ↔ T (G.groupsAtEquivOfLocalObjects H P e hf g)) :
    (∑' g : G.GroupsAt P, if S g then G.absWeight g.1 else 0) =
      ∑' g : H.GroupsAt P, if T g then H.absWeight g.1 else 0 := by
  apply selectedEnvelope_eq_of_groupEquiv G H P (G.groupsAtEquivOfLocalObjects H P e hf) S T
  · intro g
    exact G.weight_supportedConfigEquiv H _ _ e ⟨g.1, G.group_support_subset P g⟩ (hv g) hw
  · exact hs

end
end TiltedIsing.Impl.Interface.MarkedGas
