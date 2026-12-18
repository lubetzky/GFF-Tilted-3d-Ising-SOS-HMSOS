-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualLabeledConfigs

/-! # Simultaneous transport of supported reference marks -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- All reference marks in a configuration inject across the common patch,
preserving their physical labels, footprints and multiplicity weights. -/
theorem interfaceMarkedGas_actualReference_labeled_injection
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    ∃ f : {a : (Σ x : InterfaceContactLabelOf U hn M, InterfaceGasRefMark U hn M x) //
          Sum.inr ⟨a.1, Sum.inl a.2⟩ ∈ g.support} →
        (Σ x : InterfaceContactLabelOf U hn N, InterfaceGasRefMark U hn N x),
      Function.Injective f ∧
      (∀ a, (f a).1 = interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 a.1.1) ∧
      (∀ a, (interfaceMarkedGasData U hn M β t).foot (Sum.inr ⟨a.1.1, Sum.inl a.1.2⟩) =
        (interfaceMarkedGasData U hn N β t).foot (Sum.inr ⟨(f a).1, Sum.inl (f a).2⟩)) ∧
      ∀ a l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨a.1.1, Sum.inl a.1.2⟩) l =
        (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨(f a).1, Sum.inl (f a).2⟩) l := by
  let e := interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2
  let Occ (x : InterfaceContactLabelOf U hn M) :=
    ∃ p : InterfaceGasRefMark U hn M x, Sum.inr ⟨x, Sum.inl p⟩ ∈ g.support
  have hex (x : InterfaceContactLabelOf U hn M) (hx : Occ x) :
      ∃ e' : InterfaceGasRefMark U hn M x ≃ InterfaceGasRefMark U hn N (e x),
        ∀ p l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inl p⟩) l =
          (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inl (e' p)⟩) l := by
    obtain ⟨p, hp⟩ := hx
    exact interfaceMarkedGas_actualRefMarkEquiv_of_config U hn M N β t g x (Sum.inl p) hp hpatch
  let E := fun x (hx : Occ x) => Classical.choose (hex x hx)
  have hE := fun x (hx : Occ x) => Classical.choose_spec (hex x hx)
  let f := fun a : {a : (Σ x : InterfaceContactLabelOf U hn M, InterfaceGasRefMark U hn M x) //
      Sum.inr ⟨a.1, Sum.inl a.2⟩ ∈ g.support} =>
    (⟨e a.1.1, E a.1.1 ⟨a.1.2, a.2⟩ a.1.2⟩ : Σ x : InterfaceContactLabelOf U hn N, InterfaceGasRefMark U hn N x)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hx : a.1.1 = b.1.1 := e.injective (congrArg Sigma.fst hab)
    rcases a with ⟨⟨x, p⟩, ha⟩
    rcases b with ⟨⟨y, q⟩, hb⟩
    dsimp at hx
    subst y
    have hp : E x ⟨p, ha⟩ p = E x ⟨q, hb⟩ q := by simpa [f] using hab
    have hpq : p = q := (E x ⟨p, ha⟩).injective hp
    cases hpq
    rfl
  · intro a
    rfl
  · intro a
    simpa only [f, GasData.foot, interfaceMarkedGasData] using
      (interfaceMarkedGas_actualMarkFaces_eq_of_config U hn M N β t g a.1.1
        (Sum.inl a.1.2) a.2 hpatch).symm
  · intro a l
    exact hE a.1.1 ⟨a.1.2, a.2⟩ a.1.2 l

/-- Reference and interaction marks occurring together transport at once;
their mutual overlap relations and individual weights are preserved. -/
theorem interfaceMarkedGas_actualMarks_overlap_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ (f : {a : (Σ x : InterfaceContactLabelOf U hn M, InterfaceGasRefMark U hn M x) //
                Sum.inr ⟨a.1, Sum.inl a.2⟩ ∈ g.support} →
              (Σ x : InterfaceContactLabelOf U hn N, InterfaceGasRefMark U hn N x))
          (k : {a : (Σ x : InterfaceContactLabelOf U hn M, InterfaceGasIntMark U hn M β x) //
                Sum.inr ⟨a.1, Sum.inr a.2⟩ ∈ g.support} →
              (Σ x : InterfaceContactLabelOf U hn N, InterfaceGasIntMark U hn N β x)),
          Function.Injective f ∧ Function.Injective k ∧
          (∀ a l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨a.1.1, Sum.inl a.1.2⟩) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨(f a).1, Sum.inl (f a).2⟩) l) ∧
          (∀ a l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨a.1.1, Sum.inr a.1.2⟩) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨(k a).1, Sum.inr (k a).2⟩) l) ∧
          ∀ a b, (interfaceMarkedGasData U hn M β t).ov (Sum.inr ⟨a.1.1, Sum.inl a.1.2⟩)
              (Sum.inr ⟨b.1.1, Sum.inr b.1.2⟩) ↔
            (interfaceMarkedGasData U hn N β t).ov (Sum.inr ⟨(f a).1, Sum.inl (f a).2⟩)
              (Sum.inr ⟨(k b).1, Sum.inr (k b).2⟩) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_labeled_injection
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hpatch hsys
  obtain ⟨f, hfi, hfl, hff, hfw⟩ :=
    interfaceMarkedGas_actualReference_labeled_injection U hn M N β t g hpatch
  obtain ⟨k, hki, hkl, hkr, hkf, hkw⟩ := hβ₀ U β hβ hn M N t g hg hpatch hsys
  refine ⟨f, k, hfi, hki, hfw, hkw, ?_⟩
  intro a b
  simp only [GasData.ov, ← hff a, ← hkf b]

end
end TiltedIsing.Impl.Interface
