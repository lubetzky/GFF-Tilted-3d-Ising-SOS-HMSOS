-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualConfigTransport

/-! # Transport of supported actual gas objects -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

private theorem sigmaInl_injective {α : Type*} {A B : α → Type*} :
    Function.Injective (fun a : Σ x, A x => (⟨a.1, Sum.inl a.2⟩ : Σ x, A x ⊕ B x)) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  have : a = b := Sum.inl.inj (eq_of_heq h)
  cases this
  rfl

private theorem sigmaInr_injective {α : Type*} {A B : α → Type*} :
    Function.Injective (fun a : Σ x, B x => (⟨a.1, Sum.inr a.2⟩ : Σ x, A x ⊕ B x)) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  have : a = b := Sum.inr.inj (eq_of_heq h)
  cases this
  rfl

private theorem sigmaInl_ne_inr {α : Type*} {A B : α → Type*}
    (a : Σ x, A x) (b : Σ x, B x) :
    (⟨a.1, Sum.inl a.2⟩ : Σ x, A x ⊕ B x) ≠ ⟨b.1, Sum.inr b.2⟩ := by
  intro h
  obtain ⟨hab, h⟩ := Sigma.mk.inj_iff.mp h
  cases a with | mk x a =>
  cases b with | mk y b =>
  dsimp at hab
  subst y
  dsimp at h
  have h' : (Sum.inl a : A x ⊕ B x) = Sum.inr b := eq_of_heq h
  cases h'

/-- The components and both kinds of marks of one valid actual configuration
admit a simultaneous injection preserving all footprints and weights. -/
theorem interfaceMarkedGas_actualObjects_validity_injection :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ f : {o : (interfaceMarkedGasData U hn M β t).Obj // o ∈ g.support} →
            (interfaceMarkedGasData U hn N β t).Obj,
          Function.Injective f ∧
          (∀ o, (interfaceMarkedGasData U hn M β t).foot o.1 =
            (interfaceMarkedGasData U hn N β t).foot (f o)) ∧
          (∀ o l, (interfaceMarkedGasData U hn M β t).objWeight o.1 l =
            (interfaceMarkedGasData U hn N β t).objWeight (f o) l) ∧
          (∀ a b, (interfaceMarkedGasData U hn M β t).ov a.1 b.1 ↔
            (interfaceMarkedGasData U hn N β t).ov (f a) (f b)) ∧
          (∀ B hB, f ⟨Sum.inl B, hB⟩ = Sum.inl
            (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch)) ∧
          (∀ (a : Σ x : InterfaceContactLabelOf U hn M, InterfaceGasRefMark U hn M x)
            (ha : Sum.inr ⟨a.1, Sum.inl a.2⟩ ∈ g.support),
            ∃ b : Σ x : InterfaceContactLabelOf U hn N, InterfaceGasRefMark U hn N x,
              f ⟨Sum.inr ⟨a.1, Sum.inl a.2⟩, ha⟩ = Sum.inr ⟨b.1, Sum.inl b.2⟩) ∧
          ∀ (a : Σ x : InterfaceContactLabelOf U hn M, InterfaceGasIntMark U hn M β x)
            (ha : Sum.inr ⟨a.1, Sum.inr a.2⟩ ∈ g.support),
            ∃ b : Σ x : InterfaceContactLabelOf U hn N, InterfaceGasIntMark U hn N β x,
              f ⟨Sum.inr ⟨a.1, Sum.inr a.2⟩, ha⟩ = Sum.inr ⟨b.1, Sum.inr b.2⟩ ∧
              ∀ C ∈ b.2.1, ∃ B hB, C =
                interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch := by
  obtain ⟨β₁, hβ₁⟩ := interfaceMarkedGas_localComponentTransport_footprint
  obtain ⟨β₂, hβ₂⟩ := interfaceMarkedGas_actualInteraction_supported_transport
  refine ⟨max β₁ β₂, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hpatch hsys
  obtain ⟨k, hk, hkf, hkw, hkr⟩ := hβ₂ U β (le_trans (le_max_right _ _) hβ) hn M N t g hg hpatch hsys
  let e := fun B : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g} =>
    interfaceMarkedGas_localComponentTransport U hn M N β t B.1 (B.2.trans hpatch)
  have he (B : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g}) := hβ₁ U β (le_trans (le_max_left _ _) hβ) hn M N t B.1 (B.2.trans hpatch) hsys
  have hw (B : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g}) l := interfaceMarkedGas_localComponentTransport_objWeight U hn M N β t B.1 (B.2.trans hpatch) l
  obtain ⟨f, hf, _, hff, hfw⟩ := interfaceMarkedGas_actualReference_labeled_injection U hn M N β t g hpatch
  let F : {o : (interfaceMarkedGasData U hn M β t).Obj // o ∈ g.support} →
      (interfaceMarkedGasData U hn N β t).Obj := fun o =>
    match o with
    | ⟨Sum.inl B, hB⟩ => Sum.inl (e ⟨B, (interfaceMarkedGasData U hn M β t).foot_subset_pattern g (Sum.inl B) hB⟩)
    | ⟨Sum.inr ⟨x, Sum.inl p⟩, hp⟩ => Sum.inr ⟨(f ⟨⟨x, p⟩, hp⟩).1, Sum.inl (f ⟨⟨x, p⟩, hp⟩).2⟩
    | ⟨Sum.inr ⟨x, Sum.inr p⟩, hp⟩ => Sum.inr ⟨(k ⟨⟨x, p⟩, hp⟩).1, Sum.inr (k ⟨⟨x, p⟩, hp⟩).2⟩
  have hfoot : ∀ o, (interfaceMarkedGasData U hn M β t).foot o.1 =
      (interfaceMarkedGasData U hn N β t).foot (F o) := by
    rintro ⟨o, ho⟩
    cases o with
    | inl B => simpa [F, GasData.foot, interfaceMarkedGasData] using he ⟨B, (interfaceMarkedGasData U hn M β t).foot_subset_pattern g (Sum.inl B) ho⟩
    | inr m => cases m with | mk x p => cases p with
      | inl p => exact hff ⟨⟨x, p⟩, ho⟩
      | inr p => exact hkf ⟨⟨x, p⟩, ho⟩
  refine ⟨F, ?_, hfoot, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have h : (e ⟨a, (interfaceMarkedGasData U hn M β t).foot_subset_pattern g (Sum.inl a) ha⟩) =
            (e ⟨b, (interfaceMarkedGasData U hn M β t).foot_subset_pattern g (Sum.inl b) hb⟩) := by
          exact Sum.inl.inj hab
        have h' := interfaceMarkedGas_localComponentTransport_injective U hn M N β t a b _ _ h
        exact Subtype.ext (congrArg Sum.inl h')
      | inr b => cases b with | mk x p => cases p <;> simp [F] at hab
    | inr a =>
      cases a with | mk x p =>
      cases p with
      | inl p =>
        cases b with
        | inl b => simp [F] at hab
        | inr b =>
          cases b with | mk y q =>
          cases q with
          | inl q =>
            have h := sigmaInl_injective (Sum.inr.inj hab)
            have h' := hf h
            cases h'
            rfl
          | inr q => exact False.elim (sigmaInl_ne_inr _ _ (Sum.inr.inj hab))
      | inr p =>
        cases b with
        | inl b => simp [F] at hab
        | inr b =>
          cases b with | mk y q =>
          cases q with
          | inl q => exact False.elim (sigmaInl_ne_inr _ _ (Sum.inr.inj hab.symm))
          | inr q =>
            have h := sigmaInr_injective (Sum.inr.inj hab)
            have h' := hk h
            cases h'
            rfl
  · rintro ⟨o, ho⟩ l
    cases o with
    | inl B => exact hw ⟨B, (interfaceMarkedGasData U hn M β t).foot_subset_pattern g (Sum.inl B) ho⟩ l
    | inr m => cases m with | mk x p => cases p with
      | inl p => exact hfw ⟨⟨x, p⟩, ho⟩ l
      | inr p => exact hkw ⟨⟨x, p⟩, ho⟩ l

  · intro a b
    simp only [GasData.ov, ← hfoot a, ← hfoot b]

  · intro B hB
    change Sum.inl (interfaceMarkedGas_localComponentTransport U hn M N β t B _) = _
    rw [interfaceMarkedGas_actualComponentTransport_eq_local U hn M N β t g B hB hpatch]
  · intro a ha
    exact ⟨f ⟨a, ha⟩, rfl⟩
  · intro a ha
    refine ⟨k ⟨a, ha⟩, rfl, ?_⟩
    intro C hC
    obtain ⟨B, hB, hp, hEq⟩ := hkr ⟨a, ha⟩ C hC
    exact ⟨B, hB, hEq.trans (interfaceMarkedGas_actualComponentTransport_eq_local U hn M N β t g B hB hpatch hp).symm⟩

/-- A valid actual configuration has a transported configuration with the same
pattern and multiplicities, preserving connectedness and object weights. -/
theorem interfaceMarkedGas_actualConfig_required_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ (f : {o : (interfaceMarkedGasData U hn M β t).Obj // o ∈ g.support} →
            (interfaceMarkedGasData U hn N β t).Obj)
          (g' : (interfaceMarkedGasData U hn N β t).Config),
          Function.Injective f ∧
          (∀ o, g' (f o) = g o.1) ∧
          (∀ o, (interfaceMarkedGasData U hn M β t).foot o.1 =
            (interfaceMarkedGasData U hn N β t).foot (f o)) ∧
          (∀ o l, (interfaceMarkedGasData U hn M β t).objWeight o.1 l =
            (interfaceMarkedGasData U hn N β t).objWeight (f o) l) ∧
          (interfaceMarkedGasData U hn N β t).pattern g' =
            (interfaceMarkedGasData U hn M β t).pattern g ∧
          (IsGroup (interfaceMarkedGasData U hn M β t).ov g →
            IsGroup (interfaceMarkedGasData U hn N β t).ov g') ∧
          ∀ (a : Σ x : InterfaceContactLabelOf U hn M, InterfaceGasIntMark U hn M β x)
            (ha : Sum.inr ⟨a.1, Sum.inr a.2⟩ ∈ g.support),
            ∃ b : Σ x : InterfaceContactLabelOf U hn N, InterfaceGasIntMark U hn N β x,
              f ⟨Sum.inr ⟨a.1, Sum.inr a.2⟩, ha⟩ = Sum.inr ⟨b.1, Sum.inr b.2⟩ ∧
              ∀ C ∈ b.2.1, Sum.inl C ∈ g'.support := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualObjects_validity_injection
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨f, hf, hfoot, hw, hov, hcomp, href, hreq⟩ := hβ₀ U β hβ hn M N t g hg hp hs
  let A : Set (interfaceMarkedGasData U hn M β t).Obj := {o | o ∈ g.support}
  let B : Set (interfaceMarkedGasData U hn N β t).Obj := Set.range f
  let e : A ≃ B := Equiv.ofInjective f hf
  let c : {c : (interfaceMarkedGasData U hn M β t).Config // ↑c.support ⊆ A} := ⟨g, by intro x hx; exact hx⟩
  let d := supportedConfigEquiv A B e c
  refine ⟨f, d.1, hf, ?_, hfoot, hw, ?_, ?_, ?_⟩
  · intro o
    exact supportedConfigEquiv_apply A B e c o
  · ext x
    simp only [GasData.pattern, Finset.mem_biUnion]
    constructor
    · rintro ⟨o, ho, hx⟩
      let b : B := ⟨o, d.2 ho⟩
      let a := e.symm b
      refine ⟨a.1, ?_, ?_⟩
      · apply (supportedConfigEquiv_mem_support A B e c a).mp
        simpa [a, b, d] using ho
      · rw [hfoot a]
        have heq : f a = o := congrArg Subtype.val (e.apply_symm_apply b)
        simpa [heq] using hx
    · rintro ⟨o, ho, hx⟩
      let a : A := ⟨o, ho⟩
      refine ⟨f a, ?_, (hfoot a) ▸ hx⟩
      exact (supportedConfigEquiv_mem_support A B e c a).mpr ho
  · intro hgroup
    apply isGroup_supportedConfigEquiv_forward A B e _ _ _ c hgroup
    intro a b hab
    exact (hov a b).mp hab

  · intro a ha
    obtain ⟨b, hb, hr⟩ := hreq a ha
    refine ⟨b, hb, ?_⟩
    intro C hC
    obtain ⟨X, hX, hC⟩ := hr C hC
    have hs : f ⟨Sum.inl X, hX⟩ ∈ d.1.support :=
      (supportedConfigEquiv_mem_support A B e c ⟨Sum.inl X, hX⟩).mpr hX
    change (Sum.inl C : (interfaceMarkedGasData U hn N β t).Obj) ∈ d.1.support
    rw [hcomp X hX, ← hC] at hs
    exact hs

end
end TiltedIsing.Impl.Interface
