-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualValidityInjection
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasLocalWeights

/-! # Validity of transported actual configurations -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- A valid actual configuration has a transported configuration with the same
pattern and multiplicities, preserving connectedness and object weights. -/
theorem interfaceMarkedGas_actualConfig_valid_transport :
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
          (∀ o, o ∈ g'.support ↔ ∃ a, f a = o) ∧
          (∀ o, g' (f o) = g o.1) ∧
          (interfaceMarkedGasData U hn N β t).Valid g' ∧
          (interfaceMarkedGasData U hn M β t).weight g =
            (interfaceMarkedGasData U hn N β t).weight g' ∧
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
  have hv : (interfaceMarkedGasData U hn N β t).Valid d.1 := by
    have pre (o : (interfaceMarkedGasData U hn N β t).Obj) (ho : o ∈ d.1.support) :
        ∃ a : A, f a = o := d.2 ho
    have comp_pre (C : InterfaceGasComp N) (hC : Sum.inl C ∈ d.1.support) :
        ∃ (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support),
          interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hp = C := by
      obtain ⟨⟨o, ho⟩, he⟩ := pre _ hC
      cases o with
      | inl B => exact ⟨B, ho, Sum.inl.inj ((hcomp B ho).symm.trans he)⟩
      | inr m =>
        cases m with | mk x p =>
        cases p with
        | inl p =>
          obtain ⟨b, hb⟩ := href ⟨x, p⟩ ho
          rw [hb] at he
          cases he
        | inr p =>
          obtain ⟨b, hb, _⟩ := hreq ⟨x, p⟩ ho
          rw [hb] at he
          cases he
    refine ⟨?_, ?_, ?_⟩
    · intro C
      by_cases hC : Sum.inl C ∈ d.1.support
      · obtain ⟨B, hB, rfl⟩ := comp_pre C hC
        have h : d.1 (f ⟨Sum.inl B, hB⟩) = g (Sum.inl B) :=
          supportedConfigEquiv_apply A _ e c ⟨Sum.inl B, hB⟩
        rw [hcomp B hB] at h
        exact h.symm ▸ hg.1 B
      · have hz : d.1 (Sum.inl C) = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hC
        simp [hz]
    · intro C D hC hD hCD
      obtain ⟨B, hB, rfl⟩ := comp_pre C (Finsupp.mem_support_iff.mpr hC)
      obtain ⟨E, hE, rfl⟩ := comp_pre D (Finsupp.mem_support_iff.mpr hD)
      apply interfaceMarkedGas_actualComponentTransport_valid_compat U hn M N β t g hg B E hB hE ?_ hp
      intro h
      subst E
      exact hCD rfl
    · rintro ⟨x, m⟩ hm C hC
      cases m with
      | inl m => exact (Finset.notMem_empty C hC).elim
      | inr m =>
        obtain ⟨⟨o, ho⟩, he⟩ := pre _ (Finsupp.mem_support_iff.mpr hm)
        cases o with
        | inl B =>
          rw [hcomp B ho] at he
          cases he
        | inr a =>
          cases a with | mk y p =>
          cases p with
          | inl p =>
            obtain ⟨b, hb⟩ := href ⟨y, p⟩ ho
            rw [hb] at he
            cases he
          | inr p =>
            obtain ⟨b, hb, hr⟩ := hreq ⟨y, p⟩ ho
            rw [hb] at he
            have eqb : b = ⟨x, m⟩ := by
              cases b with | mk z q =>
              have hh := Sum.inr.inj he
              obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp hh
              have hh' : q = m := Sum.inr.inj (eq_of_heq hh)
              cases hh'
              rfl
            subst b
            change C ∈ m.1 at hC
            obtain ⟨X, hX, hEq⟩ := hr C hC
            apply Finsupp.mem_support_iff.mp
            have hx : f ⟨Sum.inl X, hX⟩ ∈ d.1.support :=
              (supportedConfigEquiv_mem_support A B e c ⟨Sum.inl X, hX⟩).mpr hX
            rw [hcomp X hX, ← hEq] at hx
            exact hx
  refine ⟨f, d.1, hf, ?_, ?_, hv, ?_, hfoot, hw, ?_, ?_, ?_⟩
  · intro o
    constructor
    · exact fun ho => d.2 ho
    · rintro ⟨a, rfl⟩
      exact (supportedConfigEquiv_mem_support A B e c a).mpr a.2
  · intro o
    exact supportedConfigEquiv_apply A B e c o
  · apply GasData.weight_supportedConfigEquiv _ _ A B e c
    · exact iff_of_true hg hv
    · exact hw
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

/-- A valid actual configuration transports to a valid configuration with an
    equivalence of their supported objects, preserving multiplicities, footprints,
    object weights, the configuration weight, pattern, and group connectivity. -/
theorem interfaceMarkedGas_actualConfig_supportEquiv_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ (g' : (interfaceMarkedGasData U hn N β t).Config)
          (e : {o : (interfaceMarkedGasData U hn M β t).Obj // o ∈ g.support} ≃
            {o : (interfaceMarkedGasData U hn N β t).Obj // o ∈ g'.support}),
          (interfaceMarkedGasData U hn N β t).Valid g' ∧
          (∀ o, g' (e o).1 = g o.1) ∧
          (∀ o, (interfaceMarkedGasData U hn M β t).foot o.1 =
            (interfaceMarkedGasData U hn N β t).foot (e o).1) ∧
          (∀ o l, (interfaceMarkedGasData U hn M β t).objWeight o.1 l =
            (interfaceMarkedGasData U hn N β t).objWeight (e o).1 l) ∧
          (interfaceMarkedGasData U hn M β t).weight g =
            (interfaceMarkedGasData U hn N β t).weight g' ∧
          (interfaceMarkedGasData U hn N β t).pattern g' =
            (interfaceMarkedGasData U hn M β t).pattern g ∧
          (IsGroup (interfaceMarkedGasData U hn M β t).ov g →
            IsGroup (interfaceMarkedGasData U hn N β t).ov g') := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualConfig_valid_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨f, g', hf, hrange, hm, hv, hwgt, hfoot, hw, hpat, hgroup, _⟩ :=
    hβ₀ U β hβ hn M N t g hg hp hs
  let F : {o : (interfaceMarkedGasData U hn M β t).Obj // o ∈ g.support} →
      {o : (interfaceMarkedGasData U hn N β t).Obj // o ∈ g'.support} :=
    fun a => ⟨f a, (hrange _).mpr ⟨a, rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      exact hf (congrArg Subtype.val h)
    · intro b
      obtain ⟨a, ha⟩ := (hrange b.1).mp b.2
      exact ⟨a, Subtype.ext ha⟩
  exact ⟨g', Equiv.ofBijective F hF, hv, hm, hfoot, hw, hwgt, hpat, hgroup⟩

end
end TiltedIsing.Impl.Interface
