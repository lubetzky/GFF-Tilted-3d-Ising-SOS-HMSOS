-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualObjectInjection

/-! # Transport of actual marked gas configurations -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- A valid actual configuration has a transported configuration with the same
pattern and multiplicities, preserving connectedness and object weights. -/
theorem interfaceMarkedGas_actualConfig_transport :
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
            IsGroup (interfaceMarkedGasData U hn N β t).ov g') := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualObjects_injection
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨f, hf, hfoot, hw, hov⟩ := hβ₀ U β hβ hn M N t g hg hp hs
  let A : Set (interfaceMarkedGasData U hn M β t).Obj := {o | o ∈ g.support}
  let B : Set (interfaceMarkedGasData U hn N β t).Obj := Set.range f
  let e : A ≃ B := Equiv.ofInjective f hf
  let c : {c : (interfaceMarkedGasData U hn M β t).Config // ↑c.support ⊆ A} := ⟨g, by intro x hx; exact hx⟩
  let d := supportedConfigEquiv A B e c
  refine ⟨f, d.1, hf, ?_, hfoot, hw, ?_, ?_⟩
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

/-- Required components of transported interaction marks agree with the
configuration-based component transport. -/
theorem interfaceMarkedGas_actualInteraction_required_configTransport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ f : {a : (Σ x : InterfaceContactLabelOf U hn M, InterfaceGasIntMark U hn M β x) //
              Sum.inr ⟨a.1, Sum.inr a.2⟩ ∈ g.support} →
            (Σ x : InterfaceContactLabelOf U hn N, InterfaceGasIntMark U hn N β x),
          Function.Injective f ∧
          (∀ a, (f a).1 = interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 a.1.1) ∧
          (∀ a, (interfaceMarkedGasData U hn M β t).foot (Sum.inr ⟨a.1.1, Sum.inr a.1.2⟩) =
            (interfaceMarkedGasData U hn N β t).foot (Sum.inr ⟨(f a).1, Sum.inr (f a).2⟩)) ∧
          (∀ a l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨a.1.1, Sum.inr a.1.2⟩) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨(f a).1, Sum.inr (f a).2⟩) l) ∧
          ∀ a C, C ∈ (f a).2.1 →
            ∃ (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support),
              C = interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_labeled_required_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hpatch hsys
  obtain ⟨f, hi, hl, hf, hw, hr⟩ := hβ₀ U β hβ hn M N t g hg hpatch hsys
  refine ⟨f, hi, hl, hf, hw, ?_⟩
  intro a C hC
  obtain ⟨B, hB, hp, he⟩ := hr a C hC
  exact ⟨B, hB, he.trans (interfaceMarkedGas_actualComponentTransport_eq_local
    U hn M N β t g B hB hpatch hp).symm⟩

/-- Component transport preserves the actual expanded pattern, hence preserves
compatibility between any two supported components. -/
theorem interfaceMarkedGas_actualComponentTransport_compat
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B C : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hC : Sum.inl C ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    (interfaceMarkedGasData U hn M β t).compat B C ↔
      (interfaceMarkedGasData U hn N β t).compat
        (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch)
        (interfaceMarkedGas_actualComponentTransport U hn M N β t g C hC hpatch) := by
  change Disjoint (interfaceExpandedComponentPattern M B.1)
      (interfaceExpandedComponentPattern M C.1) ↔
    Disjoint (interfaceExpandedComponentPattern N
      (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch).1)
      (interfaceExpandedComponentPattern N
      (interfaceMarkedGas_actualComponentTransport U hn M N β t g C hC hpatch).1)
  have h₁ := interfaceMarkedGas_actualFamily_expandedPattern_transport U hn M N β t g B hB hpatch
  have h₂ := interfaceMarkedGas_actualFamily_expandedPattern_transport U hn M N β t g C hC hpatch
  change interfaceExpandedComponentPattern M B.1 = interfaceExpandedComponentPattern N
    (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch).1 at h₁
  change interfaceExpandedComponentPattern M C.1 = interfaceExpandedComponentPattern N
    (interfaceMarkedGas_actualComponentTransport U hn M N β t g C hC hpatch).1 at h₂
  rw [← h₁, ← h₂]

/-- The transported supported components of a valid configuration are pairwise
compatible. -/
theorem interfaceMarkedGas_actualComponentTransport_valid_compat
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (hg : (interfaceMarkedGasData U hn M β t).Valid g)
    (B C : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hC : Sum.inl C ∈ g.support) (hBC : B ≠ C)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    (interfaceMarkedGasData U hn N β t).compat
      (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch)
      (interfaceMarkedGas_actualComponentTransport U hn M N β t g C hC hpatch) := by
  apply (interfaceMarkedGas_actualComponentTransport_compat U hn M N β t g B C hB hC hpatch).mp
  exact hg.2.1 B C (Finsupp.mem_support_iff.mp hB) (Finsupp.mem_support_iff.mp hC) hBC

end
end TiltedIsing.Impl.Interface
