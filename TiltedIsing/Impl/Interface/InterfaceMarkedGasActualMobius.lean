-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualContact

/-! # Transport of actual interaction-mark Möbius weights -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The Möbius weight of an actual mark is preserved by component transport. -/
theorem interfaceMarkedGas_actualMobius_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (m : (interfaceMarkedGasData U hn M β t).Mk x)
    (hm : Sum.inr ⟨x, m⟩ ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (V : Finset (InterfaceGasComp M)) (hV : ∀ B ∈ V, Sum.inl B ∈ g.support) :
    let f : ↥V → InterfaceGasComp N := fun B =>
      interfaceMarkedGas_actualComponentTransport U hn M N β t g B.1 (hV B.1 B.2) hpatch
    interfaceCompMobius U hn M x V =
      interfaceCompMobius U hn N
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)
        (V.attach.image f) := by
  dsimp only
  by_cases hv : V.Nonempty
  · obtain ⟨B₀, hB₀⟩ := hv
    let f : InterfaceGasComp M → InterfaceGasComp N := fun B =>
      if h : B ∈ V then interfaceMarkedGas_actualComponentTransport U hn M N β t g B (hV B h) hpatch
      else interfaceMarkedGas_actualComponentTransport U hn M N β t g B₀ (hV B₀ hB₀) hpatch
    have hf (B : InterfaceGasComp M) (hB : B ∈ V) : f B =
        interfaceMarkedGas_actualComponentTransport U hn M N β t g B (hV B hB) hpatch := by
      simp [f, hB]
    have hinj : Set.InjOn f ↑V := by
      intro B hB C hC he
      rw [hf B hB, hf C hC] at he
      exact interfaceMarkedGas_actualComponentTransport_injective U hn M N β t g g B C
        (hV B hB) (hV C hC) hpatch hpatch he
    have himage : V.attach.image (fun B => interfaceMarkedGas_actualComponentTransport U hn M N β t g B.1 (hV B.1 B.2) hpatch) = V.image f := by
      ext C
      simp only [Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨B, rfl⟩
        exact ⟨B.1, B.2, hf B.1 B.2⟩
      · rintro ⟨B, hB, rfl⟩
        exact ⟨⟨B, hB⟩, (hf B hB).symm⟩
    rw [himage]
    unfold interfaceCompMobius interfacePerturbedMobiusCoefficient
    rw [Finset.powerset_image, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro T hT
      have hsub : T ⊆ V := Finset.mem_powerset.mp hT
      have ht (B) (hB : B ∈ T) : Sum.inl B ∈ g.support := hV B (hsub hB)
      have hTi : T.attach.image (fun B => interfaceMarkedGas_actualComponentTransport U hn M N β t g B.1 (ht B.1 B.2) hpatch) = T.image f := by
        ext C
        simp only [Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨B, rfl⟩
          exact ⟨B.1, B.2, hf B.1 (hsub B.2)⟩
        · rintro ⟨B, hB, rfl⟩
          exact ⟨⟨B, hB⟩, (hf B (hsub hB)).symm⟩
      have hc := interfaceMarkedGas_actualContact_transport U hn M N β t g x m hm hpatch T ht
      dsimp only at hc
      rw [hTi] at hc
      rw [Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn (hinj.mono hsub), ← hc]
    · exact Finset.image_injOn_powerset_of_injOn hinj
  · have hVempty : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
    subst V
    have hc := interfaceMarkedGas_actualContact_transport U hn M N β t g x m hm hpatch ∅ (by simp)
    simpa [interfaceCompMobius, interfacePerturbedMobiusCoefficient] using hc

/-- An actual interaction mark has a transported mark with the same object weight. -/
theorem interfaceMarkedGas_actualInteraction_objWeight_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x)
        (hm : Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ w : InterfaceGasIntMark U hn N β
          (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
          (∀ C, C ∈ w.1 ↔ ∃ B ∈ v.1, ∃ hB : Sum.inl B ∈ g.support,
            C = interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch) ∧
          ∀ l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v⟩) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr w⟩) l := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_mark_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg x v hm hpatch hsys
  obtain ⟨w, hw⟩ := hβ₀ U β hβ hn M N t g hg x v hm hpatch hsys
  have hV : ∀ B ∈ v.1, Sum.inl B ∈ g.support := by
    intro B hB
    apply Finsupp.mem_support_iff.mpr
    exact hg.2.2 ⟨x, Sum.inr v⟩ (Finsupp.mem_support_iff.mp hm) B hB
  have hset : w.1 = v.1.attach.image (fun B =>
      interfaceMarkedGas_actualComponentTransport U hn M N β t g B.1 (hV B.1 B.2) hpatch) := by
    ext C
    rw [hw C]
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨B, hB, hBg, rfl⟩
      exact ⟨⟨B, hB⟩, rfl⟩
    · rintro ⟨B, hBC⟩
      exact ⟨B.1, B.2, hV B.1 B.2, hBC.symm⟩
  refine ⟨w, hw, ?_⟩
  intro l
  have hmob := interfaceMarkedGas_actualMobius_transport U hn M N β t g x (Sum.inr v) hm hpatch v.1 hV
  dsimp only at hmob
  rw [← hset] at hmob
  simp only [MarkedGas.GasData.objWeight, interfaceMarkedGasData]
  rw [interfaceMarkedGas_actualLabel_activity_transport U hn M N t x, hmob]

end
end TiltedIsing.Impl.Interface
