-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualEligibleObjects
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasLocalReindex

/-! # The carrier of eligible marked gas objects -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- Forgetting eligibility evidence does not identify distinct eligible marks. -/
theorem interfaceGasEligibleMarkObj_injective
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    Function.Injective (interfaceGasEligibleMarkObj U hn M β t (P := P)) := by
  rintro ⟨⟨x, hx⟩, a⟩ ⟨⟨y, hy⟩, b⟩ h
  have h := Sum.inr.inj h
  obtain ⟨hxy, hab⟩ := Sigma.mk.inj_iff.mp h
  dsimp at hxy
  subst y
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hab' : a = b := Sum.inl.inj (eq_of_heq hab)
      subst b
      rfl
    | inr b =>
      have hab' : (Sum.inl a : InterfaceGasRefMark U hn M x ⊕ InterfaceGasIntMark U hn M β x) = Sum.inr b.1 := eq_of_heq hab
      cases hab'
  | inr a =>
    cases b with
    | inl b =>
      have hab' : (Sum.inr a.1 : InterfaceGasRefMark U hn M x ⊕ InterfaceGasIntMark U hn M β x) = Sum.inl b := eq_of_heq hab
      cases hab'
    | inr b =>
      have hab' : a.1 = b.1 := Sum.inr.inj (eq_of_heq hab)
      have : a = b := Subtype.ext hab'
      subst b
      rfl

/-- Embed eligible components and marks into the actual gas carrier. -/
def interfaceGasEligibleObj {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    ({B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ P} ⊕
      InterfaceGasEligibleMark U hn M β P) → (interfaceMarkedGasData U hn M β t).Obj :=
  Sum.elim (fun B => Sum.inl B.1) (interfaceGasEligibleMarkObj U hn M β t)

/-- The eligible-object embedding is injective. -/
theorem interfaceGasEligibleObj_injective {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    Function.Injective (interfaceGasEligibleObj U hn M β t P) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    | inr b => cases h
  | inr a =>
    cases b with
    | inl b => cases h
    | inr b => exact congrArg Sum.inr (interfaceGasEligibleMarkObj_injective U hn M β t P h)

/-- Every object in a valid configuration lies in the eligible carrier of its
actual pattern. -/
theorem interfaceMarkedGas_supportedObj_isEligible {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (hg : (interfaceMarkedGasData U hn M β t).Valid g)
    (o : (interfaceMarkedGasData U hn M β t).Obj) (ho : o ∈ g.support) :
    ∃ a, interfaceGasEligibleObj U hn M β t ((interfaceMarkedGasData U hn M β t).pattern g) a = o := by
  cases o with
  | inl B =>
    exact ⟨Sum.inl ⟨B, (interfaceMarkedGasData U hn M β t).foot_subset_pattern g (Sum.inl B) ho⟩, rfl⟩
  | inr m =>
    rcases m with ⟨x, m⟩
    obtain ⟨a, ha⟩ := interfaceMarkedGas_supportedMark_isEligible U hn M β t g hg x m ho
    exact ⟨Sum.inr a, ha⟩

/-- A valid actual configuration is represented uniquely on its eligible
carrier, with the same multiplicity at each embedded object. -/
theorem interfaceMarkedGas_actualConfig_eligibleRepresentation
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (hg : (interfaceMarkedGasData U hn M β t).Valid g) :
    ∃! c : ({B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
        (interfaceMarkedGasData U hn M β t).pattern g} ⊕
        InterfaceGasEligibleMark U hn M β ((interfaceMarkedGasData U hn M β t).pattern g)) →₀ ℕ,
      ∀ a, c a = g (interfaceGasEligibleObj U hn M β t
        ((interfaceMarkedGasData U hn M β t).pattern g) a) := by
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  let f := interfaceGasEligibleObj U hn M β t P
  let A : Set ({B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ P} ⊕
    InterfaceGasEligibleMark U hn M β P) := Set.univ
  let B := Set.range f
  let F : A → B := fun a => ⟨f a.1, ⟨a.1, rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      exact Subtype.ext (interfaceGasEligibleObj_injective U hn M β t P (congrArg Subtype.val h))
    · rintro ⟨o, a, rfl⟩
      exact ⟨⟨a, Set.mem_univ a⟩, rfl⟩
  let e : A ≃ B := Equiv.ofBijective F hF
  let d : {c : (interfaceMarkedGasData U hn M β t).Config // ↑c.support ⊆ B} :=
    ⟨g, by
      intro o ho
      obtain ⟨a, ha⟩ := interfaceMarkedGas_supportedObj_isEligible U hn M β t g hg o ho
      exact ⟨a, ha⟩⟩
  let c := (supportedConfigEquiv A B e).symm d
  refine ⟨c.1, ?_, ?_⟩
  · intro a
    have h := supportedConfigEquiv_apply A B e c (⟨a, Set.mem_univ a⟩ : A)
    have hback : supportedConfigEquiv A B e c = d := (supportedConfigEquiv A B e).apply_symm_apply d
    rw [hback] at h
    exact h.symm
  · intro c' hc
    ext a
    rw [hc a]
    have h := supportedConfigEquiv_apply A B e c (⟨a, Set.mem_univ a⟩ : A)
    have hback : supportedConfigEquiv A B e c = d := (supportedConfigEquiv A B e).apply_symm_apply d
    rw [hback] at h
    exact h

end
end TiltedIsing.Impl.Interface
