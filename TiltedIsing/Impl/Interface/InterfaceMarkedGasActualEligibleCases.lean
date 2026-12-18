-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualEligibleObjects

/-! # Eligible mark case preservation for the actual interface objects -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- The actual eligible equivalence preserves reference and interaction mark cases,
using the same component equivalence for required-component membership. -/
theorem interfaceMarkedGas_actualPattern_eligibleMarksCasesEquiv :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hp : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ ec : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
        ∃ e : InterfaceGasEligibleMark U hn M β ((interfaceMarkedGasData U hn M β t).pattern g) ≃
          InterfaceGasEligibleMark U hn N β ((interfaceMarkedGasData U hn M β t).pattern g),
          (∀ B C, (interfaceMarkedGasData U hn M β t).compat B.1 C.1 ↔
            (interfaceMarkedGasData U hn N β t).compat (ec B).1 (ec C).1) ∧
          (∀ B, interfaceWitnessEnlargement U β M B.1.1 =
            interfaceWitnessEnlargement U β N (ec B).1.1) ∧
          (∀ B l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inl B.1) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inl (ec B).1) l) ∧
          (∀ (x : {x : InterfaceContactLabelOf U hn M // interfaceMarkFaces U hn M x ⊆
              (interfaceMarkedGasData U hn M β t).pattern g})
            (v : {v : InterfaceGasIntMark U hn M β x.1 // ∀ B ∈ v.1,
              interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g}) B,
            ∃ w, (e ⟨x, Sum.inr v⟩).2 = Sum.inr w ∧
              (B.1 ∈ v.1.1 ↔ (ec B).1 ∈ w.1.1)) ∧
          (∀ (x : {x : InterfaceContactLabelOf U hn M // interfaceMarkFaces U hn M x ⊆
              (interfaceMarkedGasData U hn M β t).pattern g})
            (p : InterfaceGasRefMark U hn M x.1),
            ∃ q, (e ⟨x, Sum.inl p⟩).2 = Sum.inl q) ∧
          (∀ a, (interfaceMarkedGasData U hn M β t).foot (interfaceGasEligibleMarkObj U hn M β t a) =
              (interfaceMarkedGasData U hn N β t).foot (interfaceGasEligibleMarkObj U hn N β t (e a))) ∧
          (∀ a l, (interfaceMarkedGasData U hn M β t).objWeight (interfaceGasEligibleMarkObj U hn M β t a) l =
            (interfaceMarkedGasData U hn N β t).objWeight (interfaceGasEligibleMarkObj U hn N β t (e a)) l) ∧
          (∀ a b, (interfaceMarkedGasData U hn M β t).ov
              (interfaceGasEligibleMarkObj U hn M β t a) (interfaceGasEligibleMarkObj U hn M β t b) ↔
            (interfaceMarkedGasData U hn N β t).ov
              (interfaceGasEligibleMarkObj U hn N β t (e a)) (interfaceGasEligibleMarkObj U hn N β t (e b))) ∧
          (∀ c : InterfaceGasEligibleMark U hn M β ((interfaceMarkedGasData U hn M β t).pattern g) →₀ ℕ,
            IsGroup (fun a b => (interfaceMarkedGasData U hn M β t).ov
              (interfaceGasEligibleMarkObj U hn M β t a) (interfaceGasEligibleMarkObj U hn M β t b)) c ↔
            IsGroup (fun a b => (interfaceMarkedGasData U hn N β t).ov
              (interfaceGasEligibleMarkObj U hn N β t a) (interfaceGasEligibleMarkObj U hn N β t b))
              ((Finsupp.domCongr e) c)) ∧
          (∀ a : ({B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
                (interfaceMarkedGasData U hn M β t).pattern g} ⊕
              InterfaceGasEligibleMark U hn M β ((interfaceMarkedGasData U hn M β t).pattern g)),
            (interfaceMarkedGasData U hn M β t).foot
              (a.elim (fun B => Sum.inl B.1) (interfaceGasEligibleMarkObj U hn M β t)) =
            (interfaceMarkedGasData U hn N β t).foot
              (((ec.sumCongr e) a).elim (fun B => Sum.inl B.1) (interfaceGasEligibleMarkObj U hn N β t))) ∧
          ∀ c : ({B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
                (interfaceMarkedGasData U hn M β t).pattern g} ⊕
              InterfaceGasEligibleMark U hn M β ((interfaceMarkedGasData U hn M β t).pattern g)) →₀ ℕ,
            IsGroup (fun a b => (interfaceMarkedGasData U hn M β t).ov
              (a.elim (fun B => Sum.inl B.1) (interfaceGasEligibleMarkObj U hn M β t))
              (b.elim (fun B => Sum.inl B.1) (interfaceGasEligibleMarkObj U hn M β t))) c ↔
            IsGroup (fun a b => (interfaceMarkedGasData U hn N β t).ov
              (a.elim (fun B => Sum.inl B.1) (interfaceGasEligibleMarkObj U hn N β t))
              (b.elim (fun B => Sum.inl B.1) (interfaceGasEligibleMarkObj U hn N β t)))
              ((Finsupp.domCongr (ec.sumCongr e)) c) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualPattern_weightedMarkEquivs
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨e₀, he₀, hfoot₀⟩ := interfaceMarkedGas_actualPattern_eligibleLabelEquiv U hn M N β t g hp
  let L := interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2
  have he₁ (x) : (e₀ x).1 = L x.1 := he₀ x
  have hsub (x : InterfaceContactLabelOf U hn M) :
      interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g ↔
      interfaceMarkFaces U hn N (L x) ⊆ (interfaceMarkedGasData U hn M β t).pattern g := by
    constructor
    · intro hx
      simpa only [← he₁ ⟨x, hx⟩] using (e₀ ⟨x, hx⟩).2
    · intro hx
      let y := e₀.symm ⟨L x, hx⟩
      have hy : y.1 = x := L.injective (by simpa only [← he₁ y] using congrArg Subtype.val (e₀.apply_symm_apply ⟨L x, hx⟩))
      simpa only [← hy] using y.2
  let e := L.subtypeEquiv (p := fun x => interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g)
    (q := fun y => interfaceMarkFaces U hn N y ⊆ (interfaceMarkedGasData U hn M β t).pattern g) hsub
  have he (x) : (e x).1 = L x.1 := rfl
  have hfoot (x) : interfaceMarkFaces U hn M x.1 = interfaceMarkFaces U hn N (e x).1 := by
    simpa only [he, ← he₁ x] using hfoot₀ x
  obtain ⟨ec, hcc, hcf, hcw, hcg, hm⟩ := hβ₀ U β hβ hn M N t g hg hp hs
  let R := fun (x : {x : InterfaceContactLabelOf U hn M // interfaceMarkFaces U hn M x ⊆
      (interfaceMarkedGasData U hn M β t).pattern g}) => Classical.choose (hm x.1 x.2)
  let F := fun (x : {x : InterfaceContactLabelOf U hn M // interfaceMarkFaces U hn M x ⊆
      (interfaceMarkedGasData U hn M β t).pattern g}) => Classical.choose (Classical.choose_spec (hm x.1 x.2))
  have hw := fun (x : {x : InterfaceContactLabelOf U hn M // interfaceMarkFaces U hn M x ⊆
      (interfaceMarkedGasData U hn M β t).pattern g}) => Classical.choose_spec (Classical.choose_spec (hm x.1 x.2))
  let fibre : ∀ x : {x : InterfaceContactLabelOf U hn M // interfaceMarkFaces U hn M x ⊆
      (interfaceMarkedGasData U hn M β t).pattern g},
      (InterfaceGasRefMark U hn M x.1 ⊕ {v : InterfaceGasIntMark U hn M β x.1 // ∀ B ∈ v.1,
        interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g}) ≃
      (InterfaceGasRefMark U hn N (e x).1 ⊕ {v : InterfaceGasIntMark U hn N β (e x).1 // ∀ B ∈ v.1,
        interfaceWitnessEnlargement U β N B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g}) := by
    intro x
    exact (R x).sumCongr (F x)
  let E : InterfaceGasEligibleMark U hn M β ((interfaceMarkedGasData U hn M β t).pattern g) ≃
      InterfaceGasEligibleMark U hn N β ((interfaceMarkedGasData U hn M β t).pattern g) :=
    Equiv.sigmaCongr e fibre
  refine ⟨ec, E, hcc, hcf, hcw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x v B
    exact ⟨F x v, rfl, (hw x).2.1 v B⟩
  · intro x p
    exact ⟨R x p, rfl⟩
  · intro ⟨x, a⟩
    change interfaceMarkFaces U hn M x.1 = interfaceMarkFaces U hn N (e x).1
    exact hfoot x
  · intro ⟨x, a⟩ l
    cases a with
    | inl p =>
      exact (hw x).1 p l
    | inr v =>
      exact (hw x).2.2 v l
  · intro ⟨x, a⟩ ⟨y, b⟩
    change (¬ Disjoint (interfaceMarkFaces U hn M x.1) (interfaceMarkFaces U hn M y.1)) ↔
      (¬ Disjoint (interfaceMarkFaces U hn N (e x).1) (interfaceMarkFaces U hn N (e y).1))
    rw [hfoot x, hfoot y]
  · intro c
    apply isGroup_domCongr
    intro ⟨x, a⟩ ⟨y, b⟩
    change (¬ Disjoint (interfaceMarkFaces U hn M x.1) (interfaceMarkFaces U hn M y.1)) ↔
      (¬ Disjoint (interfaceMarkFaces U hn N (e x).1) (interfaceMarkFaces U hn N (e y).1))
    rw [hfoot x, hfoot y]

  · intro a
    cases a with
    | inl B => exact hcf B
    | inr B =>
      rcases B with ⟨x, b⟩
      exact hfoot x
  · intro c
    apply isGroup_domCongr
    intro a b
    cases a with
    | inl A =>
      cases b with
      | inl B =>
        change (¬ Disjoint (interfaceWitnessEnlargement U β M A.1.1)
          (interfaceWitnessEnlargement U β M B.1.1)) ↔
          (¬ Disjoint (interfaceWitnessEnlargement U β N (ec A).1.1)
            (interfaceWitnessEnlargement U β N (ec B).1.1))
        rw [← hcf A, ← hcf B]
      | inr B =>
        rcases B with ⟨x, b⟩
        change (¬ Disjoint (interfaceWitnessEnlargement U β M A.1.1)
          (interfaceMarkFaces U hn M x.1)) ↔
          (¬ Disjoint (interfaceWitnessEnlargement U β N (ec A).1.1)
            (interfaceMarkFaces U hn N (e x).1))
        rw [← hcf A, ← hfoot x]
    | inr A =>
      rcases A with ⟨x, a⟩
      cases b with
      | inl B =>
        change (¬ Disjoint (interfaceMarkFaces U hn M x.1)
          (interfaceWitnessEnlargement U β M B.1.1)) ↔
          (¬ Disjoint (interfaceMarkFaces U hn N (e x).1)
            (interfaceWitnessEnlargement U β N (ec B).1.1))
        rw [← hfoot x, ← hcf B]
      | inr B =>
        rcases B with ⟨y, b⟩
        change (¬ Disjoint (interfaceMarkFaces U hn M x.1)
          (interfaceMarkFaces U hn M y.1)) ↔
          (¬ Disjoint (interfaceMarkFaces U hn N (e x).1)
            (interfaceMarkFaces U hn N (e y).1))
        rw [← hfoot x, ← hfoot y]

end
end TiltedIsing.Impl.Interface
