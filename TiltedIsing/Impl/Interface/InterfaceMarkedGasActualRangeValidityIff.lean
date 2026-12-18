-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualEligibleCarrier
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualEligibleCases

/-! # Component multiplicities under eligible-range transport -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- The actual eligible-range equivalence transports validity for every valid
configuration supported in the eligible range of the chosen pattern. -/
theorem interfaceMarkedGas_actualPattern_range_validity_iff :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hp : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        let P := (interfaceMarkedGasData U hn M β t).pattern g
        let A := Set.range (interfaceGasEligibleObj U hn M β t P)
        let B := Set.range (interfaceGasEligibleObj U hn N β t P)
        ∃ e : A ≃ B,
          (∀ a, (interfaceMarkedGasData U hn M β t).foot a.1 =
            (interfaceMarkedGasData U hn N β t).foot (e a).1) ∧
          (∀ a l, (interfaceMarkedGasData U hn M β t).objWeight a.1 l =
            (interfaceMarkedGasData U hn N β t).objWeight (e a).1 l) ∧
          (∀ (c : {c : (interfaceMarkedGasData U hn M β t).Config // ↑c.support ⊆ A}),
            IsGroup (interfaceMarkedGasData U hn M β t).ov c.1 ↔
              IsGroup (interfaceMarkedGasData U hn N β t).ov (supportedConfigEquiv A B e c).1) ∧
          ∀ (c : {c : (interfaceMarkedGasData U hn M β t).Config // ↑c.support ⊆ A}),
          (interfaceMarkedGasData U hn M β t).Valid c.1 ↔
          (interfaceMarkedGasData U hn N β t).Valid (supportedConfigEquiv A B e c).1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualPattern_eligibleMarksCasesEquiv
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨ec, em, hc, hf, hw, hr, href, hmf, hmw, hov, hmg, hallf, hallg⟩ :=
    hβ₀ U β hβ hn M N t g hg hp hs
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  let f := interfaceGasEligibleObj U hn M β t P
  let k := interfaceGasEligibleObj U hn N β t P
  let A := Set.range f
  let B := Set.range k
  let ef := Equiv.ofInjective f (interfaceGasEligibleObj_injective U hn M β t P)
  let ek := Equiv.ofInjective k (interfaceGasEligibleObj_injective U hn N β t P)
  let e := ef.symm.trans ((ec.sumCongr em).trans ek)
  have he (a) : (e (ef a)).1 = k ((ec.sumCongr em) a) := by simp [e, ef, ek]
  have hfoot (x) : (interfaceMarkedGasData U hn M β t).foot (f x) =
      (interfaceMarkedGasData U hn N β t).foot (k ((ec.sumCongr em) x)) := hallf x
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := ef.surjective a
    change (interfaceMarkedGasData U hn M β t).foot (f x) = _
    rw [he]
    exact hallf x
  · intro a l
    obtain ⟨x, rfl⟩ := ef.surjective a
    rw [he]
    cases x with
    | inl x => exact hw x l
    | inr x => exact hmw x l
  · intro c
    apply isGroup_supportedConfigEquiv
    intro a b
    change (¬ Disjoint ((interfaceMarkedGasData U hn M β t).foot a.1)
      ((interfaceMarkedGasData U hn M β t).foot b.1)) ↔
      (¬ Disjoint ((interfaceMarkedGasData U hn N β t).foot (e a).1)
        ((interfaceMarkedGasData U hn N β t).foot (e b).1))
    obtain ⟨x, rfl⟩ := ef.surjective a
    obtain ⟨y, rfl⟩ := ef.surjective b
    change (¬ Disjoint ((interfaceMarkedGasData U hn M β t).foot (f x))
      ((interfaceMarkedGasData U hn M β t).foot (f y))) ↔ _
    rw [he, he, ← hfoot x, ← hfoot y]
  · intro c
    constructor
    · intro hcvalid
      let d := supportedConfigEquiv A B e c
      have pre (C : InterfaceGasComp N) (hC : Sum.inl C ∈ d.1.support) :
          ∃ x, (ec x).1 = C ∧ Sum.inl x.1 ∈ c.1.support := by
        let b : B := ⟨Sum.inl C, d.2 hC⟩
        obtain ⟨a, ha⟩ := ef.surjective (e.symm b)
        have hval : k ((ec.sumCongr em) a) = Sum.inl C := by
          rw [← he, ha]
          exact congrArg Subtype.val (e.apply_symm_apply b)
        have hmem : f a ∈ c.1.support := by
          apply (supportedConfigEquiv_mem_support A B e c (ef a)).mp
          have hh : (e (ef a)).1 = Sum.inl C := (he a).trans hval
          rw [hh]
          exact hC
        cases a with
        | inl x => exact ⟨x, Sum.inl.inj hval, hmem⟩
        | inr x =>
          change interfaceGasEligibleMarkObj U hn N β t (em x) = Sum.inl C at hval
          cases hval
      have hmult : ∀ C : InterfaceGasComp N, d.1 (Sum.inl C) ≤ 1 := by
        intro C
        by_cases hC : Sum.inl C ∈ d.1.support
        · let b : B := ⟨Sum.inl C, d.2 hC⟩
          obtain ⟨a, ha⟩ := ef.surjective (e.symm b)
          have hval : k ((ec.sumCongr em) a) = Sum.inl C := by
            rw [← he, ha]
            exact congrArg Subtype.val (e.apply_symm_apply b)
          cases a with
          | inl x =>
            have h := supportedConfigEquiv_apply A B e c (ef (Sum.inl x))
            rw [he] at h
            change d.1 (k ((ec.sumCongr em) (Sum.inl x))) = c.1 (f (Sum.inl x)) at h
            rw [hval] at h
            change d.1 (Sum.inl C) = c.1 (Sum.inl x.1) at h
            rw [h]
            exact hcvalid.1 x.1
          | inr x =>
            change interfaceGasEligibleMarkObj U hn N β t (em x) = Sum.inl C at hval
            cases hval
        · have hz : d.1 (Sum.inl C) = 0 := by
            by_contra h
            exact hC (Finsupp.mem_support_iff.mpr h)
          simp [hz]
      have hcompat : ∀ C D : InterfaceGasComp N, d.1 (Sum.inl C) ≠ 0 →
          d.1 (Sum.inl D) ≠ 0 → C ≠ D → (interfaceMarkedGasData U hn N β t).compat C D := by
        intro C D hC hD hCD
        obtain ⟨x, rfl, hx⟩ := pre C (Finsupp.mem_support_iff.mpr hC)
        obtain ⟨y, rfl, hy⟩ := pre D (Finsupp.mem_support_iff.mpr hD)
        apply (hc x y).mp
        apply hcvalid.2.1 x.1 y.1 (Finsupp.mem_support_iff.mp hx) (Finsupp.mem_support_iff.mp hy)
        intro h
        apply hCD
        have : x = y := Subtype.ext h
        subst y
        rfl
      refine ⟨hmult, hcompat, ?_⟩
      rintro ⟨y, m⟩ hm C hC
      cases m with
      | inl p => exact (Finset.notMem_empty C hC).elim
      | inr w =>
        change InterfaceGasComp N at C
        change C ∈ w.1 at hC
        have hsupport : Sum.inr ⟨y, Sum.inr w⟩ ∈ d.1.support := Finsupp.mem_support_iff.mpr hm
        let b : B := ⟨Sum.inr ⟨y, Sum.inr w⟩, d.2 hsupport⟩
        obtain ⟨a, ha⟩ := ef.surjective (e.symm b)
        have hval : k ((ec.sumCongr em) a) = Sum.inr ⟨y, Sum.inr w⟩ := by
          rw [← he, ha]
          exact congrArg Subtype.val (e.apply_symm_apply b)
        have hmem : f a ∈ c.1.support := by
          apply (supportedConfigEquiv_mem_support A B e c (ef a)).mp
          rw [he, hval]
          exact hsupport
        cases a with
        | inl x => cases hval
        | inr a =>
          rcases a with ⟨x, p⟩
          cases p with
          | inl p =>
            obtain ⟨q, hq⟩ := href x p
            change interfaceGasEligibleMarkObj U hn N β t (em ⟨x, Sum.inl p⟩) = _ at hval
            simp only [interfaceGasEligibleMarkObj, hq] at hval
            cases hval
          | inr v =>
            let D : {D : InterfaceGasComp N // interfaceWitnessEnlargement U β N D.1 ⊆ P} :=
              ⟨C, by
                have ht := d.2 hsupport
                obtain ⟨aa, haa⟩ := ht
                cases aa with
                | inl aa => cases haa
                | inr aa =>
                  rcases aa with ⟨yy, pp⟩
                  cases pp with
                  | inl pp => cases haa
                  | inr pp =>
                    change interfaceGasEligibleMarkObj U hn N β t ⟨yy, Sum.inr pp⟩ = _ at haa
                    simp only [interfaceGasEligibleMarkObj] at haa
                    have hh := Sum.inr.inj haa
                    obtain ⟨hy, hh⟩ := Sigma.mk.inj_iff.mp hh
                    subst y
                    have hh : Sum.inr pp.1 = Sum.inr w := eq_of_heq hh
                    have heq := Sum.inr.inj hh
                    apply pp.2 C
                    simpa only [heq] using hC⟩
            let X := ec.symm D
            obtain ⟨z, hz, hinc⟩ := hr x v X
            change interfaceGasEligibleMarkObj U hn N β t (em ⟨x, Sum.inr v⟩) = _ at hval
            simp only [interfaceGasEligibleMarkObj, hz] at hval
            have hh := Sum.inr.inj hval
            obtain ⟨hy, hh⟩ := Sigma.mk.inj_iff.mp hh
            subst y
            have hh : Sum.inr z.1 = Sum.inr w := eq_of_heq hh
            have hw := Sum.inr.inj hh
            have hX : X.1 ∈ v.1.1 := (hinc).mpr (by simpa only [hw, X, ec.apply_symm_apply] using hC)
            have hsX : Sum.inl X.1 ∈ c.1.support := Finsupp.mem_support_iff.mpr (hcvalid.2.2 ⟨x.1, Sum.inr v.1⟩ (Finsupp.mem_support_iff.mp hmem) X.1 hX)
            have ht := (supportedConfigEquiv_mem_support A B e c (ef (Sum.inl X))).mpr hsX
            rw [he] at ht
            change Sum.inl (ec X).1 ∈ d.1.support at ht
            apply Finsupp.mem_support_iff.mp
            change Sum.inl C ∈ d.1.support
            simpa only [X, ec.apply_symm_apply, D] using ht
    · intro hd
      have transport (C : InterfaceGasComp M) (hC : c.1 (Sum.inl C) ≠ 0) :
          ∃ x : {C : InterfaceGasComp M // interfaceWitnessEnlargement U β M C.1 ⊆ P},
            x.1 = C ∧ (supportedConfigEquiv A B e c).1 (Sum.inl (ec x).1) = c.1 (Sum.inl C) := by
        have hsC := c.2 (Finsupp.mem_support_iff.mpr hC)
        obtain ⟨a, ha⟩ := hsC
        cases a with
        | inl x =>
          have hx : x.1 = C := Sum.inl.inj ha
          refine ⟨x, hx, ?_⟩
          have h := supportedConfigEquiv_apply A B e c (ef (Sum.inl x))
          rw [he] at h
          change (supportedConfigEquiv A B e c).1 (Sum.inl (ec x).1) = c.1 (Sum.inl x.1) at h
          simpa only [hx] using h
        | inr x => cases ha
      refine ⟨?_, ?_, ?_⟩
      · intro C
        by_cases hC : c.1 (Sum.inl C) = 0
        · simp [hC]
        · obtain ⟨x, hx, hval⟩ := transport C hC
          rw [← hval]
          exact hd.1 (ec x).1
      · intro C D hC hD hCD
        change InterfaceGasComp M at C D
        change C ≠ D at hCD
        obtain ⟨x, hx, hval⟩ := transport C hC
        obtain ⟨y, hy, hval'⟩ := transport D hD
        have hne : (ec x).1 ≠ (ec y).1 := by
          intro h
          have hxy : x = y := ec.injective (Subtype.ext h)
          apply hCD
          simpa only [hx, hy] using congrArg Subtype.val hxy
        have hh := hd.2.1 (ec x).1 (ec y).1 (by rw [hval]; exact hC)
          (by rw [hval']; exact hD) hne
        simpa only [hx, hy] using (hc x y).mpr hh
      · rintro ⟨x, p⟩ hm C hC
        change InterfaceGasComp M at C
        cases p with
        | inl p => exact (Finset.notMem_empty C hC).elim
        | inr v =>
          change C ∈ v.1 at hC
          have hmemb : Sum.inr ⟨x, Sum.inr v⟩ ∈ c.1.support := Finsupp.mem_support_iff.mpr hm
          obtain ⟨a, ha⟩ := c.2 hmemb
          cases a with
          | inl a => cases ha
          | inr a =>
            rcases a with ⟨y, q⟩
            cases q with
            | inl q => cases ha
            | inr w =>
              change interfaceGasEligibleMarkObj U hn M β t ⟨y, Sum.inr w⟩ = _ at ha
              simp only [interfaceGasEligibleMarkObj] at ha
              have hh := Sum.inr.inj ha
              obtain ⟨hy, hh⟩ := Sigma.mk.inj_iff.mp hh
              subst x
              have hh : Sum.inr w.1 = Sum.inr v := eq_of_heq hh
              have hw := Sum.inr.inj hh
              let X : {C : InterfaceGasComp M // interfaceWitnessEnlargement U β M C.1 ⊆ P} :=
                ⟨C, w.2 C (by simpa only [hw] using hC)⟩
              obtain ⟨z, hz, hinc⟩ := hr y w X
              have ht := supportedConfigEquiv_apply A B e c (ef (Sum.inr ⟨y, Sum.inr w⟩))
              rw [he] at ht
              change (supportedConfigEquiv A B e c).1
                (interfaceGasEligibleMarkObj U hn N β t (em ⟨y, Sum.inr w⟩)) = _ at ht
              simp only [interfaceGasEligibleMarkObj, hz, hw] at ht
              change (supportedConfigEquiv A B e c).1
                (Sum.inr ⟨(em ⟨y, Sum.inr w⟩).1.1, Sum.inr z.1⟩) =
                c.1 (Sum.inr ⟨y.1, Sum.inr w.1⟩) at ht
              rw [hw] at ht
              have hm' : (supportedConfigEquiv A B e c).1 (Sum.inr ⟨(em ⟨y, Sum.inr w⟩).1.1, Sum.inr z.1⟩) ≠ 0 := by
                rw [ht]; exact hm
              have hinc' : (ec X).1 ∈ z.1.1 := hinc.mp (by simpa only [hw] using hC)
              have hneed := hd.2.2 ⟨(em ⟨y, Sum.inr w⟩).1.1, Sum.inr z.1⟩ hm' (ec X).1 hinc'
              have hv := supportedConfigEquiv_apply A B e c (ef (Sum.inl X))
              rw [he] at hv
              change (supportedConfigEquiv A B e c).1 (Sum.inl (ec X).1) = c.1 (Sum.inl C) at hv
              rwa [hv] at hneed

end
end TiltedIsing.Impl.Interface
