-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateBase
public import TiltedIsing.Impl.Interface.ProjectionQuotientArea
public import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncoding
import Mathlib.Tactic

/-! # Translation invariance of quotient bonds and Ising energy -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

theorem interfaceTranslate_quotientSpin
    {n Θ₁ Θ₂ : ℕ+} (σ τ : PeriodicTorusSurface n Θ₁ Θ₂)
    (v : Cube) (hτ : τ.1 = physicalInterfaceCubeTranslate v σ.1) (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :
    interfaceQuotientSpin
      τ (q + QuotientAddGroup.mk v) =
        interfaceQuotientSpin σ q := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [← QuotientAddGroup.mk_add, interfaceQuotientSpin_mk, interfaceQuotientSpin_mk]
  simp [hτ, physicalInterfaceCubeTranslate, sub_add_cancel]

theorem interfaceTranslate_quotientBondFaces
    {n Θ₁ Θ₂ : ℕ+} (σ τ : PeriodicTorusSurface n Θ₁ Θ₂) (v : Cube) (hτ : τ.1 = physicalInterfaceCubeTranslate v σ.1) :
    interfaceQuotientBondFaces τ =
      (fun b : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3 =>
        (b.1 + QuotientAddGroup.mk v, b.2)) ''
        interfaceQuotientBondFaces σ := by
  let qv : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) :=
    QuotientAddGroup.mk v
  let f : (PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) →
      (PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :=
    fun b => (b.1 + qv, b.2)
  ext b
  rcases b with ⟨q, i⟩
  change (interfaceQuotientSpin τ q ≠
      interfaceQuotientSpin τ
        (q + interfaceQuotientSteps i)) ↔
    ∃ b ∈ interfaceQuotientBondFaces σ, f b = (q, i)
  constructor
  · intro hb
    refine ⟨(q - qv, i), ?_, ?_⟩
    · change interfaceQuotientSpin σ (q - qv) ≠
        interfaceQuotientSpin σ ((q - qv) + interfaceQuotientSteps i)
      have hq : q = (q - qv) + qv := by simp
      have hqi : q + interfaceQuotientSteps i =
          ((q - qv) + interfaceQuotientSteps i) + qv := by abel
      have hs₁ : interfaceQuotientSpin
          τ q =
          interfaceQuotientSpin σ (q-qv) := by
        calc
          _ = interfaceQuotientSpin
              τ
                ((q-qv) + qv) := congrArg _ hq
          _ = _ := interfaceTranslate_quotientSpin σ τ v hτ (q-qv)
      have hs₂ : interfaceQuotientSpin
          τ
            (q + interfaceQuotientSteps i) =
          interfaceQuotientSpin σ
            ((q-qv) + interfaceQuotientSteps i) := by
        calc
          _ = interfaceQuotientSpin
              τ
                (((q-qv) + interfaceQuotientSteps i) + qv) := congrArg _ hqi
          _ = _ := interfaceTranslate_quotientSpin σ τ v hτ
            ((q-qv)+interfaceQuotientSteps i)
      rw [hs₁, hs₂] at hb
      exact hb
    · apply Prod.ext
      · change (q - qv) + qv = q
        simp [qv]
      · rfl
  · rintro ⟨b, hb, himage⟩
    rcases b with ⟨q₀, i₀⟩
    have hq : q₀ + qv = q := congrArg Prod.fst himage
    have hi : i₀ = i := congrArg Prod.snd himage
    rw [← hq, ← hi]
    change interfaceQuotientSpin τ
        (q₀ + qv) ≠
      interfaceQuotientSpin τ
        (q₀ + qv + interfaceQuotientSteps i₀)
    have hs₁ := interfaceTranslate_quotientSpin σ τ v hτ q₀
    have hstep : q₀ + qv + interfaceQuotientSteps i₀ =
        (q₀ + interfaceQuotientSteps i₀) + qv := by abel
    have hs₂ := interfaceTranslate_quotientSpin σ τ v hτ
      (q₀ + interfaceQuotientSteps i₀)
    rw [hs₁, hstep, hs₂]
    exact hb

theorem interfaceTranslate_isingEnergy
    {n Θ₁ Θ₂ : ℕ+} (σ τ : PeriodicTorusSurface n Θ₁ Θ₂) (v : Cube) (hτ : τ.1 = physicalInterfaceCubeTranslate v σ.1) :
    TiltedIsing.isingEnergy n τ.1 =
      TiltedIsing.isingEnergy n σ.1 := by
  have hσ := interfaceQuotientBondFaces_finite_area σ
  have hτarea := interfaceQuotientBondFaces_finite_area τ
  have hinj : Function.Injective
      (fun b : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3 =>
        (b.1 + QuotientAddGroup.mk v, b.2)) := by
    intro b c h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hq : b.1 + QuotientAddGroup.mk v = c.1 + QuotientAddGroup.mk v := h₁
    exact Prod.ext (add_right_cancel hq) h₂
  calc
    TiltedIsing.isingEnergy n τ.1 =
        (interfaceQuotientBondFaces
          τ).ncard := by
            exact hτarea.2.symm
    _ = (interfaceQuotientBondFaces σ).ncard := by
          rw [interfaceTranslate_quotientBondFaces σ τ v hτ]
          exact Set.ncard_image_of_injective _ hinj
    _ = TiltedIsing.isingEnergy n σ.1 := by
          exact hσ.2


/-- Translation preserves the energy of any configuration in the tilted sector. -/
theorem interfaceTranslate_isingEnergy_of_mem {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N) (v : Cube) :
    TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslate v σ) =
      TiltedIsing.isingEnergy n σ := by
  let S : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨σ, ⟨N, hσ⟩⟩
  let T : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨physicalInterfaceCubeTranslate v σ, interfaceCubeTranslate_mem_tiltedConfigs hσ v⟩
  exact interfaceTranslate_isingEnergy S T v rfl

/-- Translation preserves each lower-stage defect excess. -/
theorem historyDefectExcess_translate {n Θ₁ Θ₂ : ℕ+}
    {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ0) (d : HistoryDefect h) :
    historyDefectExcess (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h)
      (historyDefectTr (hφ0' := hφ0') u hφ h d) = historyDefectExcess h d := by
  cases d with
  | inl a =>
    obtain ⟨N, hN, _⟩ := a.1.periodicBubbleFree
    have he := interfaceTranslate_isingEnergy_of_mem hN u
    have href := interfaceTranslate_isingEnergy φ φ' u hφ
    change (TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslate u a.1.configuration) : ℝ) -
      TiltedIsing.isingEnergy n φ'.1 =
      (TiltedIsing.isingEnergy n a.1.configuration : ℝ) - TiltedIsing.isingEnergy n φ.1
    exact congrArg₂ (fun x y : ℕ => (x : ℝ) - (y : ℝ)) he href
  | inr a =>
    obtain ⟨N, hN, _⟩ := a.1.periodicBubbleFree
    obtain ⟨M, hM⟩ := h.intermediatePeriodic
    have he := interfaceTranslate_isingEnergy_of_mem hN u
    have href := interfaceTranslate_isingEnergy_of_mem hM u
    change (TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslate u a.1.configuration) : ℝ) -
      TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslate u h.intermediate) =
      (TiltedIsing.isingEnergy n a.1.configuration : ℝ) - TiltedIsing.isingEnergy n h.intermediate
    exact congrArg₂ (fun x y : ℕ => (x : ℝ) - (y : ℝ)) he href

/-- Translation preserves the sum of defect excesses in a lower overlap component. -/
theorem historyComponentExcess_translate {n Θ₁ Θ₂ : ℕ+}
    {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ0)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    historyComponentExcess (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h)
      ((historyOverlapIso (hφ0' := hφ0') u hφ h).connectedComponentEquiv C) =
        historyComponentExcess h C := by
  unfold historyComponentExcess
  symm
  apply Fintype.sum_equiv (historyDefectTr (hφ0' := hφ0') u hφ h)
  intro d
  have hm : historyDefectTr (hφ0' := hφ0') u hφ h d ∈
      ((historyOverlapIso (hφ0' := hφ0') u hφ h).connectedComponentEquiv C).supp ↔
      d ∈ C.supp :=
    mem_supp_iso_iff (historyOverlapIso (hφ0' := hφ0') u hφ h) C d
  by_cases hd : d ∈ C.supp
  · rw [if_pos hd, if_pos (hm.mpr hd)]
    exact (historyDefectExcess_translate u hφ h d).symm
  · rw [if_neg hd, if_neg (fun hd' => hd (hm.mp hd'))]

/-- Translation preserves the excess assigned to each base object. -/
theorem interfaceBaseObjectExcess_translate {n Θ₁ Θ₂ : ℕ+}
    {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0)
    (d : InterfaceBaseObject X.lower X.verticalDefects) :
    interfaceBaseObjectExcess (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
      (interfaceBaseObjectTr (hφ0' := hφ0') u hφ X d) =
        interfaceBaseObjectExcess X.lower X.verticalDefects d := by
  cases d with
  | inl C =>
    exact historyComponentExcess_translate u hφ X.lower C
  | inr d =>
    obtain ⟨N, hN, _⟩ := d.1.periodicBubbleFree
    obtain ⟨M, hM⟩ := X.lower.finalPeriodic
    have he := interfaceTranslate_isingEnergy_of_mem hN u
    have href := interfaceTranslate_isingEnergy_of_mem hM u
    change (TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslate u d.1.configuration) : ℝ) -
      TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslate u X.lower.finalSurface) =
      (TiltedIsing.isingEnergy n d.1.configuration : ℝ) -
        TiltedIsing.isingEnergy n X.lower.finalSurface
    exact congrArg₂ (fun x y : ℕ => (x : ℝ) - (y : ℝ)) he href

/-- Translation preserves the total excess of each base overlap component. -/
theorem interfaceBaseComponentExcess_translate {n Θ₁ Θ₂ : ℕ+}
    {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (interfaceBaseFootprintComponents (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
      ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C)).2 =
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2 := by
  change (∑ d : InterfaceBaseObject _ _, if d ∈ _ then interfaceBaseObjectExcess _ _ d else 0) =
    ∑ d : InterfaceBaseObject X.lower X.verticalDefects,
      if d ∈ C.supp then interfaceBaseObjectExcess X.lower X.verticalDefects d else 0
  symm
  apply Fintype.sum_equiv (interfaceBaseObjectTr (hφ0' := hφ0') u hφ X)
  intro d
  have hm : interfaceBaseObjectTr (hφ0' := hφ0') u hφ X d ∈
      ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C).supp ↔
      d ∈ C.supp := mem_supp_iso_iff (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X) C d
  by_cases hd : d ∈ C.supp
  · rw [if_pos hd, if_pos (hm.mpr hd)]
    exact (interfaceBaseObjectExcess_translate u hφ X d).symm
  · rw [if_neg hd, if_neg (fun hd' => hd (hm.mp hd'))]

/-- The allocated energy of a proposed group is invariant under translation. -/
theorem interfaceProposedGroupEnergy_translate {n Θ₁ Θ₂ : ℕ+}
    {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0) :
    interfaceProposedGroupEnergy (interfaceAtomTr (hφ0' := hφ0') u hφ G) =
      interfaceProposedGroupEnergy G :=
  interfaceBaseComponentExcess_translate u hφ G.history G.component

end
end TiltedIsing.Impl.Interface
