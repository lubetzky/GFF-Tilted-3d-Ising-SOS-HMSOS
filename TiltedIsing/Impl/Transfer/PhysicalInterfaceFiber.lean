-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceTranslations
public import TiltedIsing.Impl.Interface.FirstFiberBudgetPressure

/-! # Unbounded third-stage interface fibers
the proof of Proposition 6.19 [`prop:physical-interface-law`]. The slab witness is existential and is not counted.
The embedding below retains every spin and the frozen no-bubble condition.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

/-- All bubble-free interfaces above a fixed SOS graph, with no height cutoff
(the proof of Proposition 6.19 [`prop:physical-interface-law`]). The parameter `M` restricts the reference only. -/
abbrev UnboundedInterfaceSosFiber {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (S : SosCylinderHeight n Θ₁ Θ₂ M) :=
  {I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ // tetris 2 I.1 = sosSpin S.1}

/-- Forgetting the slab cutoff maps the actual fiber into the quotient fiber. -/
def unboundedInterfaceSosEmbedding {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (S : SosCylinderHeight n Θ₁ Θ₂ M) : UnboundedInterfaceSosFiber S →
      QuotientOneStepFiber (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceFirstFiberReferenceHeight M S) := by
  intro I
  let K := I.1.2.choose
  have hK := I.1.2.choose_spec.1
  have hNB := I.1.2.choose_spec.2
  have hcharge (x : Square) : charge (column I.1.1 x) =
      (interfaceFirstFiberReferenceHeight M S).1 x := by
    rw [interfaceFirstFiberReferenceHeight_eq]
    change charge (fiber 2 I.1.1 (x.1,x.2,0)) = S.1 x
    rw [← tetris_preserves_charge 2 I.1.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K I.1.1 hK 2), I.2]
    exact charge_graphColumn (S.1 x)
  exact ⟨I.1.1, (fun p c => tiltedConfigs_quotientPhysicalPeriod
    I.1.periodicSurface p c), interfaceBubbleFree_planeNoBubble K I.1.1 hK hNB, hcharge⟩

theorem unboundedInterfaceSosEmbedding_injective {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (S : SosCylinderHeight n Θ₁ Θ₂ M) :
    Function.Injective (unboundedInterfaceSosEmbedding S) := by
  intro I J h
  have he : I.1.1 = J.1.1 := congrArg (fun q : QuotientOneStepFiber (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
    (interfaceFirstFiberReferenceHeight M S) => q.1) h
  exact Subtype.ext (Subtype.ext he)

/-- The quotient energy agrees with the actual frozen excess on the unbounded fiber.
A containing slab is used for the existing finite energy theorem, then forgotten. -/
theorem unboundedInterfaceSosEmbedding_energy {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (S : SosCylinderHeight n Θ₁ Θ₂ M) (I : UnboundedInterfaceSosFiber S) :
    (quotientFiberExcess (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (interfaceFirstFiberReferenceHeight M S) (unboundedInterfaceSosEmbedding S I) : ℝ) =
        (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
          (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) := by
  obtain ⟨K,hK,hNB⟩ := I.1.2
  have hSK : sosSpin S.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K := by
    rw [← I.2]
    exact (successive_images_periodic_without_energy n Θ₁ Θ₂ K I.1.1 hK).1.1
  let T : SosCylinderHeight n Θ₁ Θ₂ K := ⟨S.1,hSK,S.2.2⟩
  have htrunc := interfaceVerticalCutoff_of_slab n Θ₁ Θ₂ K
    I.1.1 (sosSpin S.1) hK hSK S.2.2
  have hheight : (fun z => TiltedIsing.columnHeight (sosSpin S.1) z) = S.1 := by
    funext z
    rw [← charge_column_eq_columnHeight]
    exact charge_graphColumn (S.1 z)
  rw [hheight] at htrunc
  let J : InterfaceToSosFiber n Θ₁ Θ₂ K (2*K+5) T :=
    ⟨⟨⟨I.1.1,hK⟩,hNB⟩,I.2,htrunc⟩
  have href : interfaceFirstFiberReferenceHeight K T =
      interfaceFirstFiberReferenceHeight M S := by
    apply Subtype.ext
    rw [interfaceFirstFiberReferenceHeight_eq, interfaceFirstFiberReferenceHeight_eq]
  have he := interfaceToSosFiber_quotientExcess_eq_interfaceExcess K (2*K+5) T J
  unfold interfaceToSosExcess at he
  change _ = (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
    (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) at he
  simpa only [quotientFiberExcess, quotientFiberDefectSupport,
    interfaceFirstFiberReferenceHeight_eq,
    unboundedInterfaceSosEmbedding, interfaceToSosFiber_quotientEmbedding] using he

/-- The finite-cylinder pressure estimate extends to the entire unbounded fiber,
with constants chosen before every reference and slab (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem unboundedInterfaceSosFiber_pressure :
    ∃ t₀ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (S : SosCylinderHeight n Θ₁ Θ₂ M), t₀ ≤ t →
      (∑' I : UnboundedInterfaceSosFiber S, ENNReal.ofReal (Real.exp
        (-t * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
          (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ))))) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t/64) *
          (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            (interfaceFirstFiberReferenceHeight M S) : ℝ))) := by
  obtain ⟨t₀,C,hC,hbound⟩ := quotientFiberBoltzmannENNReal_le_exp_innerArea
  refine ⟨t₀,C,hC,?_⟩
  intro t n Θ₁ Θ₂ M S ht
  have hi := ENNReal.tsum_comp_le_tsum_of_injective
    (unboundedInterfaceSosEmbedding_injective S)
    (fun q => ENNReal.ofReal (quotientFiberBoltzmannWeight t _ _ q))
  have heq : (∑' I : UnboundedInterfaceSosFiber S,
      ENNReal.ofReal (Real.exp (-t * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ))))) =
      ∑' I : UnboundedInterfaceSosFiber S,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t _ _
          (unboundedInterfaceSosEmbedding S I)) := by
    apply tsum_congr
    intro I
    unfold quotientFiberBoltzmannWeight
    rw [unboundedInterfaceSosEmbedding_energy]
  rw [heq]
  exact hi.trans (hbound t _ _ ht)

/-- In particular the actual unbounded fiber is summable as a real Boltzmann
series. This conclusion has no extra summability or energy premise. -/
theorem unboundedInterfaceSosFiber_summable :
    ∃ t₀ : ℝ, ∀ (t : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (S : SosCylinderHeight n Θ₁ Θ₂ M), t₀ ≤ t →
      Summable (fun I : UnboundedInterfaceSosFiber S => Real.exp
        (-t * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
          (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ)))) := by
  obtain ⟨t₀,C,_,hbound⟩ := unboundedInterfaceSosFiber_pressure
  refine ⟨t₀,?_⟩
  intro t n Θ₁ Θ₂ M S ht
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound t n Θ₁ Θ₂ M S ht)
  have hn : (∑' I : UnboundedInterfaceSosFiber S,
      ‖Real.exp (-t * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ)))‖ₑ) ≠ ⊤ := by
    simpa only [Real.enorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using hne
  exact ((tsum_enorm_ne_top_iff_summable_norm).mp hn).of_norm

end
end TiltedIsing.Impl.Transfer
