-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedFiberLaw
public import TiltedIsing.Impl.Ising.ContourKernelDeletion

/-! # Deletion on the complete HMSOS fiber

These probability bridges sum over full marked
states before forgetting the mark. In particular they apply to the
complete periodic fiber, with no support or radius cutoff.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Deletion and a union bound for an arbitrary set of full marked types.
No finiteness assumption on the internal states is used. -/
theorem hmsosMarkedGas_exists_type_le {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (S : Set G.Carrier) :
    (lawPMF π).toOuterMeasure {F | ∃ d : S, d.1 ∈ F.1.1} ≤
      ∑' d : S, (z d.1 : ENNReal) := by
  classical
  rw [PMF.toOuterMeasure_apply]
  calc
    _ ≤ ∑' F : GasAllowedFamily (G := G) L,
        ∑' d : S, if d.1 ∈ F.1.1 then lawPMF π F else 0 := by
      apply ENNReal.tsum_le_tsum
      intro F
      by_cases h : ∃ d : S, d.1 ∈ F.1.1
      · obtain ⟨d, hd⟩ := h
        simp only [Set.indicator_apply, Set.mem_setOf_eq,
          if_pos (show ∃ e : S, e.1 ∈ F.1.1 from ⟨d, hd⟩)]
        exact (by simpa only [if_pos hd] using
          (ENNReal.le_tsum (f := fun e : S =>
            if e.1 ∈ F.1.1 then lawPMF π F else 0) d))
      · simp only [Set.indicator_apply, Set.mem_setOf_eq, if_neg h]
        exact bot_le
    _ = ∑' d : S, contourFamilyEventMass π (fun F => d.1 ∈ F.1.1) := by
      rw [ENNReal.tsum_comm]
      unfold contourFamilyEventMass
      apply tsum_congr
      intro d
      apply tsum_congr
      intro F
      split_ifs <;> rfl
    _ ≤ ∑' d : S, (z d.1 : ENNReal) := by
      apply ENNReal.tsum_le_tsum
      intro d
      rw [contourFamilyEventMass_present_eq]
      exact contourOccurrenceMass_le_activity π d.1

set_option backward.isDefEq.respectTransparency false in
/-- Summing over every full mark on a prescribed connected support gives
exactly the support activity in the source's quenched deletion argument. -/
theorem hmsosMarkedGas_support_occurrence_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (L : Set (HmsosPeriodicMarkedDefect φ))
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : PeriodicSupportConnected D) :
    (lawPMF π).toOuterMeasure
      {F | ∃ d : HmsosPeriodicMarkedDefectsOnSupport φ D, d.1 ∈ F.1.1} ≤
        periodicHmsosDefectActivity φ β D := by
  have h := hmsosMarkedGas_exists_type_le π
    {d : HmsosPeriodicMarkedDefect φ | d.support = D}
  calc
    _ ≤ ∑' d : HmsosPeriodicMarkedDefectsOnSupport φ D,
        hmsosPeriodicMarkedDefectActivity φ β d.1 := by
      change (lawPMF π).toOuterMeasure
        {F | ∃ d : HmsosPeriodicMarkedDefectsOnSupport φ D, d.1 ∈ F.1.1} ≤
          ∑' d : HmsosPeriodicMarkedDefectsOnSupport φ D,
            (hmsosPeriodicMarkedDefectActivityNNReal φ β d.1 : ENNReal) at h
      simpa only [hmsosPeriodicMarkedDefectActivityNNReal_coe] using h
    _ = _ := hmsosPeriodicMarkedDefectActivity_sum_eq_supportActivity β φ D hD

/-- The actual complete fiber event of carrying a component of support `D`.
It is defined on every atom, including wrapping components. -/
def hmsosCompleteFiberSupportEvent {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    Set (HmsosPeriodicCompleteFiberState φ) :=
  {σ | ∃ d : HmsosPeriodicMarkedDefectsOnSupport φ D,
    d.1 ∈ (hmsosPeriodicCompleteState_toMarkedFamily σ).1}

/-- Complete-fiber support occurrence is bounded by the source support
activity. The law is the normalized Boltzmann law on the full HMSOS
fiber, rather than a law chosen on histories. -/
theorem hmsosCompleteFiber_support_occurrence_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : PeriodicSupportConnected D) :
    (hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ).toOuterMeasure
      (hmsosCompleteFiberSupportEvent φ D) ≤
        periodicHmsosDefectActivity φ β D := by
  rw [← hmsosPeriodicMarkedCompleteLaw_map_eq_fiber β φ hβ,
    PMF.toOuterMeasure_map_apply]
  have hpre : (hmsosPeriodicMarkedCompleteGasEquiv φ) ⁻¹'
      hmsosCompleteFiberSupportEvent φ D =
      {F | ∃ d : HmsosPeriodicMarkedDefectsOnSupport φ D, d.1 ∈ F.1.1} := by
    ext F
    let m : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)) :=
      ⟨F.1.1, F.1.2⟩
    change (∃ d : HmsosPeriodicMarkedDefectsOnSupport φ D,
      d.1 ∈ (hmsosPeriodicCompleteState_toMarkedFamily
        (hmsosPeriodicMarkedFamily_toState m)).1) ↔
      ∃ d : HmsosPeriodicMarkedDefectsOnSupport φ D, d.1 ∈ m.1
    rw [hmsosPeriodicMarkedFamily_toState_toMarkedFamily m]
  rw [hpre]
  exact hmsosMarkedGas_support_occurrence_le φ β Set.univ
    (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ) D hD

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosMarkedGas_exists_type_le`

```lean
theorem hmsosMarkedGas_exists_type_le {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (S : Set G.Carrier) :
    (lawPMF π).toOuterMeasure {F | ∃ d : S, d.1 ∈ F.1.1} ≤
      ∑' d : S, (z d.1 : ENNReal)
```

### `hmsosMarkedGas_support_occurrence_le`

```lean
theorem hmsosMarkedGas_support_occurrence_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (L : Set (HmsosPeriodicMarkedDefect φ))
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : PeriodicSupportConnected D) :
    (lawPMF π).toOuterMeasure
      {F | ∃ d : HmsosPeriodicMarkedDefectsOnSupport φ D, d.1 ∈ F.1.1} ≤
        periodicHmsosDefectActivity φ β D
```

### `hmsosCompleteFiber_support_occurrence_le`

```lean
theorem hmsosCompleteFiber_support_occurrence_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : PeriodicSupportConnected D) :
    (hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ).toOuterMeasure
      (hmsosCompleteFiberSupportEvent φ D) ≤
        periodicHmsosDefectActivity φ β D
```

* Source objects: the displayed reference, complete fiber, support, mark,
  height pair, or probability law has its full carrier meaning.
* Quantifiers and parameter scope: the displayed binders are universal;
  each existential and its scope is written in the conclusion.
* Normalization: a displayed summability certificate or temperature
  certificate types the actual normalized law. The periodic assembly
  derives the uniform summability and radius certificates internally.
* Conditional ingredients: only the hypotheses explicitly displayed in
  the helper signature are used. The unconditional periodic and annealed
  assemblies supply their quenched and normalization ingredients.
* Conclusions: the entire displayed result, including the periodic radius
  range and the source common-root stationarity clause where present.
-/
