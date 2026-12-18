-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderMeasurable
public import TiltedIsing.Impl.Transfer.InterfaceBaseValidity

/-! # Local convergence of the joint laws gives convergence of every box-determined event

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (cf. "Conditioning preserves diagonal local convergence because `A_3(o)` is a cylinder event with probability tending to `ρ₃>0`", the proof of Lemma 6.15 [`lem:physical-reconstruction`]) and the proof of Lemma 6.7 [`lem:joint-limit`] (Scheffe's lemma for the countable window data).  The
local convergence `InterfaceJointConvergesLocally` is convergence of the mass of every single atom of
every finite-window marginal.  The window carrier `(A -> Surface) x (C -> Base)` is countable, so
Scheffe's lemma (`jointLimitTV_tendsto_of_atoms`) upgrades it to total variation convergence, and
every event determined by the configuration in a finite box of sites, however many window values it
contains, has convergent probability (`interfaceJoint_event_tendsto`).

Source as above; Lean: `interfaceJoint_event_tendsto`: for probability measures
`P n` and `mu` on the joint-limit carrier with `InterfaceJointConvergesLocally P mu` and every set
`E` such that membership in `E` depends only on the configuration restricted to a finite box `B`,
`(P n).real E -> mu.real E`.  No other premise; no constants.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open scoped Classical ENNReal

noncomputable section

/-- The masses of the atoms of a set sum to its measure. -/
theorem hasSum_measureReal_indicator {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (B : Set α)
    (hB : MeasurableSet B) :
    HasSum (fun a => B.indicator (fun a => μ.real {a}) a) (μ.real B) := by
  have h := Measure.tsum_indicator_apply_singleton μ B hB
  have hne : ∀ a, B.indicator (fun a => μ {a}) a ≠ ⊤ := by
    intro a
    by_cases ha : a ∈ B <;> simp [Set.indicator, ha, measure_ne_top]
  have hfin : ∑' a, B.indicator (fun a => μ {a}) a ≠ ⊤ := by
    rw [h]
    exact measure_ne_top μ B
  have hs := ENNReal.hasSum_toReal hfin
  have hval : ∑' a, (B.indicator (fun a => μ {a}) a).toReal = μ.real B := by
    rw [← ENNReal.tsum_toReal_eq hne, h]
    rfl
  rw [hval] at hs
  have e : ∀ a, (B.indicator (fun a => μ {a}) a).toReal = B.indicator (fun a => μ.real {a}) a := by
    intro a
    by_cases ha : a ∈ B <;> simp [Set.indicator, ha, Measure.real]
  simpa only [e, Measure.real] using hs

/-- **Total variation bounds the difference of the masses of every set** on a countable discrete
space. -/
theorem abs_measureReal_sub_le_jointLimitTV {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (B : Set α) (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ jointLimitTV μ ν := by
  have hμB := hasSum_measureReal_indicator μ B hB
  have hνB := hasSum_measureReal_indicator ν B hB
  have hμU := hasSum_measureReal_indicator μ Set.univ MeasurableSet.univ
  have hνU := hasSum_measureReal_indicator ν Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ] at hμU hνU
  have hsum : Summable (fun a => |μ.real {a} - ν.real {a}|) :=
    (hμU.summable.sub hνU.summable).abs
  have hdiff := hμB.sub hνB
  have hle : ∀ a, |B.indicator (fun a => μ.real {a}) a - B.indicator (fun a => ν.real {a}) a| ≤
      |μ.real {a} - ν.real {a}| := by
    intro a
    by_cases ha : a ∈ B <;> simp [Set.indicator, ha]
  have hsumB : Summable (fun a => |B.indicator (fun a => μ.real {a}) a -
      B.indicator (fun a => ν.real {a}) a|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hsum
  calc |μ.real B - ν.real B|
      = |∑' a, (B.indicator (fun a => μ.real {a}) a - B.indicator (fun a => ν.real {a}) a)| := by
        rw [hdiff.tsum_eq]
    _ ≤ ∑' a, |B.indicator (fun a => μ.real {a}) a - B.indicator (fun a => ν.real {a}) a| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun a =>
          B.indicator (fun a => μ.real {a}) a - B.indicator (fun a => ν.real {a}) a)
          (by simpa only [Real.norm_eq_abs] using hsumB)
    _ ≤ ∑' a, |μ.real {a} - ν.real {a}| := hsumB.tsum_le_tsum hle hsum
    _ = jointLimitTV μ ν := rfl

/-- The shift `k ↦ k + 1` into the positive integers tends to infinity. -/
theorem interfaceTendsto_succPNat : Tendsto Nat.succPNat atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨b.natPred, fun a ha => ?_⟩
  rw [← PNat.coe_le_coe, Nat.succPNat_coe]
  have hb : (b : ℕ) = b.natPred + 1 := (PNat.natPred_add_one b).symm
  omega

/-- A real sequence indexed by the positive integers converges as soon as its shift does. -/
theorem tendsto_pnat_of_succPNat {f : ℕ+ → ℝ} {l : ℝ}
    (h : Tendsto (fun k : ℕ => f k.succPNat) atTop (𝓝 l)) : Tendsto f atTop (𝓝 l) := by
  have h2 : Tendsto (fun n : ℕ+ => n.natPred) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨b.succPNat, fun a ha => ?_⟩
    have h1 := (PNat.coe_le_coe _ _).2 ha
    simp only [Nat.succPNat_coe] at h1
    have : (a : ℕ) = a.natPred + 1 := (PNat.natPred_add_one a).symm
    omega
  simpa [Function.comp_def] using h.comp h2

/-- **Every event determined by a finite box of sites converges.** -/
theorem interfaceJoint_event_tendsto {P : ℕ+ → Measure InterfaceJointLimitConfiguration}
    {μ : Measure InterfaceJointLimitConfiguration} [∀ n, IsProbabilityMeasure (P n)]
    [IsProbabilityMeasure μ] (hconv : InterfaceJointConvergesLocally P μ)
    (E : Set InterfaceJointLimitConfiguration) (B : Finset (ℤ × ℤ))
    (hE : ∀ x y : InterfaceJointLimitConfiguration,
      (∀ z ∈ B, x.1 z = y.1 z ∧ x.2 z = y.2 z) → (x ∈ E ↔ y ∈ E)) :
    Tendsto (fun n => (P n).real E) atTop (𝓝 (μ.real E)) := by
  let proj := jointLimitProjection (V := InterfaceJointLimitBase) (W := InterfaceJointLimitSurface)
    B B
  have hproj : Measurable proj := jointLimitProjection_measurable _ _
  let S := proj '' E
  have hpre : E = proj ⁻¹' S := by
    ext c
    constructor
    · intro hc
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c', hc', hcc⟩
      have h1 : B.restrict c'.1 = B.restrict c.1 := congrArg Prod.fst hcc
      have h2 : B.restrict c'.2 = B.restrict c.2 := congrArg Prod.snd hcc
      exact (hE _ _ fun z hz => ⟨congrFun h1 ⟨z, hz⟩, congrFun h2 ⟨z, hz⟩⟩).1 hc'
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hmapP : ∀ n, (P n).real E = (jointLimitWindowLaw (P n) B B).real S := by
    intro n
    rw [hpre]
    unfold jointLimitWindowLaw
    rw [Measure.real, Measure.real, Measure.map_apply hproj hS]
  have hmapμ : μ.real E = (jointLimitWindowLaw μ B B).real S := by
    rw [hpre]
    unfold jointLimitWindowLaw
    rw [Measure.real, Measure.real, Measure.map_apply hproj hS]
  have hprob : ∀ k : ℕ, IsProbabilityMeasure (jointLimitWindowLaw (P k.succPNat) B B) := fun k =>
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).2 inferInstance
  have hprobμ : IsProbabilityMeasure (jointLimitWindowLaw μ B B) :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).2 inferInstance
  have htv := jointLimitTV_tendsto_of_atoms (fun k : ℕ => jointLimitWindowLaw (P k.succPNat) B B)
    (jointLimitWindowLaw μ B B) (fun s => (hconv B B s).comp interfaceTendsto_succPNat)
  refine tendsto_pnat_of_succPNat ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun k => ?_) htv
  rw [hmapP k.succPNat, hmapμ, Real.dist_eq]
  exact abs_measureReal_sub_le_jointLimitTV _ _ S hS

end

end TiltedIsing.Impl.Transfer

end
