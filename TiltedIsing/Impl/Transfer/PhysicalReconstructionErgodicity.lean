-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.CorrectionField
public import Mathlib.MeasureTheory.Measure.Restrict

import Mathlib.MeasureTheory.Measure.Map

/-!
# Ergodicity passes through the physical decoding

This is the factor-measure part of `lem:physical-reconstruction#ergodicity`,
the proof of Lemma 6.15 [`lem:physical-reconstruction`].  The proper-lift argument identifies physical invariant
events with invariant events on the diagonal state space; once that saturation is supplied, the
factor event is trivial by diagonal ergodicity.
-/

@[expose] public section

open MeasureTheory

namespace TiltedIsing.Impl.Transfer

/-- A physically invariant event pulled back by an equivariant decoding is trivial under the
diagonal ergodic law. -/
theorem physical_reconstruction_factor_event_ergodic
    {Diagonal Physical : Type*} [MeasurableSpace Diagonal] [MeasurableSpace Physical]
    {μ : Measure Diagonal} [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction Diagonal μ)
    (decode : Diagonal → Physical) (hdecode : Measurable decode)
    (physicalShift : ℤ × ℤ → Physical → Physical)
    (hshiftMeas : ∀ v, Measurable (physicalShift v))
    (hcov : ∀ v ω, decode (A.shift v ω) = physicalShift v (decode ω))
    (E : Set Physical) (hE : MeasurableSet E)
    (hphysicalInvariant : ∀ v,
      (physicalShift v ⁻¹' E) =ᵐ[μ.map decode] E) :
    μ.map decode E = 0 ∨ μ.map decode Eᶜ = 0 := by
  have hdecodeEvent : MeasurableSet (decode ⁻¹' E) := hdecode hE
  have hinvariant (v : ℤ × ℤ) :
      (A.shift v ⁻¹' (decode ⁻¹' E)) =ᵐ[μ] decode ⁻¹' E := by
    have hAE : ∀ᵐ x ∂μ.map decode,
        x ∈ physicalShift v ⁻¹' E ↔ x ∈ E := by
      filter_upwards [hphysicalInvariant v] with x hx
      exact Iff.of_eq hx
    have hproperty : MeasurableSet {x : Physical |
        x ∈ physicalShift v ⁻¹' E ↔ x ∈ E} := by
      measurability
    have hpull : ∀ᵐ ω ∂μ,
        decode ω ∈ physicalShift v ⁻¹' E ↔ decode ω ∈ E :=
      (ae_map_iff hdecode.aemeasurable hproperty).mp hAE
    filter_upwards [hpull] with ω hω
    change ((decode (A.shift v ω) ∈ E) = (decode ω ∈ E))
    rw [hcov]
    exact propext hω
  have htrivial := A.ergodic (decode ⁻¹' E) hdecodeEvent
    (hinvariant (1, 0)) (hinvariant (0, 1))
  rcases htrivial with hzero | hcozero
  · left
    rw [Measure.map_apply hdecode hE]
    exact hzero
  · right
    rw [Measure.map_apply hdecode hE.compl]
    simpa only [Set.preimage_compl] using hcozero

/-- Ergodicity of the Palm section action follows from ergodicity of the diagonal action when
the two actions have the same orbits on the section.  `hOrbit` is the precise proper-lift input:
two rooted horizontal faces in one lifted configuration differ by a physical translation and
common rerooting. -/
theorem physical_reconstruction_palm_section_ergodic
    {Diagonal : Type*} [MeasurableSpace Diagonal]
    {μ : Measure Diagonal} [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction Diagonal μ)
    (S : Set Diagonal) (hS : MeasurableSet S)
    (P : ℤ × ℤ → MeasurableEquiv {x : Diagonal // x ∈ S} {x : Diagonal // x ∈ S})
    (hPzero : P (0, 0) = MeasurableEquiv.refl _)
    (hPadd : ∀ v w, P (v + w) = (P w).trans (P v))
    (E : Set {x : Diagonal // x ∈ S}) (hE : MeasurableSet E)
    (hEinv : ∀ v, (P v ⁻¹' E) =ᵐ[μ.comap (↑)] E)
    (hOrbit : ∀ x y : {x : Diagonal // x ∈ S},
      (∃ v, A.shift v x.1 = y.1) ↔ ∃ v, P v x = y) :
    μ.comap (↑) E = 0 ∨ μ.comap (↑) Eᶜ = 0 := by
  let ν : Measure {x : Diagonal // x ∈ S} := μ.comap (↑)
  let E₀ : Set {x : Diagonal // x ∈ S} := {x | ∀ v, P v x ∈ E}
  have hE₀meas : MeasurableSet E₀ := by
    have hset : E₀ = ⋂ v : ℤ × ℤ, (P v) ⁻¹' E := by
      ext x
      simp [E₀]
    rw [hset]
    exact MeasurableSet.iInter fun v => (P v).measurable hE
  have hE₀ae : E₀ =ᵐ[ν] E := by
    have hmem : ∀ᵐ x ∂ν, ∀ v : ℤ × ℤ,
        (x ∈ (P v) ⁻¹' E ↔ x ∈ E) := by
      rw [ae_all_iff]
      intro v
      filter_upwards [hEinv v] with x hx
      exact Iff.of_eq hx
    filter_upwards [hmem] with x hx
    apply propext
    change (∀ v, P v x ∈ E) ↔ x ∈ E
    constructor
    · intro hxE
      have hzero := congrArg (fun e : MeasurableEquiv _ _ => e x) hPzero
      have hxzero : P (0, 0) x = x := by simpa using hzero
      have h := hxE (0, 0)
      rw [hxzero] at h
      exact h
    · intro hxE v
      exact (hx v).2 hxE
  have hE₀inv (v : ℤ × ℤ) : (P v ⁻¹' E₀) = E₀ := by
    ext x
    change (∀ w, P w (P v x) ∈ E) ↔ (∀ w, P w x ∈ E)
    constructor
    · intro hx w
      have hadd := congrArg (fun e : MeasurableEquiv _ _ => e x) (hPadd (w - v) v)
      have hcomp : P (w - v + v) x = P (w - v) (P v x) := by
        simpa [MeasurableEquiv.trans_apply] using hadd
      have harith : w - v + v = w := by ext <;> simp
      rw [← harith, hcomp]
      exact hx (w - v)
    · intro hx w
      have hadd := congrArg (fun e : MeasurableEquiv _ _ => e x) (hPadd w v)
      have hcomp : P (w + v) x = P w (P v x) := by
        simpa [MeasurableEquiv.trans_apply] using hadd
      rw [← hcomp]
      exact hx (w + v)
  let B : Set Diagonal := Subtype.val '' E₀
  have hBmeas : MeasurableSet B :=
    (MeasurableEmbedding.subtype_coe hS).measurableSet_image' hE₀meas
  let Sat : Set Diagonal := ⋃ v : ℤ × ℤ, A.shift v ⁻¹' B
  have hSatmeas : MeasurableSet Sat := by
    change MeasurableSet (⋃ v : ℤ × ℤ, A.shift v ⁻¹' B)
    exact MeasurableSet.iUnion fun v => (A.shift v).measurable hBmeas
  have hSatInv (v : ℤ × ℤ) : (A.shift v ⁻¹' Sat) = Sat := by
    ext x
    simp only [Sat, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w + v, ?_⟩
      have hadd := congrArg (fun e : MeasurableEquiv _ _ => e x) (A.shift_add w v)
      have hcomp : A.shift (w + v) x = A.shift w (A.shift v x) := by
        simpa [MeasurableEquiv.trans_apply] using hadd
      rw [hcomp]
      exact hw
    · rintro ⟨w, hw⟩
      refine ⟨w - v, ?_⟩
      have hadd := congrArg (fun e : MeasurableEquiv _ _ => e x) (A.shift_add (w - v) v)
      have harith : w - v + v = w := by ext <;> simp
      have hcomp : A.shift (w - v) (A.shift v x) = A.shift (w - v + v) x := by
        simpa [MeasurableEquiv.trans_apply] using hadd.symm
      rw [hcomp, harith]
      exact hw
  have hSatSection (x : Diagonal) (hx : x ∈ S) :
      x ∈ Sat ↔ (⟨x, hx⟩ : {x : Diagonal // x ∈ S}) ∈ E₀ := by
    simp only [Sat, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨v, hv⟩
      dsimp [B] at hv
      change ∃ y₀ : {x : Diagonal // x ∈ S}, y₀ ∈ E₀ ∧ y₀.1 = A.shift v x at hv
      obtain ⟨y₀, hy₀, hxy⟩ := hv
      let x₀ : {x : Diagonal // x ∈ S} := ⟨x, hx⟩
      have horbit := hOrbit x₀ y₀
      have hdiag : ∃ w, A.shift w x₀.1 = y₀.1 := ⟨v, hxy.symm⟩
      obtain ⟨w, hphys⟩ := horbit.mp hdiag
      have hxpre : x₀ ∈ P w ⁻¹' E₀ := by
        change P w x₀ ∈ E₀
        rw [hphys]
        exact hy₀
      rw [hE₀inv w] at hxpre
      exact hxpre
    · intro hxE₀
      have hzero := congrArg (fun e : MeasurableEquiv _ _ => e x) A.shift_zero
      have hxzero : A.shift (0, 0) x = x := by simpa using hzero
      refine ⟨(0, 0), ?_⟩
      change A.shift (0, 0) x ∈ Subtype.val '' E₀
      rw [hxzero]
      exact ⟨⟨x, hx⟩, hxE₀, rfl⟩
  have hBsub : B ⊆ Sat := by
    intro x hx
    change x ∈ ⋃ v : ℤ × ℤ, A.shift v ⁻¹' B
    simp only [Set.mem_iUnion, Set.mem_preimage]
    refine ⟨(0, 0), ?_⟩
    have hzero := congrArg (fun e : MeasurableEquiv _ _ => e x) A.shift_zero
    change A.shift (0, 0) x ∈ Subtype.val '' E₀
    rw [show A.shift (0, 0) x = x by simpa using hzero]
    exact hx
  have htrivial := A.ergodic Sat hSatmeas (by rw [hSatInv (1, 0)])
    (by rw [hSatInv (0, 1)])
  rcases htrivial with hzero | hcozero
  · left
    calc
      ν E = ν E₀ := measure_congr hE₀ae.symm
      _ = μ B := by
        rw [show ν = μ.comap Subtype.val by rfl]
        exact comap_subtype_coe_apply hS μ E₀
      _ = 0 := measure_mono_null hBsub hzero
  · right
    have himage : Subtype.val '' E₀ᶜ ⊆ Satᶜ := by
      intro x hx
      change ∃ x₀ : {x : Diagonal // x ∈ S}, x₀ ∈ E₀ᶜ ∧ x₀.1 = x at hx
      obtain ⟨x₀, hx₀, hval⟩ := hx
      subst x
      have hxS : x₀.1 ∈ S := x₀.2
      have hnot : x₀.1 ∉ Sat := by
        intro hsat
        have : x₀ ∈ E₀ := (hSatSection x₀.1 hxS).mp hsat
        exact hx₀ this
      exact hnot
    have hcompzero : ν E₀ᶜ = 0 := by
      rw [show ν = μ.comap Subtype.val by rfl, comap_subtype_coe_apply hS μ E₀ᶜ]
      exact measure_mono_null himage hcozero
    have hEq : Eᶜ =ᵐ[ν] E₀ᶜ := hE₀ae.compl.symm
    calc
      ν Eᶜ = ν E₀ᶜ := measure_congr hEq
      _ = 0 := hcompzero

/-! ### Statement — `lem:physical-reconstruction#ergodicity` factor core

Lean statement, verbatim:

```lean
theorem physical_reconstruction_factor_event_ergodic
    {Diagonal Physical : Type*} [MeasurableSpace Diagonal] [MeasurableSpace Physical]
    {μ : Measure Diagonal} [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction Diagonal μ)
    (decode : Diagonal → Physical) (hdecode : Measurable decode)
    (physicalShift : ℤ × ℤ → Physical → Physical)
    (hshiftMeas : ∀ v, Measurable (physicalShift v))
    (hcov : ∀ v ω, decode (A.shift v ω) = physicalShift v (decode ω))
    (E : Set Physical) (hE : MeasurableSet E)
    (hphysicalInvariant : ∀ v,
      (physicalShift v ⁻¹' E) =ᵐ[μ.map decode] E) :
    μ.map decode E = 0 ∨ μ.map decode Eᶜ = 0
```

- Diagonal ergodicity: `A`.
- Physical decoding and common rerooting covariance: `decode`, `physicalShift`, and `hcov`.
- A measurable event invariant modulo null sets under physical translations:
  `E`, `hE`, and `hphysicalInvariant`.
- The physical event is null or conull in the decoded law: the disjunction.

Source: the proof of Lemma 6.15 [`lem:physical-reconstruction`]. The source-specific Palm saturation is the
proper-lift bridge used to establish `hphysicalInvariant` for the full conditioned decoder.
-/

/-! ### HELPER Statement — Palm cross-section ergodicity

Lean statement, verbatim:

```lean
theorem physical_reconstruction_palm_section_ergodic
    {Diagonal : Type*} [MeasurableSpace Diagonal]
    {μ : Measure Diagonal} [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction Diagonal μ)
    (S : Set Diagonal) (hS : MeasurableSet S)
    (P : ℤ × ℤ → MeasurableEquiv {x : Diagonal // x ∈ S} {x : Diagonal // x ∈ S})
    (hPzero : P (0, 0) = MeasurableEquiv.refl _)
    (hPadd : ∀ v w, P (v + w) = (P w).trans (P v))
    (E : Set {x : Diagonal // x ∈ S}) (hE : MeasurableSet E)
    (hEinv : ∀ v, (P v ⁻¹' E) =ᵐ[μ.comap (↑)] E)
    (hOrbit : ∀ x y : {x : Diagonal // x ∈ S},
      (∃ v, A.shift v x.1 = y.1) ↔ ∃ v, P v x = y) :
    μ.comap (↑) E = 0 ∨ μ.comap (↑) Eᶜ = 0
```

- Diagonal law and ergodic diagonal translations: `μ` and `A`.
- Palm section of reference faces: `S`, with measurable root event `hS`.
- Physical translations followed by common rerooting on that section: `P`, `hPzero`, and
  `hPadd`.
- Physically invariant measurable event modulo Palm null sets: `E`, `hE`, and `hEinv`.
- Proper-lift orbit equivalence: `hOrbit`, the bridge supplied by the proper-lift result.
- Null or conull physical event under the Palm law: the disjunction.

This proves the saturation argument used in the proof of Lemma 6.15 [`lem:physical-reconstruction`]. The
remaining source-specific instantiation is the construction of `P` and `hOrbit` from the
canonical physical rerooting of the lifted tiling.
-/

end TiltedIsing.Impl.Transfer

end
