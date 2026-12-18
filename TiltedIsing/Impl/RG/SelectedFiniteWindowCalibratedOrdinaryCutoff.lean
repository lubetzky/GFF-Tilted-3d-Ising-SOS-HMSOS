-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryWords

/-! # Cutoff variation for the signed calibrated seed fibres -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A common seed price passes to the grouped cutoff limit. The same
finite and limiting tables reconstruct every signed fibre setwise and
converge in weighted variation at each prepared word. -/
theorem finiteWindowCalibratedOrdinaryWords_tendsto_of_seedMass
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    (A : ι → ∀ p, VM (auxiliaryCompensatedDegree p) 0)
    (B : ∀ p, VM (auxiliaryCompensatedDegree p) 0)
    (w : ∀ f, Pos f 0 → ℝ≥0∞) (hw : ∀ f x, 1 ≤ w f x)
    (M : AuxiliaryCompensatedWord → ℝ≥0∞) (hM : (∑' p, M p) ≠ ⊤)
    (hA : ∀ᶠ t in l, ∀ p,
      (∫⁻ x, w (auxiliaryCompensatedDegree p) x ∂(A t p).variation) ≤ M p)
    (hLim : ∀ p, Tendsto (fun t => ∫⁻ x, w (auxiliaryCompensatedDegree p) x
      ∂(A t p - B p).variation) l (𝓝 0)) :
    let fibre (q : SectorWord 0) := auxiliaryCompensatedSectorWord ⁻¹' {q}
    let move (q : SectorWord 0) (i : fibre q) : VM (auxiliaryCompensatedDegree i.val) 0 → VM q.1 0 :=
      cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
        (show auxiliaryCompensatedSectorWord i.val = q from i.property))
    let read (U : SelectedPlaneWords) (q : SectorWord 0) := U q.1 0 q.2.1 q.2.2
    let ready (row : ∀ p, VM (auxiliaryCompensatedDegree p) 0) (U : SelectedPlaneWords) :=
      ∀ q : SectorWord 0, (∫⁻ x, w q.1 x ∂(read U q).variation) ≤ (∑' p : fibre q, M p.val) ∧
        ∀ E, MeasurableSet E → HasSum (fun p : fibre q => move q p (row p.val) E) (read U q E)
    ∃ (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords),
      (∀ᶠ t in l, ready (A t) (U t)) ∧ ready B V ∧
      ∀ q : SectorWord 0, Tendsto (fun t =>
        ∫⁻ x, w q.1 x ∂(read (U t) q - read V q).variation) l (𝓝 0) := by
  classical
  intro fibre move read ready
  have hB (p : AuxiliaryCompensatedWord) :
      (∫⁻ x, w (auxiliaryCompensatedDegree p) x ∂(B p).variation) ≤ M p := by
    have h := (tendsto_const_nhds (x := M p)).add (hLim p)
    rw [add_zero] at h
    apply ge_of_tendsto h
    filter_upwards [hA] with t ht
    have hv : (B p).variation ≤ (A t p).variation + (A t p - B p).variation := by
      have H := VectorMeasure.variation_sub_le (μ := A t p) (ν := A t p - B p)
      rwa [sub_sub_cancel] at H
    refine (lintegral_mono' hv le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add (ht p) le_rfl
  have hGood (row : ∀ p, VM (auxiliaryCompensatedDegree p) 0)
      (hr : ∀ p, (∫⁻ x, w (auxiliaryCompensatedDegree p) x ∂(row p).variation) ≤ M p) :
      ∃ V, ready row V :=
    finiteWindowCalibratedOrdinaryWords_of_seedMass row w hw M hM hr
  obtain ⟨V,hV⟩ := hGood B hB
  let U (t : ι) : SelectedPlaneWords :=
    if h : ∀ p, (∫⁻ x, w (auxiliaryCompensatedDegree p) x ∂(A t p).variation) ≤ M p
    then (hGood (A t) h).choose else V
  have hU : ∀ᶠ t in l, ready (A t) (U t) :=
    hA.mono fun t ht => by simpa only [U,dite_eq_left ht] using (hGood (A t) ht).choose_spec
  refine ⟨U,V,hU,hV,fun q => ?_⟩
  have hE : (∑' p : fibre q, (M p.val + M p.val)) ≠ ⊤ := by
    have hf : (∑' p : fibre q, M p.val) ≠ ⊤ := ne_top_of_le_ne_top hM
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective M)
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hf,hf⟩
  apply receivingWord_weightedVariation_tendsto_of_setwise_envelope (fun _ => w q.1)
    (fun t p => move q p (A t p.val)) (fun p => move q p (B p.val))
    (fun t => read (U t) q) (read V q) (fun p => M p.val + M p.val)
    hE (hU.mono fun _ ht => (ht q).2) (hV q).2 (Eventually.of_forall fun _ => hw q.1)
  · filter_upwards [hA] with t ht p
    obtain ⟨p,hp⟩ := p
    change auxiliaryCompensatedSectorWord p = q at hp
    subst q
    change (∫⁻ x, w _ x ∂(A t p - B p).variation) ≤ _
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add (ht p) (hB p)
  · rintro ⟨p,hp⟩
    change auxiliaryCompensatedSectorWord p = q at hp
    subst q
    exact hLim p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
