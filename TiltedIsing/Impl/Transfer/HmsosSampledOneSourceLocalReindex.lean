-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalSeries
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection
import Mathlib.Tactic

/-! # Exact local reindexing of the counted branching series -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- Only the external bilinear sector with enough covariance pairs
for a spanning tree contributes to this local readout. -/
abbrev SourceRGRawActiveLocalIndex :=
  {v : (Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)) ×
    (Fin 2 → ℤ × ℤ) // v.1.2.1.external = 2 ∧ v.1.1 + 1 ≤ v.1.2.1.pairs}

/-- The counted side with invalid complete degrees removed. -/
abbrev SourceRGRawValidLocalSeriesIndex :=
  {v : SourceRGRawLocalSeriesIndex // ∀ i, 2 ≤ v.1.2.2 i ∧ Even (v.1.2.2 i)}

/-- Record the exact degrees, marked slot, retained selection, color
and positions of a canonical datum without changing its order
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGRawActiveLocalIndex_counted
    (v : SourceRGRawActiveLocalIndex) : SourceRGRawValidLocalSeriesIndex := by
  let r := v.val.1.1
  let d := v.val.1.2.1
  let root := v.val.1.2.2
  let f (i : Fin (r + 2)) := d.degree i + 2
  have hret : d.retained ∈ sourceRGRawLocalRetained d.degree := by
    apply Finset.mem_filter.mpr
    exact ⟨d.mem_bilinearOutgoingRetained (v.property.1.symm ▸ (by decide : Even 2))
      (v.property.1.symm ▸ (le_rfl : 2 ≤ 2)) v.property.2, d.external_eq.symm.trans v.property.1⟩
  let inner : SourceRGRawLocalFiber (fun i => f i - 2) :=
    (⟨⟨d.retained, hret⟩, d.selection, ⟨d.color, d.balanced, d.nonconstant, d.even⟩⟩, v.val.2)
  exact ⟨⟨⟨r, root, f⟩, inner⟩, fun i => ⟨by dsimp [f]; omega, d.even i⟩⟩

/-- Return the signed datum of a counted local term. -/
@[expose] noncomputable def sourceRGRawValidLocalSeriesIndex_canonical
    (v : SourceRGRawValidLocalSeriesIndex) : SourceRGRawActiveLocalIndex := by
  let r := v.val.1.1
  let root := v.val.1.2.1
  let f := v.val.1.2.2
  let d i := f i - 2
  let e := v.val.2.1.1
  let S := v.val.2.1.2.1
  let color := v.val.2.1.2.2
  let datum := jetKernelOneStepDatumOfFiber (show 0 < r + 2 by omega) d e.val S color
  have hret := (Finset.mem_filter.mp e.property).1
  have h₂ := (Finset.mem_filter.mp e.property).2
  have hn : datum.external = 2 := datum.external_eq.trans h₂
  have hav : ∀ i, Even (d i + 2) :=
    fun i => (Nat.sub_add_cancel (v.property i).1).symm ▸ (v.property i).2
  have hq := (sourceRGBilinearOutgoingRetained_spec hav hret).2.2.2
  have ht := datum.total_degree
  refine ⟨(⟨r, datum, root⟩, v.val.2.2), hn, ?_⟩
  change (∑ i, (d i + 2)) = datum.pairs + datum.pairs + datum.external at ht
  change r + 1 ≤ datum.pairs
  change r + 1 ≤ ((∑ i, (d i + 2)) - ∑ i, e.val i) / 2 at hq
  omega

private theorem sourceRGRawActiveLocalIndex_leftInverse :
    Function.LeftInverse sourceRGRawValidLocalSeriesIndex_canonical
      sourceRGRawActiveLocalIndex_counted := by
  rintro ⟨⟨⟨r, datum, root⟩, x⟩, h⟩
  cases datum
  rfl

/-- The counted local sum supplies absolute mass for the exact
physical branching readout. This only needs injectivity from the
active canonical index, since the remaining canonical terms vanish
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawCanonicalLocalTerm_summable_of_countedMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (w w' : Fin 2)
    (h : Summable (fun v => ‖sourceRGRawLocalSeriesTerm g ζ V U w w' v‖)) :
    Summable (fun v => ‖sourceRGRawCanonicalLocalTerm g ζ V U w w' v‖) ∧
      (∑' v, ‖sourceRGRawCanonicalLocalTerm g ζ V U w w' v‖) ≤
        ∑' v, ‖sourceRGRawLocalSeriesTerm g ζ V U w w' v‖ := by
  let f (v : SourceRGRawActiveLocalIndex) := (sourceRGRawActiveLocalIndex_counted v).val
  have hf : Function.Injective f :=
    Subtype.val_injective.comp sourceRGRawActiveLocalIndex_leftInverse.injective
  have h' := h.comp_injective hf
  have he (v : SourceRGRawActiveLocalIndex) :
      sourceRGRawLocalSeriesTerm g ζ V U w w' (sourceRGRawActiveLocalIndex_counted v).val =
        sourceRGRawCanonicalLocalTerm g ζ V U w w' v.val := by
    unfold sourceRGRawLocalSeriesTerm
    rw [ite_eq_left (sourceRGRawActiveLocalIndex_counted v).property]
    change sourceRGRawCanonicalLocalTerm g ζ V U w w'
      (sourceRGRawValidLocalSeriesIndex_canonical (sourceRGRawActiveLocalIndex_counted v)).val = _
    rw [sourceRGRawActiveLocalIndex_leftInverse v]
  have hactive : Summable (fun v : SourceRGRawActiveLocalIndex =>
      ‖sourceRGRawCanonicalLocalTerm g ζ V U w w' v.val‖) :=
    h'.congr (fun v => congrArg norm (he v))
  have hs := hactive.hasSum
  rw [← hasSum_extend_zero Subtype.val_injective] at hs
  have hExt (v) : Function.extend Subtype.val (fun v : SourceRGRawActiveLocalIndex =>
      ‖sourceRGRawCanonicalLocalTerm g ζ V U w w' v.val‖) 0 v =
      ‖sourceRGRawCanonicalLocalTerm g ζ V U w w' v‖ := by
    by_cases hv : v.1.2.1.external = 2 ∧ v.1.1 + 1 ≤ v.1.2.1.pairs
    · exact Subtype.val_injective.extend_apply _ _ (⟨v, hv⟩ : SourceRGRawActiveLocalIndex)
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hv hz)]
      by_cases hn : v.1.2.1.external = 2
      · have hpair : v.1.2.1.pairs < v.1.1 + 1 := by omega
        simp only [sourceRGRawCanonicalLocalTerm,
          sourceRGRawColorContraction_eq_zero_of_pairs_lt g v.1.2.1 hpair, Pi.zero_apply, mul_zero, norm_zero]
      · have hz : sourceRGRawColorContraction g (v.1.1 + 2) v.1.2.1
            (Function.update (fun _ => V) v.1.2.2 U) 2
            ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] v.2 = 0 :=
          dite_eq_right (Ne.symm hn)
        simp only [sourceRGRawCanonicalLocalTerm, hz, Pi.zero_apply, mul_zero, norm_zero]
  refine ⟨hs.summable.congr hExt, ?_⟩
  rw [← tsum_congr hExt, hs.tsum_eq]
  exact hactive.tsum_le_tsum_of_inj f hf (fun _ _ => norm_nonneg _)
    (fun v => (congrArg norm (he v).symm).le) h

/-- The bounded counted series identifies the exact physical local
branching readout and controls its norm. The scalar inverse causal
normalization is included on both sides (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawBilinearReadout_branching_norm_le_of_countedMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (w w' : Fin 2)
    (h : Summable (fun v => ‖sourceRGRawLocalSeriesTerm g ζ V U w w' v‖)) :
    ‖ζ⁻¹ * sourceRGRawBilinearReadout (fun n α x =>
      ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
        ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
          sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V) i U) n α x)
      w w'‖ ≤
    ∑' v, ‖sourceRGRawLocalSeriesTerm g ζ V U w w' v‖ := by
  obtain ⟨hsum, hmass⟩ := sourceRGRawCanonicalLocalTerm_summable_of_countedMass g ζ V U w w' h
  rw [sourceRGRawBilinearReadout_branching_eq_tsum_of_canonicalMass g ζ V U w w' hsum]
  exact (norm_tsum_le_tsum_norm hsum).trans hmass

private theorem sourceRGRawActiveLocalIndex_rightInverse :
    Function.RightInverse sourceRGRawValidLocalSeriesIndex_canonical
      sourceRGRawActiveLocalIndex_counted := by
  rintro ⟨⟨⟨r, root, f⟩, v⟩, hf⟩
  obtain ⟨d, rfl⟩ : ∃ d : Fin (r + 2) → ℕ, f = fun i => d i + 2 :=
    ⟨fun i => f i - 2, funext fun i => (Nat.sub_add_cancel (hf i).1).symm⟩
  rfl

/-- Exact reindexing of the local branching column, with both the
arity factorial and the field normalization preserved. Invalid degrees
and inactive canonical terms vanish (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawBilinearReadout_branching_eq_countedSum_of_mass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (w w' : Fin 2)
    (h : Summable (fun v => ‖sourceRGRawLocalSeriesTerm g ζ V U w w' v‖)) :
    ζ⁻¹ * sourceRGRawBilinearReadout (fun n α x =>
      ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
        ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
          sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V) i U) n α x)
      w w' = ∑' v, sourceRGRawLocalSeriesTerm g ζ V U w w' v := by
  classical
  let A := SourceRGRawActiveLocalIndex
  let C := SourceRGRawValidLocalSeriesIndex
  let F := sourceRGRawCanonicalLocalTerm g ζ V U w w'
  let G := sourceRGRawLocalSeriesTerm g ζ V U w w'
  let e : A ≃ C := ⟨sourceRGRawActiveLocalIndex_counted, sourceRGRawValidLocalSeriesIndex_canonical,
    sourceRGRawActiveLocalIndex_leftInverse, sourceRGRawActiveLocalIndex_rightInverse⟩
  have hG (v : C) : G v.val = F (e.symm v).val := by
    unfold G sourceRGRawLocalSeriesTerm
    rw [ite_eq_left v.property]
    rfl
  have hc (v) (hv : ¬(v.1.2.1.external = 2 ∧ v.1.1 + 1 ≤ v.1.2.1.pairs)) : F v = 0 := by
    by_cases hn : v.1.2.1.external = 2
    · have hp : v.1.2.1.pairs < v.1.1 + 1 := by omega
      simp only [F, sourceRGRawCanonicalLocalTerm,
        sourceRGRawColorContraction_eq_zero_of_pairs_lt g v.1.2.1 hp, Pi.zero_apply, mul_zero]
    · have hz : sourceRGRawColorContraction g (v.1.1 + 2) v.1.2.1
          (Function.update (fun _ => V) v.1.2.2 U) 2
          ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] v.2 = 0 :=
        dite_eq_right (Ne.symm hn)
      simp only [F, sourceRGRawCanonicalLocalTerm, hz, mul_zero]
  have hExtF : Function.extend (Subtype.val : A → _) (fun v : A => F v.val) 0 = F := by
    funext v
    by_cases hv : v.1.2.1.external = 2 ∧ v.1.1 + 1 ≤ v.1.2.1.pairs
    · exact Subtype.val_injective.extend_apply _ _ (⟨v, hv⟩ : A)
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hv hz), hc v hv]
      rfl
  have hExtG : Function.extend (Subtype.val : C → _) (fun v : C => G v.val) 0 = G := by
    funext v
    by_cases hv : ∀ i, 2 ≤ v.1.2.2 i ∧ Even (v.1.2.2 i)
    · exact Subtype.val_injective.extend_apply _ _ (⟨v, hv⟩ : C)
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hv hz)]
      exact (ite_eq_right hv).symm
  have hFs := (sourceRGRawCanonicalLocalTerm_summable_of_countedMass g ζ V U w w' h).1
  have hFA : Summable (fun v : A => F v.val) := hFs.of_norm.comp_injective Subtype.val_injective
  have hGC : Summable (fun v : C => G v.val) := h.of_norm.comp_injective Subtype.val_injective
  have hsumF := hFA.hasSum
  have hsumG := hGC.hasSum
  rw [← hasSum_extend_zero Subtype.val_injective, hExtF] at hsumF
  rw [← hasSum_extend_zero Subtype.val_injective, hExtG] at hsumG
  rw [sourceRGRawBilinearReadout_branching_eq_tsum_of_canonicalMass g ζ V U w w' hFs]
  change (∑' v, F v) = ∑' v, G v
  rw [hsumF.tsum_eq, hsumG.tsum_eq]
  rw [← e.tsum_eq (fun v : C => G v.val)]
  apply tsum_congr
  intro v
  simp only [hG, Equiv.symm_apply_apply]

end TiltedIsing.Impl.RG
