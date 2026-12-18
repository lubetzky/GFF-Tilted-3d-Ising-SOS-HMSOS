-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingColumnPairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRemainderOperator
import Mathlib.Tactic

/-! # Exact weighted coordinates of the uncentered branch columns -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- For a contact or a nonmarginal marked column, the counted
coordinates are precisely those of the normalized raw branch.
This is the uncentered part of the successor remainder
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceUncenteredColumn_coordinate_of_countedMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (V U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hcol : HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s V U v) :
    ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ) *
      sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V U) (2 * i.1 + 2) i.2.1 i.2.2 := by
  classical
  obtain ⟨hMass, hCoord⟩ := hcol
  intro i
  let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
  let A := SourceRGRawActiveOutgoingDatum
  let Q := SourceRGRawValidOutgoingDatum
  let I := HmsosSampledSourceBranchIndex
  let P (z : I) := SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2
  let C := sourceRGRawActiveOutgoingBranchKernel g ζ V U
  let F (z : Σ z : I, P z) := hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U ⟨z.1, z.2, i⟩
  have hF : Summable (fun z => ‖F z‖) := hMass.comp_injective
    (show Function.Injective (fun z : Σ z : I, P z =>
      (⟨z.1, z.2, i⟩ : Σ z : I, HmsosSampledSourceOutgoingFiber z)) from by
        rintro ⟨t, q⟩ ⟨t', q'⟩ h
        have ht : t = t' := congrArg Sigma.fst h
        subst t'
        have hq : (q, i) = (q', i) := (Sigma.mk.inj h).2.eq
        exact congrArg (Sigma.mk t) (congrArg Prod.fst hq))
  let e (z : Q) : Σ z : I, P z := ⟨z.1.val, z.2⟩
  have he : Function.Injective e := by
    rintro ⟨t, q⟩ ⟨t', q'⟩ h
    have ht : t = t' := Subtype.ext (congrArg Sigma.fst h)
    subst t'
    exact congrArg (Sigma.mk t) (Sigma.mk.inj h).2.eq
  have hvalid (z : Q) : F (e z) =
      (w i : ℂ) * C (sourceRGRawValidOutgoingDatum_canonical z) (2 * i.1 + 2) i.2.1 i.2.2 := by
    rcases z with ⟨t, q⟩
    have hc : (sourceRGRawValidOutgoingDatum_canonical ⟨t, q⟩).val =
        ⟨t.val.1, q.datum, t.val.2.1⟩ := rfl
    simp only [F, e, hmsosSampledSourceUncenteredBranchSeriesTerm, ite_eq_left t.property,
      hmsosSampledSourceUncenteredBranchTerm, sourceRGRawActiveOutgoingBranchKernel,
      C, hc, sourceRGRawNormalize, w]
    ring_nf
    rfl
  have hExt : Function.extend e (F ∘ e) 0 = F := by
    funext ⟨t, q⟩
    by_cases ht : ∀ l, 2 ≤ t.2.2 l ∧ Even (t.2.2 l)
    · exact he.extend_apply _ _ (⟨⟨t, ht⟩, q⟩ : Q)
    · rw [Function.extend_apply' _ _ _ (by
        rintro ⟨⟨b, c⟩, h⟩
        have heq : b.val = t := congrArg Sigma.fst h
        exact ht (heq ▸ b.property))]
      simp only [F, hmsosSampledSourceUncenteredBranchSeriesTerm, ite_eq_right ht, Pi.zero_apply]
  have h := (hF.of_norm.comp_injective he).hasSum
  rw [← hasSum_extend_zero he, hExt] at h
  let G (a : A) := (w i : ℂ) * C a (2 * i.1 + 2) i.2.1 i.2.2
  have hG : Summable G := by
    refine ((hF.of_norm.comp_injective he).comp_injective
      sourceRGRawActiveOutgoingDatum_equiv.injective).congr (fun a => ?_)
    exact (hvalid _).trans (congrArg G (sourceRGRawActiveOutgoingDatum_leftInverse a))
  calc
    _ = ∑' z, F z := hCoord i
    _ = ∑' z : Q, F (e z) := h.tsum_eq
    _ = ∑' z : Q, G (sourceRGRawValidOutgoingDatum_canonical z) := tsum_congr hvalid
    _ = ∑' a : A, G a := sourceRGRawActiveOutgoingDatum_equiv.symm.tsum_eq G
    _ = _ := (hmsosSampledOneSourceOutgoingBranching_coordinate_eq_of_activeMass
      g ζ κ ρ s V U i hG).symm

end TiltedIsing.Impl.RG
