-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDatumMajorant
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMarkedWickMass
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickLinearity
import Mathlib.Tactic

/-! # Finite marked sums in the signed sampled contraction -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Finite splitting of a signed marked contraction on the centered
chart, with absolute convergence justified by the marked disc masses
and the ordinary norm. This applies to a marginal remainder and
the ordered finite contacts (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_update_fintypeSum_of_discMass
    {I : Type*} [Fintype I] {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (U : I → SourceRGRawKernel)
    (hU : ∀ i, Summable fun u : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 u * ‖U i u.1 u.2.1 u.2.2‖)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawColorContraction g (r + 1) d
        (Function.update (fun _ => V.value) root (fun m β y => ∑ i, U i m β y)) n α x =
      ∑ i, sourceRGRawColorContraction g (r + 1) d
        (Function.update (fun _ => V.value) root (U i)) n α x := by
  by_cases hn : n = d.external
  · subst n
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let pivot (i : Fin (r + 1)) : Fin (a.words i).length := Fin.cast (d.length i).symm 0
    let A := sourceRGRawMaskedInput a d.mask (fun _ => V.value)
    have htrans (i : Fin (r + 1)) (β) (y) (t : ℤ × ℤ) :
        ‖A i β (fun l => y l + t)‖ = ‖A i β y‖ := by
      unfold A sourceRGRawMaskedInput
      split
      · exact V.norm_translate _ β y t
      · rfl
    have hOrd (i : Fin (r + 1)) :
        Summable (fun z : {z : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0} =>
          (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2) *
            ‖A i (fun j => (z.val j).1) (fun j => (z.val j).2)‖) := by
      have hi : 2 ≤ (a.words i).length := by rw [d.length]; omega
      refine (sourceRGRawOrdinary_pinnedMass_of_finiteAt hV hρ G.scale_pos hs₁ _ hi (pivot i)).of_nonneg_of_le
        (fun z => by unfold jetPositionWeight; positivity) fun z => ?_
      unfold A sourceRGRawMaskedInput
      split
      · rfl
      · simpa only [norm_zero, mul_zero] using
          (show 0 ≤ (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2) *
              ‖V.value (a.words i).length (fun j => (z.val j).1) (fun j => (z.val j).2)‖ by
            unfold jetPositionWeight
            positivity)
    have hMarked : Summable (fun z : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
        sourceAnchoredAreaWeight κ s 0 (fun j => (z j).2) *
          ∑' i, ‖U i (a.words root).length (fun j => (z j).1) (fun j => (z j).2)‖) := by
      simp_rw [tsum_fintype, Finset.mul_sum]
      exact summable_sum (fun i _ => sourceRGRawFixedDegree_anchoredMass_of_discMass
        hρ G.scale_pos hs₁ (U i) (hU i) (a.words root).length)
    have hAll := sourceRGRawMarkedExpansion_jointMass_of_shellControl G hs₁ d root pivot
      (fun _ => V.value) U (fun _ _ => Summable.of_finite) (fun i _ => htrans i)
      (fun i _ => hOrd i) hMarked
    let Y := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
    let F (y : Y) (i : I) :=
      jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a d.mask
        (Function.update (fun _ => V.value) root (U i))) y *
      renormalizedVertexCumulant a
        (jetKernelOneStepCovariance g.value (fun l => y (Fin.castAdd d.external l)))
    have hMass : Summable (fun z : Y × I =>
        sourceAnchoredAreaWeight κ s 0 (fun j => (z.1 (Fin.natAdd (d.pairs + d.pairs) j)).2) *
          ‖F z.1 z.2‖) := hAll
    let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
    let X := Fin d.external → ℤ × ℤ
    let ins (z : Z × I) : (X × Z) × I := ((x, z.1), z.2)
    have hins : Function.Injective ins := fun z w h =>
      Prod.ext (congrArg (fun a : (X × Z) × I => a.1.2) h)
        (congrArg (fun a : (X × Z) × I => a.2) h)
    have h := sourceRGRawColorContraction_update_tsum_of_signedMass g d root (fun _ => V.value) U α x
      (fun π => ((sourceRGRawMarkedExpansion_rowMass_of_jointMass
        G.kappa_nonneg G.scale_pos F hMass α π).comp_injective hins).congr (fun z => by
          simp only [Function.comp_apply, ins, F, jetKernelOneStepOccurrences, Fin.append_left]
          rfl))
    simpa only [tsum_fintype] using h
  · have hz W : sourceRGRawColorContraction g (r + 1) d W n α x = 0 := dite_eq_right hn
    simp only [hz, Finset.sum_const_zero]

end TiltedIsing.Impl.RG
