-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredLocalReadout
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMarkedHomogeneity
import Mathlib.Tactic

/-! # Exact positive self-contraction in centered weighted coordinates -/

public section

namespace TiltedIsing.Impl.RG

private theorem singletonSlot_update
    (W U : SourceRGRawKernel) :
    Function.update (fun _ : Fin 1 => W) 0 U = fun _ => U := by
  funext i
  rw [Fin.eq_zero i, Function.update_self]

private theorem sourceRGRawMarginalRemainder_selfSlot
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (U : SourceRGRawKernel)
    {n : ℕ} (hn : 0 < n) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawColorContraction g 1 z.datum (fun _ => U) n α x =
      sourceRGRawColorContraction g 1 z.datum (fun _ => sourceRGRawMarginalRemainder U) n α x := by
  let d := z.datum
  by_cases he : n = d.external
  · have hlen : (d.family.words 0).length ≠ 2 := by
      have ht := d.total_degree
      simp only [Fin.sum_univ_one] at ht
      rw [d.length]
      have hp := z.pairs_pos
      change 0 < d.pairs at hp
      omega
    have hmasked :
        sourceRGRawMaskedInput d.family d.mask (fun _ => U) =
          sourceRGRawMaskedInput d.family d.mask (fun _ => sourceRGRawMarginalRemainder U) := by
      funext i β y
      have hi := Fin.eq_zero i
      subst i
      simp only [sourceRGRawMaskedInput, sourceRGRawMarginalRemainder,
        hlen, false_and, ite_false, sub_zero]
    simp only [sourceRGRawColorContraction, d] at hmasked ⊢
    rw [hmasked]
  · have hz (F : Fin 1 → SourceRGRawKernel) :
        sourceRGRawColorContraction g 1 d F n α x = 0 := dite_eq_right he
    exact (hz _).trans (hz _).symm

set_option backward.isDefEq.respectTransparency false in
/-- A positive single-child datum is the exact signed sum of the
weighted coordinate contractions. Its one marked slot has no
ordinary child and never uses the degree-two marginal contact
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceColorContraction_self_eq_columns_of_weightedCoordinates
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (W : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2)
    (z : JetKernelOneStepCanonicalSelfIndex) {n : ℕ} (hn : 0 < n)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawColorContraction g 1 z.datum (fun _ => W) n α x =
      ∑' i, v i * sourceRGRawColorContraction g 1 z.datum
        (fun _ => sourceRGRawWeightedCoordinateKernel κ ρ s i) n α x := by
  let P := sourceRGRawWeightedCoordinateKernel κ ρ s
  have h := sourceRGRawColorContraction_centeredColumns_of_ordinaryFiniteAt G hs hρ
    (r := 0) z.datum (0 : Fin 1) V hV W v hv n α x
  have hterm (i : SourceRGRawSourceIndex) :
      sourceRGRawColorContraction g 1 z.datum
        (Function.update (fun _ => V.value) (0 : Fin 1)
          (fun m β y => v i * sourceRGRawMarginalRemainder (P i) m β y)) n α x =
        v i * sourceRGRawColorContraction g 1 z.datum (fun _ => P i) n α x := by
    rw [sourceRGRawColorContraction_update_mul, singletonSlot_update,
      ← sourceRGRawMarginalRemainder_selfSlot g z (P i) hn α x]
  calc
    _ = sourceRGRawColorContraction g 1 z.datum
        (fun _ => sourceRGRawMarginalRemainder W) n α x :=
      sourceRGRawMarginalRemainder_selfSlot g z W hn α x
    _ = _ := by
      rw [← singletonSlot_update V.value (sourceRGRawMarginalRemainder W)]
      exact h.trans (tsum_congr hterm)

end TiltedIsing.Impl.RG
