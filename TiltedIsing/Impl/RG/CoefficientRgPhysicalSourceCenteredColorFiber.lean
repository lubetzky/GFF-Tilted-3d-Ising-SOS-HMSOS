-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColorMass
import Mathlib.Tactic

/-! # Internal-position sums of a centered color term -/

public section

namespace TiltedIsing.Impl.RG

/-- The normalized signed term at one full assignment. The external
momenta belong to the centered subtraction, and the input words retain
their original masks and order (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGCenteredColorTerm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (i l : Fin (d.family.words root).length) (k : Fin d.external → ℂ)
    (K : Fin (r + 1) → SourceRGRawKernel)
    (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) : ℂ :=
  jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) d.family *
    (sourceRGCenteredVertexCumulant (q := d.pairs) (n := d.external) g d.family z
        ((d.family.words root).get i) ((d.family.words root).get l) 0 k *
      jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask K) z)

/-- Summing the actual signed terms over internal assignments costs
at most the weighted unpinned mass. The external sum ranges over
the complete retained labels and positions, with the momenta in the
centered subtraction fixed (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredColor_fiberSum_le_of_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ : ℝ)
    {s : ℝ} (hs : 0 < s) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (i l : Fin (d.family.words root).length) (k : Fin d.external → ℂ)
    (K : Fin (r + 1) → SourceRGRawKernel)
    (h : Summable (sourceRGCenteredColorMass g κ s d root i l k K)) :
    let Y := Fin d.external → JetLeg × (ℤ × ℤ)
    let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
    let T (y : Y) (z : Z) := sourceRGCenteredColorTerm g d root i l k K (Fin.append z y)
    let W (y : Y) := sourceAnchoredAreaWeight κ s 0 (fun f => (y f).2) *
      s ^ jetWordOrder (fun f => (y f).1) / (d.external.factorial : ℝ)
    (∀ y, Summable fun z => ‖T y z‖) ∧
      (Summable fun y => W y * ‖∑' z, T y z‖) ∧
      (∑' y, W y * ‖∑' z, T y z‖) ≤ ∑' z, sourceRGCenteredColorMass g κ s d root i l k K z := by
  intro Y Z T W
  let F := sourceRGCenteredColorMass g κ s d root i l k K
  let e := (Equiv.prodComm Y Z).trans
    (Fin.appendEquiv (α := JetLeg × (ℤ × ℤ)) (d.pairs + d.pairs) d.external)
  have hw (y : Y) : 0 < W y := by
    unfold W sourceAnchoredAreaWeight jetPositionWeight
    exact div_pos
      (mul_pos (mul_pos (inv_pos.mpr (pow_pos hs _)) (Real.exp_pos _)) (pow_pos hs _))
      (by positivity)
  have he (y : Y) (z : Z) : F (e (y, z)) = W y * ‖T y z‖ := by
    change F (Fin.append z y) = _
    unfold F sourceRGCenteredColorMass W T sourceRGCenteredColorTerm
    have hret (f : Fin d.external) :
        Fin.append z y (sourceRetainedBlock d.pairs d.external f) = y f := by
      change Fin.append z y (Fin.natAdd (d.pairs + d.pairs) f) = y f
      simp only [Fin.append_right]
    simp only [hret]
    ring
  have hp : Summable (F ∘ e) := e.summable_iff.mpr h
  have hf (y : Y) : Summable (fun z : Z => W y * ‖T y z‖) :=
    (hp.prod_factor y).congr (he y)
  have ht (y : Y) : Summable (fun z : Z => ‖T y z‖) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ (hw y).ne', one_mul] using
      (hf y).mul_left (W y)⁻¹
  have hsum (y : Y) : (∑' z : Z, (F ∘ e) (y, z)) = W y * ∑' z, ‖T y z‖ :=
    (tsum_congr (he y)).trans tsum_mul_left
  have hm : Summable (fun y : Y => W y * ∑' z, ‖T y z‖) := hp.prod.congr hsum
  have hle (y : Y) : W y * ‖∑' z, T y z‖ ≤ W y * ∑' z, ‖T y z‖ :=
    mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (ht y)) (hw y).le
  have hnorm := hm.of_nonneg_of_le (fun y => mul_nonneg (hw y).le (norm_nonneg _)) hle
  exact ⟨ht, hnorm, (hnorm.tsum_le_tsum hle hm).trans_eq
    ((tsum_congr hsum).symm.trans (hp.tsum_prod.symm.trans (e.tsum_eq F)))⟩

end TiltedIsing.Impl.RG
