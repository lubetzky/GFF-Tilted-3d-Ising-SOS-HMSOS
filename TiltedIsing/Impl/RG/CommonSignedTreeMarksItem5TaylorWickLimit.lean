-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegular

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteAssembly
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Identification of a moving regular colour with its production limit -/

public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem tendsto_finiteContraction_of_dominated {ι : Type*} {L : Filter ι}
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (Z : ι → Finset (Fin (q + q) → JetLeg × Pt)) (hZ : Tendsto Z L atTop)
    (KF : ι → (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Pt) → ℂ)
    (hK : ∀ i l x, Tendsto (fun F => KF F i l x) L (𝓝 (K i l x)))
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (B : (Fin (q + q) → JetLeg × Pt) → ℝ) (hB : Summable B) (hB₀ : ∀ z, 0 ≤ B z)
    (hdom : ∀ᶠ F in L, ∀ z ∈ Z F,
      ‖jetKernelOneStepInputProduct a (KF F) (jetKernelOneStepOccurrences z l x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)‖ ≤ B z) :
    Tendsto (fun F => jetKernelOneStepFiniteContraction a g (Z F) (KF F) l x) L
      (𝓝 (jetKernelOneStepContraction a g K l x)) := by
  let row (A : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ) (z : Fin (q + q) → JetLeg × Pt) :=
    jetKernelOneStepInputProduct a A (jetKernelOneStepOccurrences z l x) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)
  let f F := (↑(Z F) : Set _).indicator (row (KF F))
  have hf (z : Fin (q + q) → JetLeg × Pt) : Tendsto (fun F => f F z) L (𝓝 (row K z)) := by
    have hrow : Tendsto (fun F => row (KF F) z) L (𝓝 (row K z)) := by
      simp only [row, jetKernelOneStepInputProduct]
      exact (tendsto_finsetProd Finset.univ fun i _ => hK i _ _).mul tendsto_const_nhds
    refine hrow.congr' ?_
    filter_upwards [tendsto_atTop.mp hZ {z}] with F hF
    exact (Set.indicator_of_mem (show z ∈ (↑(Z F) : Set _) from hF (Finset.mem_singleton_self z)) _).symm
  have hbound : ∀ᶠ F in L, ∀ z, ‖f F z‖ ≤ B z := by
    filter_upwards [hdom] with F hF z
    by_cases hz : z ∈ Z F
    · rw [show f F z = row (KF F) z from Set.indicator_of_mem (show z ∈ (↑(Z F) : Set _) from hz) _]
      exact hF z hz
    · rw [show f F z = 0 from Set.indicator_of_notMem (show z ∉ (↑(Z F) : Set _) from hz) _, norm_zero]
      exact hB₀ z
  refine (tendsto_tsum_of_dominated_convergence hB hf hbound).congr fun F => ?_
  rw [jetKernelOneStepFiniteContraction_apply, sum_eq_tsum_indicator]

/-- A single regular colour on common expanding center windows
converges to its literal production colour contraction. The finite
exterior and source-allocation sums keep their original factorials.
The assumption is absolute domination of the selected center rows. -/
theorem item5_regularColor_tendsto_production_of_dominated
    {ι : Type*} {L : Filter ι} {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (g : JetKernelOneStepPairingData p)
    (Z : ι → Finset (Fin (d.pairs + d.pairs) → JetLeg × Pt)) (hZ : Tendsto Z L atTop)
    (UF : ι → SourceWord → Raw) (U : SourceWord → Raw) (e : SourceWord)
    (hU : ∀ f n l x, Tendsto (fun F => UF F f n l x) L (𝓝 (U f n l x)))
    (l : Fin d.external → JetLeg) (x : Fin d.external → Pt)
    (B : (Fin e.length → Fin (r + 1)) → Equiv.Perm (Fin d.external) →
      (Fin (d.pairs + d.pairs) → JetLeg × Pt) → ℝ)
    (hB : ∀ owner π, Summable (B owner π)) (hB₀ : ∀ owner π z, 0 ≤ B owner π z)
    (hdom : ∀ (owner : Fin e.length → Fin (r + 1)) (π : Equiv.Perm (Fin d.external)),
      ∀ᶠ F in L, ∀ z ∈ Z F,
      ‖jetKernelOneStepInputProduct d.family
          (sourceRGRawMaskedInput d.family d.mask (fun i => UF F (subword e owner i)))
          (jetKernelOneStepOccurrences z (l ∘ π) (x ∘ π)) *
        renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z)‖ ≤ B owner π z) :
    Tendsto (fun F => jetKernelOneStepAlternating
      (item5CenteredContraction d.family d.mask (Z F) e g.value (fun _ => {.regular})
        (fun f _ _ => ⟨UF F f, none⟩)) l x) L
      (𝓝 (((r + 1).factorial : ℂ)⁻¹ * allocate e U
        (fun K => sourceRGRawColorContraction g (r + 1) d K d.external l x))) := by
  let K (W : SourceWord → Raw) (owner : Fin e.length → Fin (r + 1)) :=
    sourceRGRawMaskedInput d.family d.mask (fun i => W (subword e owner i))
  have hK (owner : Fin e.length → Fin (r + 1)) (i : Fin (r + 1)) (a x) :
      Tendsto (fun F => K (UF F) owner i a x) L (𝓝 (K U owner i a x)) := by
    simp only [K, sourceRGRawMaskedInput]
    split
    · exact hU _ _ _ _
    · exact tendsto_const_nhds
  have hlim (owner : Fin e.length → Fin (r + 1)) (π : Equiv.Perm (Fin d.external)) :=
    tendsto_finiteContraction_of_dominated d.family g.value Z hZ (fun F => K (UF F) owner)
      (K U owner) (hK owner) (l ∘ π) (x ∘ π) (B owner π) (hB owner π) (hB₀ owner π)
      (hdom owner π)
  let arity : ℂ := ((r + 1).factorial : ℂ)⁻¹
  let normalization := jetKernelOneStepDatumNormalization d.family
  let exterior (π : Equiv.Perm (Fin d.external)) : ℂ :=
    (d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)
  let finite (owner : Fin e.length → Fin (r + 1)) (F : ι) :=
    jetKernelOneStepAlternating (fun a y =>
      arity * normalization * jetKernelOneStepFiniteContraction d.family g.value (Z F)
        (K (UF F) owner) a y) l x
  let production (owner : Fin e.length → Fin (r + 1)) :=
    sourceRGRawColorContraction g (r + 1) d (fun i => U (subword e owner i)) d.external l x
  have hprod (owner : Fin e.length → Fin (r + 1)) :
      production owner = jetKernelOneStepAlternatingContraction d.family g.value (K U owner) l x := by
    change sourceRGRawSector (n := d.external)
      (jetKernelOneStepAlternatingContraction d.family g.value (K U owner)) d.external l x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
    rfl
  have hcolor (owner : Fin e.length → Fin (r + 1)) :
      Tendsto (finite owner) L (𝓝 (arity * production owner)) := by
    let w (π : Equiv.Perm (Fin d.external)) := arity * exterior π * normalization
    have hsum := tendsto_finsetSum Finset.univ fun π _ =>
      (tendsto_const_nhds (x := w π)).mul (hlim owner π)
    have htarget : (∑ π, w π *
        jetKernelOneStepContraction d.family g.value (K U owner) (l ∘ π) (x ∘ π)) =
        arity * production owner := by
      simp only [hprod, jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
        jetKernelOneStepNormalizedContraction, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      change w π * _ = _
      unfold w exterior normalization K
      ac_rfl
    rw [htarget] at hsum
    refine hsum.congr fun F => ?_
    simp only [finite, jetKernelOneStepAlternating, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    unfold w exterior
    ac_rfl
  let allocation (owner : Fin e.length → Fin (r + 1)) : ℂ :=
    ∏ i, ((subword e owner i).length.factorial : ℂ)
  let eNorm : ℂ := (e.length.factorial : ℂ)⁻¹
  have hsum := (tendsto_const_nhds (x := eNorm)).mul
    (tendsto_finsetSum Finset.univ fun owner _ =>
      (tendsto_const_nhds (x := allocation owner)).mul (hcolor owner))
  have htarget : eNorm * (∑ owner, allocation owner * (arity * production owner)) =
      arity * allocate e U
        (fun K => sourceRGRawColorContraction g (r + 1) d K d.external l x) := by
    simp only [allocate, Finset.mul_sum, eNorm, allocation, production]
    apply Finset.sum_congr rfl
    intro owner _
    ac_rfl
  rw [htarget] at hsum
  have heven (i : Fin (r + 1)) : Even (d.family.words i).length := by
    rw [d.length]
    exact d.even i
  refine hsum.congr fun F => ?_
  have hreg := item5_centeredContraction_regular d.family heven d.mask (Z F) e g.value
    (fun f _ => UF F f) l x
  rw [hreg]
  rfl

end TiltedIsing.Impl.RG.Packet3
