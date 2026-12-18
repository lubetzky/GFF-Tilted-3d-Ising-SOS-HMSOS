-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSameTreePin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedImages
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAlternating

/-! # Ordered planar receiving words on the cutoff-zero native grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The independent planar patch coefficient at a first-leg-pinned receiving
coordinate. The nonroot image characters and the original correction-root
tag remain inside a single signed sum. -/
@[expose] noncomputable def uvFieldPlanarTaggedImageRow
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (K : ℕ → Raw) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[T]) : ℂ :=
  let phase := finiteVolumeBBFGridRowPhase Γ[T] (G.flavorTwist D)
  ∑' u : (Fin (j.1+1) → Γ[T]) × OrderedFieldRoot,
    (∏ h, phase (j.2.1 h.succ).1 (u.1 h)) *
      physicalT3NativeUVPlanarTaggedRoot g K k u.2 (j.1+2) j.2.1
        (Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ[T] _ (j.2.2,u.1)))

/-- An anchored chart row written in the ordered quotient-site gauge at
an absolute receiving word. The division undoes the exterior factorial.
The positions are taken relative to the first slot of this word, which
can change when the receiving word is permuted. -/
@[expose] noncomputable def uvFieldOrderedWordOfRow
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (row : FiniteVolumeJetIndex Γ[T] → ℂ)
    (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → Q[T]) : ℂ :=
  let q : Fin (n+1) → Q[T] := fun i => x i.succ - x 0
  row ⟨n,a,q⟩ * (∏ i, finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D)
    (a i.succ).1 (q i)) / ((n+2).factorial : ℂ)

/-- The ordered-word readback of the independent planar image sum. -/
@[expose] noncomputable def uvFieldPlanarTaggedOrderedWord
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (K : ℕ → Raw) (k n : ℕ)
    (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → Q[T]) : ℂ :=
  uvFieldOrderedWordOfRow G D (uvFieldPlanarTaggedImageRow G D g K k) n a x

/-- Extend the ordered-word readback by zero in degrees zero and one.
The receiving window only uses the positive exterior sectors of degree
at least two. -/
@[expose] noncomputable def uvFieldAbsoluteWordsOfRow
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (row : FiniteVolumeJetIndex Γ[T] → ℂ) :
    (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) → ℂ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | n+2, a, x => uvFieldOrderedWordOfRow G D row n a x

/-- Returning the ordered quotient words to the chart after the signed
permutation average is exactly the quotient alternating projection.
This compares a moved first leg with a newly pinned lift and retains
both gauges and the original factorial. -/
theorem uvFieldPinAlternating_absoluteWordsOfRow
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (row : FiniteVolumeJetIndex Γ[T] → ℂ)
    (j : FiniteVolumeJetIndex Γ[T]) :
    uvFieldPinAlternating G D (uvFieldAbsoluteWordsOfRow G D row) j =
      finiteVolumeBBFAlternatingRow Γ[T] (G.flavorTwist D) (fun a x => row ⟨j.1,a,x⟩)
        j.2.1 j.2.2 := by
  rcases j with ⟨n,a,x⟩
  let d : ℂ := ((n+2).factorial : ℂ)
  let P := Equiv.Perm (Fin (n+2))
  let γ (b : Fin (n+2) → JetLeg) (q : Fin (n+1) → Q[T]) :=
    ∏ i, finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D) (b i.succ).1 (q i)
  let z (σ : P) := finiteVolumeBBFReanchorPermutation σ x
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [uvFieldPinAlternating, physicalT3UVPinSiteCoefficient,
    physicalT3UVFieldAlternatingImageFibre, uvFieldAbsoluteWordsOfRow, uvFieldOrderedWordOfRow,
    finiteVolumeBBFAlternatingRow]
  change d * (d⁻¹ * ∑ σ : P, (σ.sign : ℂ) *
    (row ⟨n,a ∘ σ,z σ⟩ * γ (a ∘ σ) (z σ) / d)) / γ a x =
    d⁻¹ * ∑ σ : P, (σ.sign : ℂ) * (γ a x)⁻¹ *
      (γ (a ∘ σ) (z σ) * row ⟨n,a ∘ σ,z σ⟩)
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [div_eq_mul_inv]
  ring

end TiltedIsing.Impl.RG.Packet3
