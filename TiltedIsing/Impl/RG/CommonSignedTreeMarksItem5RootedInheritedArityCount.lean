-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedColorFactor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedNormalizedColorSum

import Mathlib.Tactic

/-! # Arity count of the normalized inherited branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Taylor allocation weight and source engineering gain of a fixed
ordered allocation. -/
@[expose] noncomputable def item5InheritedAllocationFactor {r : ℕ}
    (e : SourceWord) (owner : Fin e.length → Fin r) : ℝ :=
  ((2 : ℝ) ^ e.length)⁻¹ * ((e.length.factorial : ℝ)⁻¹ *
    ∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ))

/-- The normalized factor of one complete inherited channel, including
the exterior permutation average and the incoming ratio. -/
@[expose] noncomputable def item5InheritedColorFactor {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1)) (b s c₁ cΓ : ℝ) (ζ : ℂ) : ℝ :=
  let N := d.external
  let ord i := (item5AllocationSlots owner i).length
  let n i := (d.family.words i).length
  let g i := b ^ n i / (n i).factorial * s ^ (-engineeringDimension (n i) (ord i))
  let norm : ℂ := (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization d.family * ∏ i, ((ord i).factorial : ℂ)
  let W := b ^ N / N.factorial * (s / 2) ^ (-engineeringDimension N e.length)
  let G := (‖ζ‖ * cΓ * s) ^ (d.pairs - r) * (‖ζ‖ * c₁ / s) ^ r
  (N.factorial : ℝ)⁻¹ * W * ‖norm‖ * G * (∏ i, (g i)⁻¹) *
    ∏ i, ‖ζ⁻¹ ^ (n i / 2)‖

private theorem item5InheritedColorFactor_enormSum_le {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1))
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1))
    {b s c₁ cΓ : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let θ := Real.sqrt cΓ / b
    let lam := c₁ / cΓ
    let K := item5InheritedColorFactor d e owner b s c₁ cΓ ζ
    (∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family, ENNReal.ofReal K) ≤
      ENNReal.ofReal (item5InheritedAllocationFactor e owner) *
        ENNReal.ofReal (sineBranchWeight d a θ lam) := by
  intro a θ lam K
  have hK : 0 ≤ K := by unfold K item5InheritedColorFactor; positivity
  rcases isEmpty_or_nonempty (ChannelIx d.family) with empty | nonempty
  · let _ : IsEmpty (ChannelIx d.family) := empty
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, zero_le]
  have h₀ : ChannelIx d.family := Classical.choice nonempty
  let f (_ : Equiv.Perm (Fin d.external)) := ∑ _ : ChannelIx d.family, K
  have hf : ∀ π, 0 ≤ f π := fun _ => Finset.sum_nonneg fun _ _ => hK
  have hsum : (∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family, ENNReal.ofReal K) =
      ENNReal.ofReal (∑ π, f π) := by
    rw [ENNReal.ofReal_sum_of_nonneg (f := f) (fun π _ => hf π)]
    exact Finset.sum_congr rfl fun π _ =>
      (ENNReal.ofReal_sum_of_nonneg (f := fun _ : ChannelIx d.family => K)
        (fun _ _ => hK)).symm
  rw [hsum, ← ENNReal.ofReal_mul (by unfold item5InheritedAllocationFactor; positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact item5_rootedInherited_colorFactor_le d h₀ e owner ζ hb hs hc₁ hcΓ hζ

/-- Sum the normalized inherited factor over canonical colors, exterior
permutations and complete channels, for one fixed ordered source allocation
and one assignment of tagged and untagged child label masses. Each such
mass can come directly from a predecessor envelope, including a zero
tagged cap. -/
theorem item5_rootedInherited_arity_le_of_labelMass {r : ℕ} (hr : 2 ≤ r + 1)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1))
    {b s c₁ cΓ : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (A : (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (hfinite : ∀ i, (∑' n, ∑ l, A i n l) < ⊤) :
    (∑' d : JetKernelOneStepColorDatum (r + 1),
      (∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family,
        ENNReal.ofReal (item5InheritedColorFactor d e owner b s c₁ cΓ ζ)) *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0) ≤
      ENNReal.ofReal (item5InheritedAllocationFactor e owner) *
        (ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * r) * (c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, ∑' n, ∑ l, A i n l) := by
  let α := ENNReal.ofReal (item5InheritedAllocationFactor e owner)
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let θ := Real.sqrt cΓ / b
  let lam := c₁ / cΓ
  let L (d : JetKernelOneStepColorDatum (r + 1)) :=
    ∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family,
      ENNReal.ofReal (item5InheritedColorFactor d e owner b s c₁ cΓ ζ)
  let R (d : JetKernelOneStepColorDatum (r + 1)) :=
    ENNReal.ofReal (sineBranchWeight d a θ lam)
  let m (d : JetKernelOneStepColorDatum (r + 1)) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0
  have hpoint (d : JetKernelOneStepColorDatum (r + 1)) : L d ≤ α * R d :=
    item5InheritedColorFactor_enormSum_le d e owner ζ hb hs hc₁ hcΓ hζ
  have hmul (d : JetKernelOneStepColorDatum (r + 1)) :
      L d * m d ≤ (α * R d) * m d :=
    mul_le_mul_left (hpoint d) (m d)
  have hsum := ENNReal.tsum_le_tsum hmul
  let cap := ENNReal.ofReal
    (4 / (((r + 1 : ℕ) : ℝ) * r) * lam ^ r * (1 / 2 : ℝ) ^ (r + 1)) *
      ∏ i, ∑' n, ∑ l, A i n l
  have hcount : (∑' d, R d * m d) ≤ cap := by
    simpa only [Nat.add_sub_cancel] using
      item5_sineBranch_count_le_of_normalizedLabelMass hr (show 0 ≤ a by unfold a; positivity)
        (show 0 ≤ θ by unfold θ; positivity) (div_nonneg hc₁ hcΓ.le) hreserve A hfinite
  change (∑' d, L d * m d) ≤ α * cap
  calc
    _ ≤ ∑' d, (α * R d) * m d := hsum
    _ = α * ∑' d, R d * m d := by
      simp_rw [mul_assoc]
      exact ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right hcount α

end TiltedIsing.Impl.RG.Packet3
