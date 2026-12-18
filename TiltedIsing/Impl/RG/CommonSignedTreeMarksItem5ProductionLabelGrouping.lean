-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingWickField
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawPreparedSummability

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredProductionContraction

/-! # Signed production sums on complete field labels -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredState

private theorem tsum_selectedAddresses
    {O W A Z : Type} [Fintype O] [Fintype W]
    (S : O → Finset A) (C : O → ℂ) (row : O → W → A → Z → ℂ) :
    let f (i : Σ (_ : O) (_ : W), Z × A) :=
      if i.2.2.2 ∈ S i.1 then C i.1 * row i.1 i.2.1 i.2.2.2 i.2.2.1 else 0
    Summable f →
      (∑' i, f i) = ∑ o, C o * ∑ h, ∑ b ∈ S o, ∑' z, row o h b z := by
  classical
  intro f hs
  rw [hs.tsum_sigma, tsum_fintype]
  apply Finset.sum_congr rfl
  intro o _
  rw [(hs.sigma_factor o).tsum_sigma, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  let g (p : Z × A) := f ⟨o, h, p⟩
  have hg : Summable g := (hs.sigma_factor o).sigma_factor h
  change (∑' p, g p) = _
  rw [← (Equiv.prodComm A Z).tsum_eq g]
  have hswap : Summable (fun p : A × Z => g p.swap) := hg.prod_symm
  change (∑' p : A × Z, g p.swap) = _
  rw [hswap.tsum_prod, Finset.mul_sum]
  have hinner (b : A) :
      (∑' z, g (z, b)) = if b ∈ S o then C o * ∑' z, row o h b z else 0 := by
    by_cases hb : b ∈ S o
    · simp only [g, f, ite_eq_left hb, tsum_mul_left]
    · simp only [g, f, ite_eq_right hb, tsum_zero]
  change (∑' b, ∑' z, g (z, b)) = _
  simp only [hinner]
  rw [tsum_eq_sum (s := S o)]
  · exact Finset.sum_congr rfl (fun b hb => ite_eq_left hb)
  · exact fun b hb => ite_eq_right hb

/-- Group the absolutely summable addresses of one retained color by
ordered allocation, Wick history and component tuple. The inner sum
uses the complete signed Wick row at its original center. -/
theorem tsum_centeredAddresses_eq_sum_centers
    {D : KernelChart} {j r q n : ℕ}
    (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let S (owner : Fin e.length → Fin (r + 1)) :=
      Finset.univ.pi (fun i => selection D j (subword e owner i))
    let C (owner : Fin e.length → Fin (r + 1)) :=
      (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
        jetKernelOneStepDatumNormalization d *
        (∏ i, ((subword e owner i).length.factorial : ℂ))
    let row (owner : Fin e.length → Fin (r + 1)) (h : ChannelIx d)
        (b : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent)
        (z : Fin (q + q) → JetLeg × Pt) :=
      item5CenteredRow d h mask g
        (fun i => V.component H Γ (subword e owner i) (b i (Finset.mem_univ i)))
        (jetKernelOneStepOccurrences z l x)
    let f (i : Item5CenteredUnmarkedAddress d e) :=
      if i.2.2.2 ∈ S i.1 then
        i.coefficient mask g (fun f _ => V.component H Γ f) l x else 0
    Summable f →
      (∑' i, f i) = ∑ owner, C owner * ∑ h : ChannelIx d, ∑ b ∈ S owner, ∑' z, row owner h b z := by
  intro S C row f hs
  simpa only [f, Item5CenteredUnmarkedAddress.coefficient, C, row] using
    (tsum_selectedAddresses S C row (by
      simpa only [f, Item5CenteredUnmarkedAddress.coefficient, C, row] using hs))

end TiltedIsing.Impl.RG.Packet3.Item5CenteredState
