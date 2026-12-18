-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryDatum

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Canonical unary mass before the sourced exterior average -/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The inherited centered unary contribution at a canonical field
datum and a fixed positive source word, using the original cutoff. -/
noncomputable def item5SourceUnaryRow {D : KernelChart} {j : ℕ}
    (e : SourceWord) (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (d : JetKernelOneStepCanonicalSelfIndex) (l : Fin d.datum.external → JetLeg)
    (x : Fin d.datum.external → Pt) : ENNReal :=
  let a := d.datum
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  ∑ v ∈ Item5CenteredAddress.window (a := a.family) (e := e)
    ((F.1.lattice j).internalAt x a.pairs) (Item5CenteredState.selection D j),
      (v.addressChildren (D := D) H H Γ Γ a.mask g.value g.value l x old new marked).cutoffMass F w

/-- The outgoing canonical unary sum is bounded by the incoming
allocated-child sum at the same source word and cutoff. The field
weights absorb the self-contraction count and the source order gives an
additional dyadic gain. -/
theorem item5_sourceUnaryMass_le {D : KernelChart} {j : ℕ}
    (e : SourceWord) (he : e ≠ [])
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {g : JetKernelOneStepPairingData D.p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 ≤ κ) (hb : 0 < b)
    (hζ : 1 + KernelChart.z H ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + KernelChart.z H‖) + Real.sqrt cΓ / b ≤ 4 / 5)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let ζ := 1 + KernelChart.z H
    let Q := item5SourceUnaryRow e H Γ (rescalePairing g ζ) old new marked F τ keep
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let R (slot : Item5RemainderSlot) := (marked slot).cutoffMass F w
    let degreeWeight (n : ℕ) (t : ℝ) := ENNReal.ofReal
      (b ^ n * t ^ (-engineeringDimension n e.length) / n.factorial)
    (∑' n : ℕ, ∑' l : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → Pt,
      degreeWeight (n + 2) (s / 2) *
        ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
        ∑ d ∈ (F.1.lattice j).self (n + 2),
          Q d.val (l ∘ Fin.cast d.property) (x ∘ Fin.cast d.property)) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ e.length * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)) *
        ∑' n : ℕ, degreeWeight (n + 2) s * ∑' l : Fin (n + 2) → JetLeg,
          item5SourceSlice R κ s e (n + 2) l := by
  intro ζ Q w R degreeWeight
  let α := 1 / Real.sqrt (2 * ‖ζ‖)
  let lam := Real.sqrt cΓ / b
  let M := (2 : ℝ)⁻¹ ^ e.length
  have S' := rescalePairing_shellControl S ζ ‖ζ‖ (norm_pos_iff.mpr hζ) le_rfl
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL (d : JetKernelOneStepCanonicalSelfIndex) :
      0 ≤ 4 * α ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2) := by
    dsimp only [α, lam]
    positivity
  let J (d : JetKernelOneStepCanonicalSelfIndex) :=
    ENNReal.ofReal (4 * α ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2)) *
      degreeWeight (d.1 + 2) s *
      (∑' l : Fin (d.1 + 2) → JetLeg,
        if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then
          item5SourceSlice R κ s e (d.1 + 2) l else 0)
  have hscale : 4 * jetKernelOneStepSelfConstant * lam ^ 2 =
      4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2 := by
    dsimp only [lam]
    rw [div_pow, Real.sq_sqrt S.gram_pos.le]
    ring
  rw [← hscale, ENNReal.ofReal_mul hM, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right
    (item5_sourceUnary_colorSlice_le (fun n => item5SourceSlice R κ s e (n + 2))
      (fun n => degreeWeight (n + 2) s) α lam (by dsimp [α]; positivity)
      (by dsimp [lam]; positivity) hreserve) _)
  let Data (n : ℕ) := {d : JetKernelOneStepCanonicalSelfIndex // d.datum.external = n + 2}
  let T (n : ℕ) (d : Data n) (l : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :=
    degreeWeight (n + 2) (s / 2) *
      ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      Q d.val (l ∘ Fin.cast d.property) (x ∘ Fin.cast d.property)
  have hpoint (n : ℕ) (v : Data n) : (∑' l, ∑' x, T n v l x) ≤ ENNReal.ofReal M * J v.val := by
    obtain ⟨d, hd⟩ := v
    have hreindex {k n : ℕ} (he : k = n)
        (K : (Fin k → JetLeg) → (Fin k → Pt) → ENNReal) :
        (∑' l : Fin n → JetLeg, ∑' x : Fin n → Pt,
          degreeWeight n (s / 2) *
            ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
            K (l ∘ Fin.cast he) (x ∘ Fin.cast he)) =
        ∑' l : Fin k → JetLeg, ∑' x : Fin k → Pt,
          degreeWeight k (s / 2) *
            ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
            K l x := by
      subst n
      simp
    dsimp only [T]
    rw [hreindex hd (Q d)]
    let W := degreeWeight d.datum.external (s / 2)
    have hsum :
      (∑' l : Fin d.datum.external → JetLeg, ∑' x : Fin d.datum.external → Pt,
        W * ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
        Q d l x) ≤ W * (ENNReal.ofReal
          (‖jetKernelOneStepDatumNormalization d.datum.family‖ *
            (‖ζ‖ * cΓ * s) ^ d.datum.pairs * ‖ζ⁻¹ ^ ((d.1 + 2) / 2)‖) *
          ∑' l : Fin (d.1 + 2) → JetLeg,
            if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then
              item5SourceSlice R κ s e (d.1 + 2) l else 0) := by
      calc
        _ = W * (∑' l : Fin d.datum.external → JetLeg, ∑' x : Fin d.datum.external → Pt,
            ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
            Q d l x) := by simp only [ENNReal.tsum_mul_left, mul_assoc]
        _ ≤ _ := mul_le_mul_right (item5_sourceUnaryDatum_le d e he H Γ S' hκ
          old new marked F τ keep) _
    refine hsum.trans_eq ?_
    have hcalc := item5_sourceUnary_datum_engineering d ζ hζ hb S.scale_pos S.gram_pos e.length
    dsimp only at hcalc
    unfold W degreeWeight J
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity [S.scale_pos]),
      hcalc,
      ENNReal.ofReal_mul (by positivity [hM, hL d])]
    change ENNReal.ofReal (M * 4 * α ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2)) * _ * _ = _
    have hgroup : M * 4 * α ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2) =
        M * (4 * α ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2)) := by ring
    rw [hgroup, ENNReal.ofReal_mul hM]
    dsimp only [degreeWeight]
    ac_rfl
  have hInject : Function.Injective (fun u : Σ n : ℕ, Data n => u.2.val) := by
    rintro ⟨n, d⟩ ⟨k, e⟩ heq
    have hnk := d.property.symm.trans ((congrArg (fun t => t.datum.external) heq).trans e.property)
    have hn : n = k := by omega
    subst k
    exact congrArg (Sigma.mk n) (Subtype.ext heq)
  calc
    _ ≤ ∑' n, ∑' l, ∑' x, ∑' d : Data n, T n d l x := by
      refine ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum fun l =>
        ENNReal.tsum_le_tsum fun x => ?_)
      rw [Finset.mul_sum]
      exact ENNReal.sum_le_tsum _
    _ = ∑' n, ∑' d : Data n, ∑' l, ∑' x, T n d l x := by
      apply tsum_congr
      intro n
      simp_rw [ENNReal.tsum_comm (f := fun x d => T n d _ x)]
      exact ENNReal.tsum_comm
    _ ≤ ∑' n, ∑' d : Data n, ENNReal.ofReal M * J d.val :=
      ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (hpoint n))
    _ ≤ _ := by
      simp_rw [ENNReal.tsum_mul_left]
      apply mul_le_mul_right
      exact (ENNReal.tsum_sigma' (f := fun u : Σ n, Data n => J u.2.val)).symm.le.trans
        (ENNReal.tsum_comp_le_tsum_of_injective hInject J)

end TiltedIsing.Impl.RG.Packet3
