-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksAbsoluteContraction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPatternProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacedLine
public import TiltedIsing.Impl.RG.FirstTreesPatternRooting
import Mathlib.Tactic

/-! # Domination of actual placed cumulants by their child patterns -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

/-- The placed field or vacuum row uses the same anchored support and
the same source allocation factorial as the signed correction. -/
theorem correctionPlacedRow_le_pattern
    [LinearOrder FieldOccurrence]
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a₀ c₀ a c D : Pos) {R ρ : ℝ≥0}
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a₀ c₀ R < ⊤)
    {κ s c₁ g : ℝ} (G : JetKernelTreeShellControl (pairing T) κ s c₁ g)
    (hs₁ : s ≤ 1) (hD : 4 * max 1 c.val * max 1 (Real.sqrt g) ≤ D.val)
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (heven : ∀ v, Even (f.words v).length)
    (z : Fin (q+q) → JetLeg × Pt) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (l : SourceWord) (owner : Fin l.length → Fin (r+1))
    (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞) (hk : ∀ u v, k u v = k v u)
    (hC : ∀ i j : Fin q,
      let b := z (Fin.castAdd q i)
      let w := z (Fin.natAdd q j)
      ENNReal.ofReal (‖(pairing T).value b w‖ *
        Real.exp (2*a.val*occurrenceEdgeCost (correctionSite b).1 (correctionSite w).1)) ≤
          k (correctionSite b).1 (correctionSite w).1) (root : FieldOccurrence) :
    let y := jetKernelOneStepOccurrences z α x
    let p : Fin (r+1) → CorrectionPattern := fun i =>
      ⟨(f.words i).length, y ∘ (f.words i).get, counts (subword l owner i).get⟩
    let U := firstBulkSourceMarkedSupport
      (Finset.univ.image fun i => (correctionSite (α i, x i)).1) (counts l.get)
    let P := jetKernelOneStepInputProduct f
      (fun v b u => input T (subword l owner v) (f.words v).length b u) y
    let C := jetKernelOneStepCovariance (pairing T).value z
    let μ := (↑(List.ofFn fun i => (owner i, l.get i)) :
      Multiset (Fin (r+1) × CoefficientRgEdge)).toFinsupp
    let k' (u v) := (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k u v)
    (if root ∈ U then ENNReal.ofReal
      (‖jetKernelOneStepDatumNormalization f * ((sourceAllocationFactor owner : ℂ) *
        (P * renormalizedVertexCumulant f C))‖ * (c.val^n / n.factorial) *
          (ρ : ℝ)^l.length * Real.exp (a.val * anchoredTreeLength U) *
          (∏ i, (4 : ℝ)^(f.words i).length)) else 0) ≤
      if root ∈ Finset.univ.biUnion (correctionPatternSupport ∘ p) then
        ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (l.length.factorial : ℝ)) *
          firstTreePatternTupleWeight correctionPatternSupport (correctionPatternActivity T
            ⟨2*a.val, by positivity [a.property]⟩ D ρ) k' p else 0 := by
  intro y p U P C μ k'
  by_cases hroot : root ∈ U
  · have hcover : root ∈ Finset.univ.biUnion (correctionPatternSupport ∘ p) := by
      apply correctionOutputSupport_subset f y l owner (Fin.natAdd (q+q))
      simpa only [U, y, jetKernelOneStepOccurrences, Fin.append_right] using hroot
    rw [if_pos hroot, if_pos hcover]
    let E := Real.exp (a.val * anchoredTreeLength U)
    let N := jetKernelOneStepDatumNormalization f
    let A := (sourceAllocationFactor owner : ℂ)
    let V := ∏ i, ‖correctionChildCoefficient T (p i).2.2 (p i).1 (p i).2.1‖
    let S := (∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (l.length.factorial : ℝ)
    let B := c.val^n / n.factorial * (ρ : ℝ)^l.length * (∏ i, (4 : ℝ)^(f.words i).length)
    let H := ∏ i, Real.exp (2*a.val*anchoredTreeLength (correctionPatternSupport (p i)))
    let L := ∑ V : {V : Finset (ForestPair (Fin (r+1))) // V ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge k'
        (correctionPatternSupport (p (firstTreeLabelledParent V j)))
        (correctionPatternSupport (p j.succ))
    have hB : 0 ≤ B := by dsimp [B]; positivity [c.property]
    have hAP : ‖A‖ * ‖P‖ = S * V := by
      have h := congrArg norm (allocatedInputProduct_eq_monomial T a₀ c₀ R hR hW f l owner y)
      simpa only [A, P, S, V, p, μ, norm_mul, norm_div, norm_prod, norm_natCast] using h
    have hrow : ENNReal.ofReal (‖P * renormalizedVertexCumulant f C‖ * E) ≤
        ‖P‖ₑ * ENNReal.ofReal ((g*s)^(q-r) * H) * L := by
      apply le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (placedCumulant_norm_le_bbf f heven C P) (Real.exp_nonneg _)))
      simpa only [E, H, L, k', p, correctionPatternSupport, correctionChildSupport, y, U, P, C,
        Function.comp_apply, correctionSupportEdge_expanded, ← Finset.sum_mul] using
        (correctionBBF_le_placedSupports T a₀ c₀ R hR hW G hs₁ a.property.le f z α x l owner
          k hk hC ⟨root, hroot⟩)
    have hw : 0 ≤ ‖N‖ * ‖A‖ * B := by positivity
    have hg := G.gram_pos.le
    have hs := G.scale_pos.le
    have hcoeff :
        ‖N‖ * ‖A‖ * B * ‖P‖ * ((g*s)^(q-r) * H) =
          S * (c.val^n * (g*s)^(q-r) * (∏ i, (4 : ℝ)^(f.words i).length) *
            (∏ i, ‖correctionChildCoefficient T (p i).2.2 (p i).1 (p i).2.1‖ /
              (f.words i).length.factorial * Real.exp (2*a.val*anchoredTreeLength (correctionPatternSupport (p i)))) *
            (ρ : ℝ)^l.length) := by
      have hnorm := correctionNormalization_norm_div_factorial f
      change ‖N‖ / (n.factorial : ℝ) = _ at hnorm
      calc
        _ = (‖A‖ * ‖P‖) * (‖N‖ / (n.factorial : ℝ)) *
            (c.val^n * (g*s)^(q-r) * (∏ i, (4 : ℝ)^(f.words i).length) * H * (ρ : ℝ)^l.length) := by
          dsimp only [B]
          ring
        _ = _ := by
          rw [hAP, hnorm]
          dsimp only [V, H]
          simp only [div_eq_mul_inv, Finset.prod_mul_distrib]
          ring
    calc
      _ = ENNReal.ofReal (‖N‖ * ‖A‖ * B) *
            ENNReal.ofReal (‖P * renormalizedVertexCumulant f C‖ * E) := by
        rw [← ENNReal.ofReal_mul hw]
        simp only [N, A, B, E, norm_mul]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (‖N‖ * ‖A‖ * B) *
            (‖P‖ₑ * ENNReal.ofReal ((g*s)^(q-r) * H) * L) :=
        mul_le_mul_of_nonneg_left hrow bot_le
      _ ≤ _ := by
        rw [← ofReal_norm, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (mul_nonneg hw (norm_nonneg _)), hcoeff]
        rw [ENNReal.ofReal_mul (by dsimp [S]; positivity)]
        simp only [firstTreePatternTupleWeight, firstTreePatternUnrootedTerm, ← Finset.mul_sum, L,
          ← mul_assoc]
        gcongr
        exact correctionPattern_product_le T ⟨2*a.val, by positivity [a.property]⟩ c D ρ
          hs hs₁ hg hD f l owner y
  · simp only [ite_eq_right hroot, zero_le]

end TiltedIsing.Impl.RG.P188
