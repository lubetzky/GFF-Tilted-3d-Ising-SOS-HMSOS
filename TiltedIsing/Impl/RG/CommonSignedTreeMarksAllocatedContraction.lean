-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksMaskedMass
import Mathlib.Tactic

/-! # Absolute mass of one allocated normalized contraction -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

/-- For the actual masked contraction at one retained placement, the
absolute coefficient is dominated by its positive placed pattern
sum, with the degree reserve charged once. -/
theorem correctionAllocatedContraction_le
    [LinearOrder FieldOccurrence]
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a₀ c₀ a c D : Pos) {R ρ : ℝ≥0}
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a₀ c₀ R < ⊤)
    {κ s c₁ g : ℝ} (G : JetKernelTreeShellControl (pairing T) κ s c₁ g)
    (hs₁ : s ≤ 1) (hD : 4 * max 1 c.val * max 1 (Real.sqrt g) ≤ D.val)
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (heven : ∀ v, Even (f.words v).length)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (l : SourceWord) (owner : Fin l.length → Fin (r+1))
    (mask : (v : Fin (r+1)) → (Fin (f.words v).length → JetLeg) → Prop)
    (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞) (hk : ∀ u v, k u v = k v u)
    (hC : ∀ b w : JetLeg × Pt,
      ENNReal.ofReal (‖(pairing T).value b w‖ *
        Real.exp (2*a.val*occurrenceEdgeCost (correctionSite b).1 (correctionSite w).1)) ≤
          k (correctionSite b).1 (correctionSite w).1)
    (root : FieldOccurrence)
    (hinner : (firstBulkSourceMarkedSupport (Finset.univ.image
        fun i => (correctionSite (α i, x i)).1) (counts l.get)).Nonempty →
      Summable (fun z : Fin (q+q) → JetLeg × Pt =>
        ‖jetKernelOneStepInputProduct f
          (sourceRGRawMaskedInput f mask (fun v => input T (subword l owner v)))
          (jetKernelOneStepOccurrences z α x) *
          renormalizedVertexCumulant f (jetKernelOneStepCovariance (pairing T).value z)‖)) :
    let U := firstBulkSourceMarkedSupport
      (Finset.univ.image fun i => (correctionSite (α i, x i)).1) (counts l.get)
    let p (z : Fin (q+q) → JetLeg × Pt) (i : Fin (r+1)) : CorrectionPattern :=
      ⟨(f.words i).length, jetKernelOneStepOccurrences z α x ∘ (f.words i).get,
        counts (subword l owner i).get⟩
    let μ := (↑(List.ofFn fun i => (owner i, l.get i)) :
      Multiset (Fin (r+1) × CoefficientRgEdge)).toFinsupp
    let k' (u v) := (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k u v)
    (if root ∈ U then ENNReal.ofReal (‖(sourceAllocationFactor owner : ℂ) *
        jetKernelOneStepNormalizedContraction f (pairing T).value
          (sourceRGRawMaskedInput f mask (fun v => input T (subword l owner v))) α x‖ *
        (c.val^n / n.factorial) * (ρ : ℝ)^l.length * Real.exp (a.val * anchoredTreeLength U) *
        (∏ i, (4 : ℝ)^(f.words i).length)) else 0) ≤
      ∑' z, if root ∈ Finset.univ.biUnion (correctionPatternSupport ∘ p z) then
        ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (l.length.factorial : ℝ)) *
          firstTreePatternTupleWeight correctionPatternSupport
            (correctionPatternActivity T ⟨2*a.val, by positivity [a.property]⟩ D ρ) k' (p z) else 0 := by
  intro U p μ k'
  by_cases hr : root ∈ U
  · rw [ite_eq_left hr]
    let weight := (c.val^n / (n.factorial : ℝ)) * (ρ : ℝ)^l.length *
      Real.exp (a.val * anchoredTreeLength U) * (∏ i, (4 : ℝ)^(f.words i).length)
    have hw : 0 ≤ weight := by dsimp only [weight]; positivity [c.property]
    have h := correctionMaskedContraction_mass_le (pairing T) f
      (fun v => input T (subword l owner v)) mask α x
      (sourceAllocationFactor owner : ℂ) hw (hinner ⟨root, hr⟩)
    refine le_trans ?_ (le_trans h (ENNReal.tsum_le_tsum fun z => ?_))
    · simp only [weight]
      apply le_of_eq
      congr 1
      ring
    · have hp := correctionPlacedRow_le_pattern T a₀ c₀ a c D (ρ := ρ) hR hW G hs₁ hD
        f heven z α x l owner k hk (fun _ _ => hC _ _) root
      dsimp only at hp
      rw [ite_eq_left hr] at hp
      convert hp using 1
      simp only [weight, mul_left_comm (sourceAllocationFactor owner : ℂ)]
      congr 1
      ring
  · simp only [ite_eq_right hr, zero_le]

end TiltedIsing.Impl.RG.P188
