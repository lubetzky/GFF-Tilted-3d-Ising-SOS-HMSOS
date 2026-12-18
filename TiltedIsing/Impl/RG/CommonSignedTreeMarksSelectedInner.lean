-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelectedPatternBound
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFixedPlacement
import Mathlib.Tactic

/-! # Certified inner sums on the common physical selection -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3 Weak51
open scoped Classical ENNReal NNReal BigOperators

local instance p188InnerFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The selected positive-radius bound certifies all internal-label
sums meeting an external field or a source. The colour mask is the
literal one on the complete placed children. -/
theorem correctionSelectedInner_summable_of_packet4
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support κF κG Ci Cg Co c D : Pos}
    (S : Selection F W support) {R : ℝ≥0} (hR : 0 < R) (hP : Packet4 S κF R)
    (hD : 2 * D.val * Real.exp 1 ≤ 16 / S.ε.val)
    (hc : 4 * max 1 c.val * max 1 (Real.sqrt Cg.val) ≤ D.val)
    (hs : S.s.val ≤ 1)
    (hPair : Along S fun _ T =>
      let s := infraredScale T.outer.shell 0
      Nonempty (JetKernelTreeShellControl (pairing T) κG.val s Ci.val Cg.val) ∧
        ∀ b w : JetLeg × Pt, ‖(pairing T).value b w‖ *
          jetKernelOneStepLineWeight κG.val s (b.2 - w.2) ≤
          Co.val * s^(1 + (b.1.2.order + w.1.2.order))) :
    Along S fun _ T =>
      ∀ {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)),
      (∀ v, Even (f.words v).length) →
      ∀ (α : Fin n → JetLeg) (x : Fin n → Pt) (l : SourceWord)
        (owner : Fin l.length → Fin (r+1))
        (mask : (v : Fin (r+1)) → (Fin (f.words v).length → JetLeg) → Prop),
        (firstBulkSourceMarkedSupport (Finset.univ.image
          fun i => (correctionSite (α i, x i)).1) (counts l.get)).Nonempty →
        Summable (fun z : Fin (q+q) → JetLeg × Pt =>
          ‖jetKernelOneStepInputProduct f
              (sourceRGRawMaskedInput f mask (fun v => input T (subword l owner v)))
              (jetKernelOneStepOccurrences z α x) *
            renormalizedVertexCumulant f (jetKernelOneStepCovariance (pairing T).value z)‖) := by
  obtain ⟨a, A, ρ, k, -, hρ, -, hk, hK⟩ :=
    correctionSelectedPattern_bound_of_packet4 S hR hP hD hs hPair
  obtain ⟨_, M, U, X, L, hSeed⟩ := hP
  filter_upwards [hPair, hSeed, hK] with β hPair hSeed hK
  intro ht t i sites r q n f heven α x l owner mask hSupport
  let T := run S β ht t i sites
  obtain ⟨root, hr⟩ := hSupport
  obtain ⟨G⟩ := (hPair ht t i sites).1
  have hsT : infraredScale T.outer.shell 0 ≤ 1 := by
    have hscale : T.outer.shell.dStar.val = S.s.val :=
      congrArg Subtype.val (S.P.chart i T.parameter).1
    simpa only [infraredScale, pow_zero, div_one, hscale] using hs
  have hW : firstBulkSourceMarkedNorm T.bulk S.a T.fieldWeight R < ⊤ :=
    (((hSeed ht t i sites).2.2.2.2.2.1) R le_rfl).trans_lt ENNReal.ofReal_lt_top
  have hsum := ((hK ht t i sites).2 ρ le_rfl root).trans_lt ENNReal.ofReal_lt_top
  have hfin := (ENNReal.le_tsum (f := fun k => _) r).trans_lt hsum
  have hn : ((r+1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hslice :
      (∑' p : Fin (r+1) → CorrectionPattern,
        if root ∈ Finset.univ.biUnion (correctionPatternSupport ∘ p) then
          firstTreePatternTupleWeight correctionPatternSupport
            (correctionPatternActivity T ⟨2*a.val, by positivity [a.property]⟩ D ρ)
            (fun u v => (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k u v)) p else 0) < ⊤ := by
    let massAt (e : DecidableEq FieldOccurrence) :=
      ∑' p : Fin (r+1) → CorrectionPattern,
        if root ∈ @Finset.biUnion _ _ e Finset.univ (correctionPatternSupport ∘ p) then
          firstTreePatternTupleWeight correctionPatternSupport
            (correctionPatternActivity T ⟨2*a.val, by positivity [a.property]⟩ D ρ)
            (fun u v => (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k u v)) p else 0
    change massAt (inferInstance : DecidableEq FieldOccurrence) < ⊤
    change massAt (Classical.decEq _) / ((r+1).factorial : ℝ≥0∞) < ⊤ at hfin
    rw [show (inferInstance : DecidableEq FieldOccurrence) = Classical.decEq _ from
      Subsingleton.elim _ _]
    apply lt_top_iff_ne_top.mpr
    intro h
    rw [h, ENNReal.top_div_of_ne_top hn] at hfin
    exact (lt_irrefl _ hfin)
  exact correctionInner_summable_of_patternMass T S.a T.fieldWeight a c D hR hρ hW
    G hsT hc f heven α x l owner mask k hk (hK ht t i sites).1 root hr hslice

end TiltedIsing.Impl.RG.P188
