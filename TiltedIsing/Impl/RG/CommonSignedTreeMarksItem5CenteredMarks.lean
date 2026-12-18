-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredEvaluator

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SineChange
import Mathlib.Tactic

/-! # Signed child, line and cofactor changes on the centered window -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The exact Wick telescope on the two centered rows at a common
placement, including each changed child and the signed residual cofactor. -/
noncomputable def item5CenteredRowChange {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) : ℂ :=
  let child i := item5CenteredChild a mask (U i) i z
  let child' i := item5CenteredChild a mask (U' i) i z
  item5SignedChannelChange a h
    (item5CenteredCovariance g (fun i => (child i).1) z)
    (item5CenteredCovariance g' (fun i => (child' i).1) z)
    (fun i => (child i).2) (fun i => (child' i).2)

/-- The same complete centered label reconstructs the difference of
its two finite Wick values. -/
theorem item5_centeredRowChange_eq_sub {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) :
    item5CenteredRowChange a h mask g g' U U' z =
      item5CenteredRow a h mask g' U' z - item5CenteredRow a h mask g U z := by
  unfold item5CenteredRowChange item5CenteredRow
  exact item5_signedChannelChange_eq _ _ _ _ _ _

/-- The finite marked sum keeps precisely the same allocations, Taylor
factorials, selected colors and complete centered positions. -/
noncomputable def item5CenteredContractionChange {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (S : SourceWord → Finset Item5InputComponent)
    (U U' : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (l : Fin n → JetLeg) (x : Fin n → Pt) : ℂ := by
  classical
  exact (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization a *
      ∑ owner : Fin e.length → Fin (r + 1),
        (∏ i, ((subword e owner i).length.factorial : ℂ)) *
        ∑ h : ChannelIx a, ∑ z ∈ Z,
          ∑ c ∈ Finset.univ.pi (fun i => S (subword e owner i)),
            item5CenteredRowChange a h mask g g'
              (fun i => U (subword e owner i) i (c i (Finset.mem_univ i)))
              (fun i => U' (subword e owner i) i (c i (Finset.mem_univ i)))
              (jetKernelOneStepOccurrences z l x)

/-- Exact reconstruction for every common centered finite cutoff. -/
theorem item5_centeredContractionChange_eq_sub {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (S : SourceWord → Finset Item5InputComponent)
    (U U' : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    item5CenteredContractionChange a mask Z e g g' S U U' l x =
      item5CenteredContraction a mask Z e g' S U' l x -
        item5CenteredContraction a mask Z e g S U l x := by
  simp only [item5CenteredContractionChange, item5CenteredContraction,
    item5_centeredRowChange_eq_sub, Finset.sum_sub_distrib, mul_sub]

end TiltedIsing.Impl.RG.Packet3
