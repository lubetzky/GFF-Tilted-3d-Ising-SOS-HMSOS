-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeForward
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeSlot

/-! # Original unary rows and their forward columns -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5CenteredAddress Item5RemainderSlot

variable {D : KernelChart}

/-- A relative occurrence at a canonical inherited label is dominated
by its forward column with the original reciprocal exterior factorial.
The comparison uses the same complete-label and recursive cutoffs. -/
theorem exists_relativeWickUnaryRow_le_forward_of_current
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2)))
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value) :
    let q := r.atAnchor 0
    let p : Item5RemainderSlot := ⟨q.word, r.1 + 2, r.2.2 ∘ π, r.2.1.1 ∘ π⟩
    let a : Item5FieldRootAddress p.degree p.word := ⟨.inl ⟨d, hd⟩, sourceUnaryAt h p.word z⟩
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    let R := r.unaryInput d hd π z
    let I := fieldMarksIx X Y j old new marked
    ∃ out : fieldMarksChildIx X Y j old new marked p a → Option (marked (R.atAnchor 0)).Ix,
      (∀ i, ∃! v, out v = some i) ∧
      ∀ (u : Pt) (v : fieldMarksChildIx X Y j old new marked p a) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b : ℝ),
        let v₀ := Equiv.cast (congrArg I (r.exteriorProbe_atAnchor_zero_slot D π).symm) ⟨a, v⟩
        let T := D.item5PositiveAddressTransport
        let s := infraredScale D.shell j
        item5RelativeOccurrenceRow (X.sourceWickAddresses Y j true) (T.wick X Y j true m)
            F w κ b s (infraredScale D.shell (j + 1)) u ⟨r, ⟨π, v₀⟩⟩ ≤
          (d.datum.external.factorial : ENNReal)⁻¹ *
            (out v).elim 0 (fun i =>
              Item5PositiveUnaryColumnIndex.row (j := j) (fun k => X.history k.val) (X.source j)
                (X.paired j) (T.marked X Y j m) F w κ b s u ⟨d, R.2.1, R.2.2, i⟩) := by
  intro q p a old new marked R I
  obtain ⟨out, hunique, hforward⟩ :=
    X.exists_canonicalUnaryProbe_forward_of_current Y j m r d hd π h z hh hΓ hg
  refine ⟨out, hunique, ?_⟩
  intro u v F w κ b v₀ T s
  rw [infraredScale_succ]
  have hrow := X.relativeWickOccurrenceRow_eq_anchorZeroProbe Y j m true r u F w κ b s (s / 2) π v₀
  have hs := X.sourceWickProbeMass_translate_eq_of_slot Y j u (r.exteriorProbe_atAnchor_zero_slot D π)
      (⟨a, v⟩ : I p) F w (r.weight κ b s (s / 2) u)
  have hc := hforward u v F w κ b s
  have hf : ((q.translateSources u).degree.factorial : ENNReal)⁻¹ =
      (d.datum.external.factorial : ENNReal)⁻¹ :=
    congrArg (fun n : ℕ => (n.factorial : ENNReal)⁻¹) hd.symm
  have finalStep {f g a b c l : ENNReal} (he : l = f * a) (hs : a = b) (hc : b ≤ c)
      (hf : f = g) : l ≤ g * c := by
    simpa only [he, hs, hf] using (mul_le_mul_right hc g)
  with_reducible exact finalStep hrow hs hc hf

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
