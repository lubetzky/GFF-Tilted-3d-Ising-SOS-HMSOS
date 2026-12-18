-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceProbeTranslate

/-! # Anchor-zero envelopes of the actual initial occurrences -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A relative slot at a new anchor shifts its fields and ordered word
together. This statement also applies when edges coincide. -/
theorem Item5RelativeSourceSlot.atAnchor_eq_translate {m : ℕ} (r : Item5RelativeSourceSlot m)
    (u : Pt) :
    r.atAnchor u =
      (⟨List.ofFn r.2.1.2.val, r.1 + 2, r.2.2, r.2.1.1⟩ : Item5RemainderSlot).translateSources u := by
  unfold Item5RelativeSourceSlot.atAnchor Item5RemainderSlot.translateSources
  rw [List.map_ofFn]
  change (⟨List.ofFn (fun k => item5SourceAt (anchor (r.2.1.2.val k) + (u - 0))
      (r.2.1.2.val k).2), r.1 + 2, r.2.2, fun k => r.2.1.1 k + (u - 0)⟩ :
        Item5RemainderSlot) = _
  rw [sub_zero]
  rfl

/-- The factorial, engineering, jet and joined cover factors of the
outer word are invariant under the same translation. -/
theorem Item5RelativeSourceSlot.weight_eq_zeroAnchor {m : ℕ} (r : Item5RelativeSourceSlot m)
    (κ b s t : ℝ) (u : Pt) :
    r.weight κ b s t u = r.weight κ b s t 0 := by
  unfold Item5RelativeSourceSlot.weight
  have h (v : Pt) :
      let p := item5TranslateSourcePlacement (r.1 + 2) m 0 v r.2.1
      Fin.append p.1 (anchor ∘ p.2.val) =
        fun i => Fin.append r.2.1.1 (anchor ∘ r.2.1.2.val) i + v := by
    intro p
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Fin.append_left]
      change r.2.1.1 k + (v - 0) = r.2.1.1 k + v
      rw [sub_zero]
    · simp only [Fin.append_right, Function.comp_apply, p, item5TranslateSourcePlacement,
        Equiv.prodCongr_apply]
      change anchor (item5SourceAt (anchor (r.2.1.2.val k) + (v - 0)) (r.2.1.2.val k).2) = _
      rw [item5SourceAt_anchor, sub_zero]
  simp only [h, wickSpatialLength_sites_translate, add_zero]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- Work directly with the single recursive occurrence at the actual
shell-zero signed endpoint. Its translated envelope is read at zero. -/
theorem initialChange_env_of_origin (X Y : Item5PrimitivePrefix D)
    (hX : SourceTranslation D.p X.initial) (hY : SourceTranslation D.p Y.initial)
    (F : Item5Cutoff) (κ b s t τ : ℝ) (m : ℕ) (keep : List (Option ℕ) → Prop)
    {cap : ENNReal}
    (hcap : item5SourceAddressMassAtPin
      (fun r => (X.addressRemainderChange Y 0 r).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s t m 0 ≤ cap) :
    Env (fun u (r : Item5RelativeSourceSlot m) => r.weight κ b s t u *
      (X.addressRemainderChange Y 0 (r.atAnchor u)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) cap := by
  rw [item5SourceAddressMassAtPin_eq_tsum_relative] at hcap
  refine ⟨_, fun u r => ?_, hcap⟩
  dsimp only
  rw [r.weight_eq_zeroAnchor κ b s t u, r.atAnchor_eq_translate u, r.atAnchor_eq_translate 0]
  rw [X.addressRemainderChange_zero_positive_recenter Y hX hY F τ keep r.2.2 r.2.1.1 r.2.1.2.val u,
    X.addressRemainderChange_zero_positive_recenter Y hX hY F τ keep r.2.2 r.2.1.1 r.2.1.2.val 0]

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
