-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffRestore
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickLabelTransportComp

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickLabelTransportComp

/-! # The same original Wick label under rooted and exterior restoration -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Restoring the rooted placement translates its complete centered
address, including the allocation, center labels and distinguished
occurrence. -/
theorem item5BranchAddressAt_restore {r q n m : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (u : Pt)
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (k : Item5WickMark h) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let p₀ := (item5PinnedBranchEquiv a pivot owner 0).symm (z, x)
    HEq (item5BranchAddressAt owner p h c k)
      (Item5CenteredAddress.translateWord u (item5BranchAddressAt owner p₀ h c k)) := by
  intro p p₀
  let e := List.ofFn p.2.val
  let e₀ := List.ofFn p₀.2.val
  let e' := e₀.map (item5TranslateSource u)
  let he : e.length = m + 1 := List.length_ofFn
  let he₀ : e₀.length = m + 1 := List.length_ofFn
  let he' : e'.length = e₀.length := List.length_map ..
  let center := p.1 ∘ Fin.castAdd n
  let center₀ := p₀.1 ∘ Fin.castAdd n
  let tail (w : Fin (q + q) → JetLeg × Pt) :
      (h : ChannelIx a) ×
        ((_ : Fin (q + q) → JetLeg × Pt) ×
          ((_ : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) × Item5WickMark h)) :=
    ⟨h, w, fun i _ => c i, k⟩
  have hf := (item5PinnedBranchEquiv_symm_translate a pivot owner z x u).1
  have hc : center = item5TranslateCenters (q + q) u center₀ := funext fun i => hf (Fin.castAdd n i)
  have howner : (fun i => owner (Fin.cast he₀ (Fin.cast he' i))) =
      fun i => owner (Fin.cast (he'.trans he₀) i) :=
    funext fun i => congrArg owner (Fin.cast_cast ..)
  change HEq (⟨fun i => owner (Fin.cast he i), tail center⟩ : Item5CenteredAddress a e)
    (⟨fun i => owner (Fin.cast he₀ (Fin.cast he' i)),
      tail (item5TranslateCenters (q + q) u center₀)⟩ : Item5CenteredAddress a e')
  rw [howner]
  exact allocation_sigma_heq (he.trans (he'.trans he₀).symm)
    (allocation_cast_heq he (he'.trans he₀) owner) (congrArg tail hc)

end TiltedIsing.Impl.RG.Packet3
