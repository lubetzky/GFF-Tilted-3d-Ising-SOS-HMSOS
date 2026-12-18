-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceExterior
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceRelative

/-! # Cofactor label geometry between the original cutoff and the exterior count -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The canonical labels of the original cutoff before choosing its child address. -/
abbrev Item5UnaryCofactorProbeLabel (D : KernelChart) (m : ℕ) :=
  Σ r : Item5RelativeSourceSlot m, Σ π : Equiv.Perm (Fin (r.1 + 2)),
    Item5UnaryCofactorLabel ((r.atAnchor 0).exteriorProbe D π).slot

/-- The same canonical geometry with the permutation indexed at the
color's outgoing degree. The original channel and cofactor stay attached. -/
abbrev Item5UnaryCofactorExteriorLabel (m : ℕ) :=
  Σ k : Item5PositiveUnaryLabel m, Σ h : ChannelIx k.color.datum.family,
    Fin (k.color.datum.pairs - h.1.val.toList.length) ×
      Fin (k.color.datum.pairs - h.1.val.toList.length)

namespace Item5UnaryCofactorProbeLabel

variable {D : KernelChart} {m : ℕ}

/-- Retain all complete-label data while converting the permutation to
the outgoing degree of the canonical color. -/
noncomputable def exterior (k : Item5UnaryCofactorProbeLabel D m) :
    Item5UnaryCofactorExteriorLabel m :=
  let r := k.1
  let π := k.2.1
  let d := k.2.2
  let h := d.degree_eq.trans (congrArg Item5RemainderSlot.degree (r.exteriorProbe_atAnchor_zero_slot D π))
  ⟨⟨d.color, (finCongr h).permCongr.symm π, r, h, d.centers⟩, d.channel, d.cofactor⟩

/-- Read the same parent permutation in its original degree. -/
theorem exterior_parentPermutation (k : Item5UnaryCofactorProbeLabel D m) :
    k.exterior.1.parentPermutation = k.2.1 := by
  let h := k.2.2.degree_eq.trans
    (congrArg Item5RemainderSlot.degree (k.1.exteriorProbe_atAnchor_zero_slot D k.2.1))
  exact (finCongr h).permCongr.apply_symm_apply k.2.1

/-- The child requested by the original cutoff has the query used in the
normalized column. -/
theorem exterior_predecessor (k : Item5UnaryCofactorProbeLabel D m) :
    let r := k.1
    let π := k.2.1
    let p := ((r.atAnchor 0).exteriorProbe D π).slot
    let d := k.2.2
    k.exterior.1.predecessor.atAnchor 0 =
      d.address.2.childSlot (p.legs ∘ Fin.cast d.degree_eq)
        (p.positions ∘ Fin.cast d.degree_eq) 0 := by
  intro r π p d
  have he := d.unaryInput_atAnchor_zero_eq_childSlot r π (r.exteriorProbe_atAnchor_zero_slot D π)
  have hπ := exterior_parentPermutation k
  let F (σ : Equiv.Perm (Fin (r.1 + 2))) :=
    (r.unaryInput d.color k.exterior.1.degree_eq σ d.centers).atAnchor 0
  exact (congrArg F hπ).trans he

/-- Convert the indexed exterior permutation to its original parent
degree, retaining the complete cofactor label. -/
noncomputable def fromExterior (D : KernelChart) (v : Item5UnaryCofactorExteriorLabel m) :
    Item5UnaryCofactorProbeLabel D m :=
  let k := v.1
  let r := k.parent
  let π := k.parentPermutation
  let h := k.degree_eq.trans
    (congrArg Item5RemainderSlot.degree (r.exteriorProbe_atAnchor_zero_slot D π)).symm
  ⟨r, π, ⟨k.color, h, v.2.1, k.centers, v.2.2⟩⟩

/-- The complete-label conversions are inverse, including the two
cofactor indices. -/
noncomputable def exteriorEquiv (D : KernelChart) (m : ℕ) :
    Item5UnaryCofactorProbeLabel D m ≃ Item5UnaryCofactorExteriorLabel m where
  toFun := exterior
  invFun := fromExterior D
  left_inv := by
    rintro ⟨r, π, d, hd, h, z, c⟩
    let original : Item5UnaryCofactorProbeLabel D m := ⟨r, π, ⟨d, hd, h, z, c⟩⟩
    let p (σ : Equiv.Perm (Fin (r.1 + 2))) := ((r.atAnchor 0).exteriorProbe D σ).slot
    have join (σ : Equiv.Perm (Fin (r.1 + 2))) (hσ : σ = π)
        (hd' : d.datum.external = (p σ).degree) :
        (⟨r, σ, ⟨d, hd', h, z, c⟩⟩ : Item5UnaryCofactorProbeLabel D m) = original := by
      subst σ
      rfl
    exact join original.exterior.1.parentPermutation (exterior_parentPermutation original) _
  right_inv := by
    rintro ⟨⟨d, σ, r, hd, z⟩, h, c⟩
    let pack (π : Equiv.Perm (Fin d.datum.external)) : Item5UnaryCofactorExteriorLabel m :=
      ⟨⟨d, π, r, hd, z⟩, h, c⟩
    exact congrArg pack ((finCongr hd).permCongr.symm_apply_apply σ)

end Item5UnaryCofactorProbeLabel

end TiltedIsing.Impl.RG.Packet3
