-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedExteriorRestore

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnWeight
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryExterior

/-! # The parent weight on a restored branching column -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem Item5RelativeSourceSlot.weight_eq_permute_atAnchor {m : ℕ}
    (r : Item5RelativeSourceSlot m) (π : Equiv.Perm (Fin (r.1 + 2)))
    (κ b s t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) (u : Pt) :
    let p := r.atAnchor u
    r.weight κ b s t u =
      ENNReal.ofReal (b ^ p.degree / p.degree.factorial *
        t ^ (-engineeringDimension p.degree p.word.length) * t ^ jetWordOrder (p.legs ∘ π)) *
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (wickSpatialSites s (Fin.append (p.positions ∘ π) (anchor ∘ p.word.get))))) := by
  intro p
  let q := item5TranslateSourcePlacement (r.1 + 2) m 0 u r.2.1
  change r.weight κ b s t u =
    ENNReal.ofReal (b ^ (r.1 + 2) / (r.1 + 2).factorial *
      t ^ (-engineeringDimension (r.1 + 2) (List.ofFn q.2.val).length) *
      t ^ jetWordOrder (r.2.2 ∘ π)) *
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append (q.1 ∘ π) (anchor ∘ (List.ofFn q.2.val).get)))))
  rw [append_sites_ofFn, List.length_ofFn, jetWordOrder_comp,
    item5_sourceExterior_sites s q.1 (anchor ∘ q.2.val) π,
    ← ENNReal.ofReal_mul (by positivity)]
  rfl

namespace Item5BranchPlacementLabel

/-- The outgoing weight of the original column is its engineering and
jet factor times the cover of the restored probe. Thus the occurrence
bounds can spend the cover and leave the outgoing factor for the
branching count. The ordered source word and exterior average are kept. -/
theorem rooted_parent_weight_eq {D : KernelChart} {r m : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt)
    (κ b s t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    let a := (rootedEquiv (u := u) pivot).symm v
    let p := a.probeSlot
    (parent d a₀).weight κ b s t u =
      ENNReal.ofReal (b ^ p.degree / p.degree.factorial *
        t ^ (-engineeringDimension p.degree p.word.length) * t ^ jetWordOrder p.legs) *
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (wickSpatialSites s p.endpointPositions))) := by
  intro a₀ a p
  let R := parent d a₀
  let π := parentPermutation d a₀
  let U (q : Item5RemainderSlot) :=
    ENNReal.ofReal (b ^ q.degree / q.degree.factorial *
      t ^ (-engineeringDimension q.degree q.word.length) * t ^ jetWordOrder q.legs) *
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s q.endpointPositions)))
  have hprobe : (((R.atAnchor 0).exteriorProbe D π).slot).translateSources u = p :=
    (congrArg (fun q : Item5RemainderSlot => q.translateSources u)
      (parentProbe_eq (D := D) d a₀)).trans (rooted_probeSlot_translate d pivot v u).symm
  have hw := R.weight_eq_permute_atAnchor π κ b s t hb ht u
  have hword := congrArg Item5RemainderSlot.word (R.atAnchor_eq_translate_zero u)
  have hx (i : Fin (R.1 + 2)) : (R.atAnchor u).positions i = R.2.1.1 i + u := by
    change R.2.1.1 i + (u - 0) = _
    rw [sub_zero]
  let q := (⟨(R.atAnchor u).word, R.1 + 2, R.2.2 ∘ π, (R.atAnchor u).positions ∘ π⟩ :
    Item5RemainderSlot)
  have hq : ((R.atAnchor 0).exteriorProbe D π).slot.translateSources u = q := by
    rw [R.exteriorProbe_atAnchor_zero_slot D π]
    have he : ((R.atAnchor 0).word.map (item5TranslateSource u)) = (R.atAnchor u).word := hword.symm
    exact congrArg₂ (fun e x => (⟨e, R.1 + 2, R.2.2 ∘ π, x⟩ : Item5RemainderSlot))
      he (funext fun i => (hx (π i)).symm)
  change R.weight κ b s t u = U p
  exact (show R.weight κ b s t u = U q from hw).trans (congrArg U (hq.symm.trans hprobe))

end Item5BranchPlacementLabel

end TiltedIsing.Impl.RG.Packet3
