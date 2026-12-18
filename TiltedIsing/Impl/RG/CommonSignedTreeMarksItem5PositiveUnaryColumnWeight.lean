-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCanonicalLabel

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryExterior
import Mathlib.Tactic

/-! # The outgoing weight of the inherited unary forward column -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot

private theorem append_sites_ofFn {n m : ℕ} (s : ℝ) (x : Fin n → Pt)
    (p : Fin m → CoefficientRgEdge) :
    wickSpatialSites s (Fin.append x (anchor ∘ (List.ofFn p).get)) =
      wickSpatialSites s (Fin.append x (anchor ∘ p)) := by
  classical
  let e := List.ofFn p
  have he : e.length = m := List.length_ofFn
  have hg (k : Fin e.length) : e.get k = p (Fin.cast he k) := List.get_ofFn p k
  change wickSpatialSites s (Fin.append x (anchor ∘ e.get)) = _
  ext v
  simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · exact ⟨Fin.castAdd m i, by simp only [Fin.append_left]⟩
    · exact ⟨Fin.natAdd n (Fin.cast he i), by simp only [Fin.append_right, Function.comp_apply, hg]⟩
  · rintro ⟨k, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · exact ⟨Fin.castAdd e.length i, by simp only [Fin.append_left]⟩
    · refine ⟨Fin.natAdd n (Fin.cast he.symm i), ?_⟩
      simp only [Fin.append_right, Function.comp_apply, hg]
      rfl

/-- At the restored absolute pin the forward unary row has the usual
outgoing engineering, degree and cover weight, with the exterior
permutation acting on the original retained fields. -/
theorem weight_eq_unaryExterior {m : ℕ} (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2))) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (κ b s t : ℝ) (u : Pt) :
    let q := (r.unaryInput d hd π z).atAnchor u
    let ret := item5PositiveUnaryRetained d q.legs q.positions
    let l := Prod.fst ∘ ret
    let x := Prod.snd ∘ ret
    r.weight κ b s t u =
      ENNReal.ofReal ((b ^ d.datum.external * t ^ (-engineeringDimension d.datum.external q.word.length) /
        d.datum.external.factorial) * (t ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ q.word.get)))))) := by
  intro q ret l x
  let A := item5TranslateSourcePlacement (r.1 + 2) m 0 u r.2.1
  have hword : q.word = List.ofFn A.2.val := rfl
  let L := r.2.2 ∘ π ∘ Fin.cast hd
  let X := r.2.1.1 ∘ π ∘ Fin.cast hd
  let Y := fun i => X i + u
  let Z := item5TranslateCenters _ u z
  have hcomplete : item5PositiveUnaryComplete d q.legs q.positions =
      jetKernelOneStepOccurrences Z L Y :=
    r.unaryInput_complete_atAnchor d hd π u z
  have hret : ret = fun i => (L i, Y i) := by
    funext i
    change item5PositiveUnaryComplete d q.legs q.positions (Fin.natAdd _ i) = _
    rw [hcomplete]
    exact Fin.append_right Z (fun k => (L k, Y k)) i
  have hl : l = (r.2.2 ∘ π) ∘ Fin.cast hd := congrArg (Prod.fst ∘ ·) hret
  have hx : x = (A.1 ∘ π) ∘ Fin.cast hd := by
    funext i
    change (ret i).2 = A.1 (π (Fin.cast hd i))
    rw [hret]
    change X i + u = X i + (u - 0)
    rw [sub_zero]
  have hcast (a : ℕ) (ha : a = r.1 + 2) :
      jetWordOrder ((r.2.2 ∘ π) ∘ Fin.cast ha) = jetWordOrder r.2.2 ∧
      wickSpatialSites s (Fin.append ((A.1 ∘ π) ∘ Fin.cast ha) (anchor ∘ A.2.val)) =
        wickSpatialSites s (Fin.append A.1 (anchor ∘ A.2.val)) := by
    subst a
    exact ⟨jetWordOrder_comp r.2.2 π,
      item5_sourceExterior_sites s A.1 (anchor ∘ A.2.val) π⟩
  rw [hword, append_sites_ofFn, hl, hx, (hcast _ hd).1, (hcast _ hd).2,
    List.length_ofFn, hd]
  unfold weight
  change ENNReal.ofReal _ = ENNReal.ofReal _
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot
