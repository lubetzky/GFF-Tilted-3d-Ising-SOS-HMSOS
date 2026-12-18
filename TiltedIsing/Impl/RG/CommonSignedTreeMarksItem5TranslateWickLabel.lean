-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceCovarianceCheck

/-! # Relative complete Wick labels before attaching recursive requests -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5FieldRootAddress

/-- Translate the complete Wick label, including the allocation indices
of repeated source edges and the distinguished marked occurrence. -/
noncomputable def translateEquiv {n : ℕ} (e : SourceWord) (t : Pt) :
    Item5FieldRootAddress n e ≃
      Item5FieldRootAddress n (e.map (fun f => item5SourceAt (anchor f + t) f.2)) :=
  let shift := fun f : CoefficientRgEdge => item5SourceAt (anchor f + t) f.2
  let index := (finCongr (List.length_map (as := e) shift)).symm
  Equiv.sigmaCongrRight fun d =>
    Equiv.sigmaCongr (Equiv.arrowCongr index (Equiv.refl _)) fun _ =>
      Equiv.sigmaCongrRight fun _ => Equiv.sigmaCongr
        (item5TranslateCenters (d.datum.pairs + d.datum.pairs) t) fun _ => Equiv.refl _

/-- The translated labels are selected by the original relative cutoff. -/
theorem translateEquiv_mem_window {n : ℕ} {e : SourceWord} (D : KernelChart) (j : ℕ)
    (F : LatticeWindow) (x : Fin n → Pt) (t : Pt) (i : Item5FieldRootAddress n e) :
    translateEquiv e t i ∈ window D j F (fun k => x k + t) ↔ i ∈ window D j F x :=
  i.translate_sources_mem_window D j F x t

end TiltedIsing.Impl.RG.Packet3.Item5FieldRootAddress
