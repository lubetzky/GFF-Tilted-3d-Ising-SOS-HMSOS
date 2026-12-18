-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarReanchorGraph
import TiltedIsing.Impl.Sos.PlanarHistoryUniqueness

/-! # Invertible reanchoring for complete finite planar patterns -/

public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem reanchorPlanar_eq_of_interface {φ : PlanarFootprintReference}
    (H J : InterfaceFinitePlanarHistory φ) (hi : H.interface.1 = J.interface.1) : H = J := by
  have hf : H.lower.finalState.1 = J.lower.finalState.1 :=
    H.sorted.symm.trans ((congrArg (tetris 2) hi).trans J.sorted)
  have hm : H.lower.intermediate.1 = J.lower.intermediate.1 :=
    H.lower.spinConstraints.2.1.symm.trans
      ((congrArg (tetris 1) hf).trans J.lower.spinConstraints.2.1)
  exact interfacePlanarHistory_eq_of_states H J
    (planarHistory_eq_of_states H.lower J.lower hm hf) hi

private theorem reanchorPlanarRef_roundtrip (φ : PlanarFootprintReference) (v : Cube) :
    planarHistory_referenceShift (-v) (planarHistory_referenceShift v φ) = φ := by
  cases φ with
  | mk σ hm he =>
    change PlanarFootprintReference.mk (fun c => σ (c + -v + v)) _ _ =
      PlanarFootprintReference.mk σ hm he
    congr 1
    funext c
    rw [neg_add_cancel_right]

private theorem reanchorPlanarFaces_roundtrip (P : Set OrientedReferenceFace) (v : Cube) :
    sosLocalityFaceShift (-v) ⁻¹' (sosLocalityFaceShift v ⁻¹' P) = P := by
  ext q
  change ((q.1.1 + -v + v, q.1.2), q.2) ∈ P ↔ q ∈ P
  rw [neg_add_cancel_right]

private theorem reanchorPlanarCast_interface
    {φ ψ : PlanarFootprintReference} {P Q : Set OrientedReferenceFace}
    (hφ : φ = ψ) (hP : P = Q) (H : InterfacePlanarPatternHistory φ P) :
    ((hφ ▸ hP ▸ H : InterfacePlanarPatternHistory ψ Q).1).interface.1 = H.1.interface.1 := by
  subst ψ
  subst Q
  rfl

/-- Reanchoring is a bijection of the actual finite planar histories
whose assigned footprints lie in the corresponding translated patterns. -/
def interfacePlanarPatternHistory_shiftEquiv {φ : PlanarFootprintReference}
    (P : Set OrientedReferenceFace) (v : Cube) :
    InterfacePlanarPatternHistory φ P ≃
      InterfacePlanarPatternHistory (planarHistory_referenceShift v φ)
        (sosLocalityFaceShift v ⁻¹' P) := by
  refine Equiv.ofBijective (fun H => interfacePlanarPatternHistory_shift H v) ⟨?_, ?_⟩
  · intro H J he
    apply Subtype.ext
    apply reanchorPlanar_eq_of_interface
    funext c
    have hc := congrArg (fun h : InterfacePlanarPatternHistory _
      (sosLocalityFaceShift v ⁻¹' P) => h.1.interface.1 (c - v)) he
    change H.1.interface.1 (c - v + v) = J.1.interface.1 (c - v + v) at hc
    rwa [sub_add_cancel] at hc
  · intro J
    let H' := interfacePlanarPatternHistory_shift J (-v)
    let hr := reanchorPlanarRef_roundtrip φ v
    let hp := reanchorPlanarFaces_roundtrip P v
    let H : InterfacePlanarPatternHistory φ P := hr ▸ hp ▸ H'
    refine ⟨H, ?_⟩
    apply Subtype.ext
    apply reanchorPlanar_eq_of_interface
    funext c
    change H.1.interface.1 (c + v) = J.1.interface.1 c
    have h := reanchorPlanarCast_interface hr hp H'
    change H.1.interface.1 = H'.1.interface.1 at h
    rw [h]
    change J.1.interface.1 (c + v + -v) = J.1.interface.1 c
    rw [add_neg_cancel_right]

/-- The reanchoring equivalence acts by the actual shift on every history. -/
@[simp] theorem interfacePlanarPatternHistory_shiftEquiv_apply
    {φ : PlanarFootprintReference} {P : Set OrientedReferenceFace}
    (H : InterfacePlanarPatternHistory φ P) (v : Cube) :
    interfacePlanarPatternHistory_shiftEquiv P v H = interfacePlanarPatternHistory_shift H v := by
  unfold interfacePlanarPatternHistory_shiftEquiv
  rfl

end
end TiltedIsing.Impl.Interface
