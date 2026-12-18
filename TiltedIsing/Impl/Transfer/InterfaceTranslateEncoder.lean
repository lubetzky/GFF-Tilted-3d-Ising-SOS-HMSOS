-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateObservation
public import TiltedIsing.Impl.Transfer.InterfaceTranslateIdentify
public import TiltedIsing.Impl.Transfer.InterfaceBaseFieldCovariance

/-! # Translation covariance of the interface encoder -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The surface component of the diagonal interface encoder is translation covariant. -/
theorem interfaceEncoderSurfaceTranslationCovariant (n a b : ℕ+) {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) :
    InterfaceEncoderSurfaceTranslationCovariant n a b U β := by
  intro v D
  let w : Cube := (-v.1, -v.2, 0)
  obtain ⟨j, hφ, hX⟩ := interfacePair_translate w D
  have hv : diagProj (w + (j, j, j)) = -v := by
    ext <;> simp [w, diagProj, Prod.add_def]
  have hx (x : ℤ × ℤ) : (x + v) + diagProj (w + (j, j, j)) = x := by
    rw [hv, add_neg_cancel_right]
  funext x
  change interfaceSurfaceDatum (interfaceWitnessEnlargement U β (interfaceDiagonalTranslate n a b w D).1)
    (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β (interfaceDiagonalTranslate n a b w D).1)
      (fun _ => True) ((interfacePairEquiv n a b).symm (interfaceDiagonalTranslate n a b w D)).2) x =
    interfaceSurfaceDatum (interfaceWitnessEnlargement U β D.1)
      (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β D.1) (fun _ => True)
        ((interfacePairEquiv n a b).symm D).2) (x + v)
  change ((interfacePairEquiv n a b).symm (interfaceDiagonalTranslate n a b w D)).2 =
    interfaceTranslateHistory (w + (j, j, j)) hφ
      (show InterfaceHistoryOf D.1 from ((interfacePairEquiv n a b).symm D).2) at hX
  have hObs := interfaceCompleteObservation_translate U β (w + (j, j, j)) hφ
    (show InterfaceHistoryOf D.1 from ((interfacePairEquiv n a b).symm D).2)
  rw [hX, hObs]
  have h := interfaceSurfaceDatum_translate U β (w + (j, j, j)) hφ
    (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β D.1) (fun _ => True)
      ((interfacePairEquiv n a b).symm D).2) (x + v)
  rw [hx] at h
  exact h

/-! ## Statement

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (stationarity under every horizontal translation).
Lean: `interfaceEncoderSurfaceTranslationCovariant n a b U β` proves
`InterfaceEncoderSurfaceTranslationCovariant n a b U β`.
The definition quantifies over each `v : ℤ × ℤ` and each diagonal history `D`; its conclusion
states equality of the translated encoder's surface field with the field reindexed by `x ↦ x + v`.
There are no extra hypotheses. -/

end
end TiltedIsing.Impl.Transfer
