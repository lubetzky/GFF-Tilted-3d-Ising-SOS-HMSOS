-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteUnaryHistory
public import TiltedIsing.Impl.Reference.PositionShellSubsets
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import Mathlib.Tactic

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem unarySubset_wickDensitySum {q t : ℕ}
    (A : GaussianOccurrenceFamily (Fin 1) (q+q+t)) (M : Matrix (Fin q) (Fin q) ℂ) :
    let e (l : Fin t) : GeneratorSpace t := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator t)
    (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      referenceUV_markedDensity A id id e M u H.1.val H.2.val) = A.wickSign * M.det := by
  classical
  intro e u
  have hUnit : (monomialBasis t).coord u (ExteriorAlgebra.ιMulti ℂ t e) = 1 :=
    nativeCenteredRetainedWord_coord_eq_one t
  have hCard := nativePositionOneVertex_history_card q A.blackVertex A.whiteVertex
  simp only [referenceUV_markedDensity_eq_nativePositionHistoryDensity, hUnit, mul_one,
    nativePositionOneVertex_density_det, Finset.sum_const, Finset.card_univ, hCard, one_nsmul]

/-- On a positive balanced unary subset, the signed determinant in the
absolute history coefficient multiplies the native ordered retained word. -/
theorem wardUnarySubset_cumulant_eq_density
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {f m : ℕ} (hf : Even f) {β : Fin f → Bool × Bool}
    (K : NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β))
    (dirs : Fin f → List (Fin 2)) (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let V (i : Fin f) := nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map E) (y (.inl i))
    let F (i : Fin f) := nativeOrdinaryFastJet c L T a (β i) ((dirs i).map E) (y (.inl i))
    let B (i : Fin K.pairs) := (K.pick (.inl i)).2
    let W (i : Fin K.pairs) := (K.pick (.inr (.inl i))).2
    let ret (i : Fin K.degree) := (K.pick (.inr (.inr i))).2
    let M := nativeOrdinaryLabelledPlacementCovariance D g j L
      (fun i => (β (B i)).1) (fun i => (β (W i)).1)
      (fun i => y (.inl (B i))) (fun i => y (.inl (W i))) (dirs ∘ B) (dirs ∘ W)
    gaussianCovarianceJointCumulant (Matrix.diagonal (nativeReceivingCovariance D g L j))
      (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
        (fun l => if l ∈ K.slots 0 then (0, phiGen (V l)) else (F l, 0))) =
      (K.occurrences.wickSign * M.det) •
        ExteriorAlgebra.ιMulti ℂ K.degree (fun l => phiGen (V (ret l))) := by
  classical
  intro c T a E V F B W ret M
  let k := Classical.choice (centeredProjected_placement_exists K.slots)
  let x : Fin 1 → (Fin f ⊕ Fin 0) → ℝ × ℝ := fun _ z => Sum.elim (fun l => y (.inl l)) Fin.elim0 z
  have hWick := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L
    (fun _ : Fin 1 => hf) (fun _ => β) (fun _ => dirs) K.slots k.val
    k.property.1 k.property.2 K.balanced x
  dsimp only at hWick
  rw [unarySubset_wickDensitySum] at hWick
  have hSlots (i : Fin 1) : K.slots i = K.slots 0 := congrArg K.slots (Fin.eq_zero i)
  simp only [hSlots, x, Sum.elim_inl] at hWick
  exact hWick

end TiltedIsing.Impl.RG.Weak51.WardMerger
