-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowWickDensity
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge

/-! # Scalar Wick density of one completely contracted window tuple -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The fully contracted part of an ordered vertex tuple reads as the
signed scalar Wick sum at the actual finite-window ratio. The empty
exterior wedge contributes exactly one. -/
theorem packet8_finiteWindowScalarTuple_eq_wickDensities
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let k (i : Fin (r+1)) (_ : Fin (f i)) : Option (Fin 0) := none
    let R := referenceUV_torusPlacedRole β k
    ∀ (hb : firstTreeRoleCount R .fastWhite = firstTreeRoleCount R .fastBlack),
    let q := firstTreeRoleCount R .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum R hb)
    let pick := centeredProjectedWickSlot β k hb
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let pos (z : JetKernelOneStepInputSlots f) := y z.1 (.inl z.2)
    let black (l : Fin q) := pick (.inl l)
    let white (l : Fin q) := pick (.inr (.inl l))
    let M := (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L).covariance
      (fun l => (β (black l).1 (black l).2).1) (fun l => (β (white l).1 (white l).2).1)
      (pos ∘ black) (pos ∘ white)
      (fun l => dirs (black l).1 (black l).2) (fun l => dirs (white l).1 (white l).2)
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        (nativeOrdinaryFastJet c w.L T a (β i l) ((dirs i l).map E) (y i (.inl l)),
          (0 : GeneratorSpace (irDim c w.L))))))) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        nativePositionHistoryDensity A M H.1.val H.2.val := by
  classical
  intro k R hb q A pick c T a C E pos black white M
  have hk : referenceUV_hasUniquePlacementLabels k := fun i => Fin.elim0 i
  have hs : referenceUV_placedSlots k = fun _ => ∅ := by
    funext i
    simp [referenceUV_placedSlots, k]
  have hn : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .external = 0 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (nativeCenteredExternalLabels β k hk)
  have hread {d n : ℕ} (h : n = 0) (e : Fin n → GeneratorSpace d) :
      scalarPart (phiEmbed (ExteriorAlgebra.ιMulti ℂ n e)) = 1 := by
    subst n
    rw [ExteriorAlgebra.ιMulti_zero_apply, map_one, scalarPart_one]
  have hW := packet8_finiteWindowRetainedSubset_eq_wickDensities w g j hf β dirs
    (fun _ => ∅) k hk hs hb y
  have h := congrArg (fun V => scalarPart (phiEmbed V)) hW
  dsimp only at h
  simpa only [Finset.notMem_empty, ite_false, map_smul, smul_eq_mul, hread hn, mul_one] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
