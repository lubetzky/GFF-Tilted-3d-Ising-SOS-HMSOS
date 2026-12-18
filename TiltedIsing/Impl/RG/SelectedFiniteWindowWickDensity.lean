-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusIdentity
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories

/-! # Signed finite-window Wick densities at the actual shell ratio -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A balanced retained subset of paired jet words has the signed Wick
expansion for the actual finite-window covariance. The retained wedge
keeps its order, including the empty wedge in the scalar channel. -/
theorem packet8_finiteWindowRetainedSubset_eq_wickDensities
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r t : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : ∀ i, Finset (Fin (f i)))
    (k : ∀ i, Fin (f i) → Option (Fin t))
    (hk : referenceUV_hasUniquePlacementLabels k) (hS : referenceUV_placedSlots k = S)
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let R := referenceUV_torusPlacedRole β k
    let q := firstTreeRoleCount R .fastBlack
    let n := firstTreeRoleCount R .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum R hb)
    let pick := centeredProjectedWickSlot β k hb
    let c := packet7InitialRadius w.D
    let L := w.L
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map E
    let V (i : Fin (r+1)) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))
    let pos (z : JetKernelOneStepInputSlots f) := y z.1 (.inl z.2)
    let black (l : Fin q) := pick (.inl l)
    let white (l : Fin q) := pick (.inr (.inl l))
    let out (l : Fin n) := pick (.inr (.inr l))
    let M := (selectedTorusGeometryAtRatio w.D (zAt w g j) j L).covariance
      (fun l => (β (black l).1 (black l).2).1) (fun l => (β (white l).1 (white l).2).1)
      (pos ∘ black) (pos ∘ white)
      (fun l => dirs (black l).1 (black l).2) (fun l => dirs (white l).1 (white l).2)
    gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => if l ∈ S i then (0, phiGen (V i l)) else
        (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))) =
      (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        nativePositionHistoryDensity A M H.1.val H.2.val) •
          ExteriorAlgebra.ιMulti ℂ n (fun l => phiGen (V (out l).1 (out l).2)) := by
  classical
  intro R q n A pick c L T a C E dir V pos black white out M
  let labels := nativeCenteredExternalLabels β k hk
  let Y (p : Fin t) : JetKernelOneStepInputSlots f :=
    let z := referenceUV_placedSlotEquiv k hk p
    ⟨z.1,z.2.val⟩
  let X (z : JetKernelOneStepInputSlots f) := phiGen (V z.1 z.2)
  let F := X ∘ Y
  have hOut (l : Fin n) : k (out l).1 (out l).2 = some (labels l) :=
    nativeCenteredExternalLabels_apply β k hk hb l
  have hY (l : Fin n) : Y (labels l) = out l := by
    exact retainedSlot_eq_of_label hk (referenceUV_placedSlotEquiv_apply k hk (labels l)) (hOut l)
  have hWord := fun i => labelledRetainedPlaced_word_eq_subset c L T a β dir S k hk hS y i
  have hHist := nativeOrdinaryPlacedJetCumulant_eq_signedHistories c L T a C β dir k F hf hb y
  have hw := congrArg (gaussianCovarianceJointCumulant (Matrix.diagonal C)) (funext hWord)
  rw [← hw, hHist]
  have hExt (l : Fin n) : (k (out l).1 (out l).2).elim 0 F = X (out l) := by
    simp only [hOut, Option.elim_some, F, Function.comp_apply, hY]
  have hsum := signedHistories_eq_unitDensities A M
    (fun l => (k (out l).1 (out l).2).elim 0 F)
  refine hsum.trans ?_
  simp only [referenceUV_markedDensity_eq_nativePositionHistoryDensity, retainedGenerator_coord_eq_one,
    mul_one, hExt, X]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
