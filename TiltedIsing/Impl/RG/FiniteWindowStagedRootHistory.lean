-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootPlacement
public import TiltedIsing.Impl.Reference.PositionShellRows
import all TiltedIsing.Impl.Reference.NativeSuccessorVacuumExpansion

/-! # The signed history sum for the fully contracted root -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The scalar of an empty placement is the signed sum of its original
compatible Wick histories. This uses only the actual covariance on the
fast carrier and applies also to the terminal covariance. -/
theorem stagedEmptyPlacement_scalar_eq_historySum
    (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    {r : ℕ} [Nonempty (Fin r)] (tt : Fin r → StagedTerm w) (y : ∀ i, Pos (tt i).f 0) :
    let c := packet7InitialRadius w.D
    let T := stagedTorus w
    let a := stagedFieldUnit w
    let β (i : Fin r) := (tt i).β
    let dirs (i : Fin r) := (tt i).rdirs
    let k (i : Fin r) (_ : Fin (tt i).f) : Option (Fin 0) := none
    let E : Fin 0 → GeneratorSpace (irDim c w.L) := Fin.elim0
    let V (i : Fin r) := nativeOrdinaryPlacedJetWord c w.L T a β dirs k E i (y i)
    let role := referenceUV_torusPlacedRole β k
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) V)) =
      if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
        let m := firstTreeRoleCount role .fastBlack
        let q := firstTreeRoleCount role .external
        let σ := firstTreeBalancedRoleEnum role h
        let slot := (jetKernelOneStepInputEnum (fun i => (tt i).f)).symm ∘ σ
        let u (p : Fin m) := slot (Fin.castAdd q (Fin.castAdd m p))
        let v (p : Fin m) := slot (Fin.castAdd q (Fin.natAdd m p))
        let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => (tt i).f)) σ
        let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
          nativeOrdinaryOccurrenceJet c w.L T a ((β (u p).1 (u p).2).1, true)
            (dirs (u p).1 (u p).2) (y (u p).1 (.inl (u p).2)) (phiIdx l false) * C l *
            nativeOrdinaryOccurrenceJet c w.L T a ((β (v q).1 (v q).2).1, false)
              (dirs (v q).1 (v q).2) (y (v q).1 (.inl (v q).2)) (phiIdx l true)
        ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
          nativePositionHistoryDensity A K H.1.val H.2.val
      else 0 := by
  classical
  intro c T a β dirs k E V role
  split_ifs with h
  · have hq : firstTreeRoleCount role .external = 0 := by
      let : IsEmpty {p // role p = .external} := ⟨by
        rintro ⟨p, hp⟩
        change (if (β ((jetKernelOneStepInputEnum (fun i => (tt i).f)).symm p).1
            ((jetKernelOneStepInputEnum (fun i => (tt i).f)).symm p).2).2
          then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = .external at hp
        split at hp <;> cases hp⟩
      exact Fintype.card_of_isEmpty
    have hW := nativeOrdinaryPlacedJetCumulant_eq_signedHistories c w.L T a C β dirs k E
      (fun i => (tt i).even_f) h y
    dsimp only at hW
    rw [show gaussianCovarianceJointCumulant (Matrix.diagonal C) V = _ from hW,
      scalarPart_phiEmbed, map_sum]
    have hq' : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .external = 0 := hq
    simp only [map_sum, map_smul, augmentation_wedge_of_empty hq', smul_eq_mul, mul_one]
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro H _
    unfold nativePositionHistoryDensity
    ring
  · have hz := nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c w.L T a
      (Matrix.diagonal C) β k dirs E y h
    change scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) V)) = 0
    rw [show gaussianCovarianceJointCumulant (Matrix.diagonal C) V = 0 from hz, map_zero, map_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
