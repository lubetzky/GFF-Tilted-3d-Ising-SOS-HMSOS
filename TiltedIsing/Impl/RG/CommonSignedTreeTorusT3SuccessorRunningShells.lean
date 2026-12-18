-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorIncomingBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2RunningPairing
import Mathlib.Tactic

/-! # Running shell bounds from the matched incoming history -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Grassmann Weak51

/-- The regular prefix and the incoming budgets, on one history with
one source ball and one set of shell constants. Advancing the
invariant needs the next incoming budget along with the next prefix. -/
structure RegularPrefixWithIncoming {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (selected : Fin 2 → Fin G.modes)
    (Z : CoefficientRgFiniteSource E → Algebra G.modes) (r : ℝ)
    (κ ρ c₁ cΓ η ε : ℝ) (k : ℕ) : Prop where
  regular : RegularPrefix G A V K selected Z r k
  incoming : ∀ j ≤ k, IncomingBudget A V K κ ρ c₁ cΓ η ε j

/-- Preserve the earlier budgets while extending the regular prefix
and adjoining the next depth's incoming budget on the same history. -/
theorem RegularPrefixWithIncoming.succ_of_next {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    {G : CoefficientRgSampledPhysicalGrid T} {A : AdaptedInfraredCutoffData}
    {V : JetKernel A.shell.p} {K : PosWord → Raw} {selected : Fin 2 → Fin G.modes}
    {Z : CoefficientRgFiniteSource E → Algebra G.modes} {r κ ρ c₁ cΓ η ε : ℝ} {k : ℕ}
    (h : RegularPrefixWithIncoming G A V K selected Z r κ ρ c₁ cΓ η ε k)
    (hp : RegularPrefix G A V K selected Z r (k+1))
    (hi : IncomingBudget A V K κ ρ c₁ cΓ η ε (k+1)) :
    RegularPrefixWithIncoming G A V K selected Z r κ ρ c₁ cΓ η ε (k+1) := by
  refine ⟨hp,?_⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · exact h.incoming j (Nat.lt_succ_iff.mp hj)
  · exact hi

/-- Running line and merger controls quantified over future incoming
histories of the same native recursion. -/
@[expose] def RunningShellControls
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (κ c₁ cΓ cP η : ℝ) : Prop :=
  let D := physicalNativeShellChart A
  let C := physicalKernelChart A false
  ∀ j : ℕ, let u := (PhysicalT2BulkHistory.state A V j).1
    let t := infraredScale D.shell j
    (∀ a, ‖(u a).2‖ ≤ η) →
    SourceRGShellBounds D j κ c₁ cΓ (PhysicalT2BulkHistory.shells A V j) ∧
      Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing (C.pair u) t)
        κ t c₁ cΓ cP)

/-- Every earlier contraction reads its bound from the corresponding
incoming budget on the same chart and at the same weight. -/
theorem RunningShellControls.bounds_of_incoming
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {κ c₁ cΓ cP η : ℝ} (h : RunningShellControls A V κ c₁ cΓ cP η)
    {K : PosWord → Raw} {ρ ε : ℝ} {k : ℕ}
    (hIn : ∀ j < k, IncomingBudget A V K κ ρ c₁ cΓ η ε j) :
    ∀ j < k, SourceRGShellBounds (physicalNativeShellChart A) j κ c₁ cΓ
      (PhysicalT2BulkHistory.shells A V j) :=
  fun j hj => (h j (fun a => ((hIn j hj).1 a).1)).1

/-- On a capped member, every admitted incoming ratio history gives
the running shell bound at any smaller positive working weight. The
companion merger bound uses the same shell and spatial exponent. -/
theorem runningShellControls_of_history_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ cap η κCap c₁ cΓ cP : ℝ,
      0 < cap ∧ 0 < η ∧ 0 < κCap ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < cP ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
      let A := movingNativeChart (P.O i y)
      let D := physicalNativeShellChart A
      let C := physicalKernelChart A false
      ∀ (V : JetKernel A.shell.p) (j : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ κCap →
      let u := (PhysicalT2BulkHistory.state A V j).1
      let t := infraredScale D.shell j
      (∀ a, ‖(u a).2‖ ≤ η) →
      SourceRGShellBounds D j κ c₁ cΓ (PhysicalT2BulkHistory.shells A V j) ∧
        Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing (C.pair u) t)
          κ t c₁ cΓ cP) := by
  obtain ⟨cap,η,κCap,c₁,cΓ,cP,hcap,hη,hκCap,hc₁,hcΓ,hcP,hPair⟩ :=
    physicalT2_runningPairingBudgets_of_supportBound support hsupport
  refine ⟨cap,η,κCap,c₁,cΓ,cP,hcap,hη,hκCap,hc₁,hcΓ,hcP,?_⟩
  intro W s b P hs i y A D C V j κ hκ hκle u t hHist
  obtain ⟨⟨⟨hsupp,⟨Q⟩⟩,hsmooth⟩,hPoint⟩ :=
    hPair i.val (P.fast i) rfl (P.support_eq i).le hs y (P.O i y) (P.chart i y) j u hHist
  let Q' := Q.shrinkSpatialExponent hκ hκle
  refine ⟨⟨⟨hsupp,⟨Q'⟩⟩,hsmooth⟩,⟨SourceMergerRowBounds.ofRescaled Q' (fun a b => ?_)⟩⟩
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκle (Real.sqrt_nonneg _)))
    (norm_nonneg _)).trans (hPoint a b)

/-- Each running shell used at depth `k` reads its guard from the
budget at its own incoming depth. This uses no scalar row envelope. -/
theorem runningShellBounds_of_incoming_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ cap η κCap c₁ cΓ : ℝ,
      0 < cap ∧ 0 < η ∧ 0 < κCap ∧ 0 < c₁ ∧ 0 < cΓ ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
      let A := movingNativeChart (P.O i y)
      let D := physicalNativeShellChart A
      ∀ (V : JetKernel A.shell.p) (K : PosWord → Raw) (k : ℕ)
        (κ ρ ε : ℝ), 0 ≤ κ → κ ≤ κCap →
      (∀ j < k, IncomingBudget A V K κ ρ c₁ cΓ η ε j) →
      ∀ j < k, SourceRGShellBounds D j κ c₁ cΓ
        (criticalComplexShells D (physicalShellRatio (PhysicalT2BulkHistory.state A V j).1)
          false j) := by
  obtain ⟨cap,η,κCap,c₁,cΓ,cP,hcap,hη,hκCap,hc₁,hcΓ,_,hShell⟩ :=
    runningShellControls_of_history_on_member support hsupport
  refine ⟨cap,η,κCap,c₁,cΓ,hcap,hη,hκCap,hc₁,hcΓ,?_⟩
  intro W s b P hs i y A D V K k κ ρ ε hκ hκle hIncoming j hj
  exact (hShell P hs i y V j κ hκ hκle (fun a => ((hIncoming j hj).1 a).1)).1

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
