-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.RootedKPCondition
public import TiltedIsing.External.Defs.FinitePolymerPartition
public import TiltedIsing.External.Defs.ClusterSummandAbs
public import TiltedIsing.External.Defs.FiniteClusterSummand
public import TiltedIsing.External.Defs.FiniteClusterTerm
public import TiltedIsing.External.Defs.FiniteClusterSeries
public import TiltedIsing.External.Defs.GlobalClusterTermAbs
public import TiltedIsing.External.Defs.RootedClusterBound

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

def RootedPolymerConvergenceInput : Prop :=
  ∀ (P : Type) [Countable P] (incompatible : P → P → Prop) (w : P → ℂ) (a : P → ℝ),
    (∀ γ, incompatible γ γ) →
    (∀ γ γ', incompatible γ γ' → incompatible γ' γ) →
    (∀ γ, 0 < a γ) →
    Summable (fun γ : P => ‖w γ‖ * Real.exp (a γ)) →
    rootedKPCondition incompatible w a →
    -- (5.9) (FV Thm 5.4; for countable P by Remark 5.5): absolute summability of the cluster series
    Summable (clusterSummandAbs incompatible w) ∧
    Summable (fun n : ℕ => globalClusterTermAbs incompatible w n) ∧
    -- finite polymer sets (FV Prop. 5.3 + Thm 5.4): log-expansion identity
    (∀ Λ : Finset P,
      Summable (finiteClusterSummand incompatible w Λ) ∧
      Summable (fun n : ℕ => ‖finiteClusterTerm incompatible w Λ n‖) ∧
        Complex.exp (finiteClusterSeries incompatible w Λ) =
          finitePolymerPartition incompatible w Λ) ∧
    -- (5.11) (FV Thm 5.4; for countable P by Remark 5.5): rooted bound
    rootedClusterBound incompatible w a

end TiltedIsing.Impl.RGExternalDraft

end
