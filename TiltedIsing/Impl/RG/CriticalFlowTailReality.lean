-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTailRecursion
public import TiltedIsing.Impl.RG.CriticalFlowBallAdmissibility
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! # Reality of backward summation (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]) -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem criticalGeometricTail_fixed {c : ℝ} (hc : 0 ≤ c) (hclt : c < 1)
    (conj : E →L[ℝ] E) (f : CriticalBoundedSequence E) (hf : ∀ j, conj (f j) = f j)
    (j : ℕ) : conj (criticalGeometricTail hc hclt f j) = criticalGeometricTail hc hclt f j := by
  change conj (∑' n : ℕ, c ^ n • f (j + n)) = ∑' n : ℕ, c ^ n • f (j + n)
  have hs : Summable (fun n : ℕ => c ^ n • f (j + n)) := by
    apply ((summable_geometric_of_lt_one hc hclt).mul_right ‖f‖).of_norm_bounded
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc n)]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero f _) (pow_nonneg hc n)
  rw [conj.map_tsum hs]
  simp only [map_smul, hf]

variable {Eν Ev : Type*} [NormedAddCommGroup Eν] [NormedAddCommGroup Ev]
  [NormedSpace ℝ Eν] [NormedSpace ℝ Ev] [CompleteSpace Eν] [CompleteSpace Ev]

/-- Real histories are fixed by the two Fermi-label conjugations on
the quadratic jets. The quartic increment is already real. -/
@[expose] def CriticalTailReal (conjν : Eν →L[ℝ] Eν) (conjv : Ev →L[ℝ] Ev)
    (x : CriticalTailCoordinates Eν Ev) : Prop :=
  (∀ j, conjν (x.1 j) = x.1 j) ∧ (∀ j, conjv (x.2.1 j) = x.2.1 j)

/-- The geometric sums preserve reality once the forcing does, since the
series converge absolutely and the weights are real. -/
theorem criticalBackwardOperator_preservesReality_of_forcingReality
    (conjν : Eν →L[ℝ] Eν) (conjv : Ev →L[ℝ] Ev)
    (f : CriticalTailCoordinates Eν Ev) (hf : CriticalTailReal conjν conjv f) :
    CriticalTailReal conjν conjv (criticalBackwardOperator f) := by
  constructor
  · intro j
    change conjν ((-1 / 2 : ℝ) • criticalGeometricTail
      criticalTailHalf_nonneg criticalTailHalf_lt_one f.1 j) = _
    rw [map_smul, criticalGeometricTail_fixed _ _ conjν f.1 hf.1]
    rfl
  · intro j
    change conjv (-criticalGeometricTail
      criticalTailRatio_pos.le criticalTailRatio_lt_one f.2.1 j) = _
    rw [map_neg, criticalGeometricTail_fixed _ _ conjv f.2.1 hf.2]
    rfl

omit [CompleteSpace Eν] [CompleteSpace Ev] in
/-- The Fermi-label relations define a closed real subspace in the max norm. -/
theorem criticalTailReal_isClosed
    (conjν : Eν →L[ℝ] Eν) (conjv : Ev →L[ℝ] Ev) :
    IsClosed {x : CriticalTailCoordinates Eν Ev | CriticalTailReal conjν conjv x} := by
  let : Fact ((1 : ENNReal) ≤ ∞) := ⟨le_top⟩
  have hν (j : ℕ) : Continuous (fun x : CriticalTailCoordinates Eν Ev => x.1 j) :=
    (lp.evalCLM ℝ (fun _ : ℕ => Eν) ∞ j).continuous.comp continuous_fst
  have hv (j : ℕ) : Continuous (fun x : CriticalTailCoordinates Eν Ev => x.2.1 j) :=
    (lp.evalCLM ℝ (fun _ : ℕ => Ev) ∞ j).continuous.comp
      (continuous_fst.comp continuous_snd)
  have hs : {x : CriticalTailCoordinates Eν Ev | CriticalTailReal conjν conjv x} =
      ((⋂ j : ℕ, {x : CriticalTailCoordinates Eν Ev | conjν (x.1 j) = x.1 j}) ∩
        (⋂ j : ℕ, {x : CriticalTailCoordinates Eν Ev | conjv (x.2.1 j) = x.2.1 j})) := by
    ext x
    simp [CriticalTailReal]
  rw [hs]
  exact (isClosed_iInter fun j => isClosed_eq (conjν.continuous.comp (hν j)) (hν j)).inter
    (isClosed_iInter fun j => isClosed_eq (conjv.continuous.comp (hv j)) (hv j))

/-- If the physical forcing preserves reality, the fixed point lies in the
real subspace. The proof applies Banach on the real closed ball. -/
theorem criticalBackwardOperator_realFixedPoint_of_betaBounds
    (conjν : Eν →L[ℝ] Eν) (conjv : Ev →L[ℝ] Ev)
    (F : CriticalTailCoordinates Eν Ev → CriticalTailCoordinates Eν Ev)
    {ρ B L : ℝ} (hρ : 0 ≤ ρ)
    (hsize : ∀ x, ‖x‖ ≤ ρ → ‖F x‖ ≤ B)
    (hlip : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hB : criticalTailConstant * B ≤ ρ / 2) (hL : criticalTailConstant * L ≤ 1 / 2)
    (hreal : ∀ x, ‖x‖ ≤ ρ → CriticalTailReal conjν conjv x → CriticalTailReal conjν conjv (F x)) :
    ∃ x, ‖x‖ ≤ ρ ∧ CriticalTailReal conjν conjv x ∧ criticalBackwardOperator (F x) = x := by
  let T := criticalBackwardOperator ∘ F
  let S := Metric.closedBall (0 : CriticalTailCoordinates Eν Ev) ρ ∩
      {x | CriticalTailReal conjν conjv x}
  have hmem (x : CriticalTailCoordinates Eν Ev) :
      x ∈ S ↔ ‖x‖ ≤ ρ ∧ CriticalTailReal conjν conjv x := by
    simp [S, Metric.mem_closedBall, dist_zero_right]
  have h := criticalBackwardOperator_contracts_of_betaBounds F hρ hsize hlip hB hL
  have hself : Set.MapsTo T S S := by
    intro x hx
    obtain ⟨hx, hr⟩ := (hmem x).mp hx
    exact (hmem (T x)).mpr ⟨h.1 x hx,
      criticalBackwardOperator_preservesReality_of_forcingReality conjν conjv (F x) (hreal x hx hr)⟩
  have hcontract : ContractingWith (1 / 2) (hself.restrict T S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖T x.val - T y.val‖ ≤ ((↑(1 / 2 : NNReal) : ℝ)) * ‖x.val - y.val‖
    exact_mod_cast h.2 x.val y.val ((hmem _).mp x.property).1 ((hmem _).mp y.property).1
  have h0 : 0 ∈ S := (hmem _).mpr ⟨by simpa using hρ, by simp [CriticalTailReal]⟩
  have hc : IsComplete S :=
    (Metric.isClosed_closedBall.inter (criticalTailReal_isClosed conjν conjv)).isComplete
  obtain ⟨x, hx, hfixed, _, _⟩ := hcontract.exists_fixedPoint' hc hself h0 (edist_ne_top _ _)
  exact ⟨x, ((hmem x).mp hx).1, ((hmem x).mp hx).2, hfixed⟩

end TiltedIsing.Impl.RG
