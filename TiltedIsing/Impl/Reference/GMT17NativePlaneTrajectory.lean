-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedUpdate
import Mathlib.Tactic

/-! # GMT17's plane quartic trajectory for Proposition 10

| Convention | Lean representation |
| --- | --- |
| Sector | `P₀` of the zero-source flow, with the vacuum discarded |
| Scale | `j: ℕ` means `h = -j` and integrating it produces `j+1` |
| Majorana order | `Fin 4` in paper order 1, 2, 3, 4, with blocks (1,2) and (3,4) |
| Fourier character | `exp(-i p·(x-y))` for the line, `exp(+i p·r)` for the rooted kernel transform |
| Top cutoff | Product in (C.2) |
| Inner cutoff | Central radial lift of (C.3), dilated before periodization |
| Width | `π/6` for the top and inner cutoffs |
| Incoming ratio | `z_h = Z_{h-1}/Z_h - 1` read from the input; used in (6.45) and (6.46) |
| Outgoing readout | `(l_{h-1}, z_{h-1})` from the connected output, so `λ_{h-1} = l_{h-1}/(1+z_{h-1})²` |
| | Covariance half from (6.4), (6.43), and (6.81) |
| | `a_γ = i z_h` and `b_γ = (-1)^γ z_h` in paper labels, following (6.21) and (B.8) |
| Initial coupling | Paper's plaquette coupling `a`, with `v = -32(exp a - 1)` from (6.50) |

The witnesses are plane kernels on `ℤ²`. Remark 14 and p. 65 specify
the continuation of the mass-independent quartic and field recursion.
The bare sum uses finite proper intervals of arbitrary length.
The normalization absorbs only the kinetic action, so the quartic
localization and its remainder reassemble the full quartic input.

The relation records convergence of the spatial readouts and of the
grouped connected sums needed to make the recursion meaningful. The
outer insertion series of (6.52) is unconditional. At a fixed
insertion count, the top-shell sum is over the bare connected
Pfaffians. The later sums are unconditional over groups of
(6.58)–(6.65), with the finite signed field differences kept inside
each group through contraction. The output uses the alternating
ordered-word representative of (6.5)–(6.6).
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- Nonzero field rescaling and pointwise nonzero dressing denominator
in (6.40), (6.45), and (6.46). -/
def PlaneDressingDefined (j : ℕ) (K : PlaneKernel) : Prop :=
  1 + planeRatio K ≠ 0 ∧
    ∀ p : ℝ × ℝ, 1 + planeRatio K * (cutoffLift j p : ℂ) ≠ 0

/-- All localization and update conditions at one plane scale. -/
structure PlaneTrajectoryStep (j : ℕ) (K : ℕ → PlaneKernel) (U : PlaneKernel) (w : ℝ) : Prop where
  alternating : PlaneAlternating (K j)
  translationInvariant : PlaneTranslationInvariant (K j)
  spatialSums : PlaneReadoutsSummable (K j)
  kineticForm : PlaneKineticForm (K j)
  dressing : PlaneDressingDefined j (K j)
  quartic : planeNormalizedQuartic (K j) = (w : ℂ)
  connected : PlaneGroupedConnectedUpdate K j U

/-- The zero-source, `P₀` plane trajectory of (6.10)–(6.17), (6.33),
and (6.43)–(6.53), initialized at the bare plaquette parameter `a`.
The real sequence is the readout of the same history of kernels.
Existence of such a history is part of the relation. -/
def HasPlaneTrajectory (a : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ K : ℕ → PlaneKernel, K 0 = planeBare a ∧
    ∀ j : ℕ, PlaneTrajectoryStep j K (K (j + 1)) (w j)

/-- The whole kernel history is determined by the bare kernel. The
induction retains the entire prefix used to evaluate (6.58). -/
theorem planeTrajectoryHistory_unique {a : ℝ} {K K' : ℕ → PlaneKernel} {w w' : ℕ → ℝ}
    (hK : K 0 = planeBare a) (hK' : K' 0 = planeBare a)
    (hstep : ∀ j, PlaneTrajectoryStep j K (K (j + 1)) (w j))
    (hstep' : ∀ j, PlaneTrajectoryStep j K' (K' (j + 1)) (w' j)) :
    K = K' := by
  have same (j : ℕ) : ∀ k ≤ j, K k = K' k := by
    induction j with
    | zero =>
      intro k hk
      rw [Nat.eq_zero_of_le_zero hk, hK, hK']
    | succ j ih =>
      intro k hk
      rcases (Nat.le_succ_iff_eq_or_le.mp hk) with rfl | hk
      · exact planeGroupedConnectedUpdate_unique_of_prefix ih (hstep j).connected (hstep' j).connected
      · exact ih k hk
  exact funext fun j => same j j le_rfl

/-- At fixed bare parameter the plane recursion determines the real
readout, by uniqueness of the grouped sums at each scale. -/
theorem HasPlaneTrajectory.unique {a : ℝ} {w w' : ℕ → ℝ}
    (h : HasPlaneTrajectory a w) (h' : HasPlaneTrajectory a w') : w = w' := by
  obtain ⟨K, hK, hstep⟩ := h
  obtain ⟨K', hK', hstep'⟩ := h'
  have same := planeTrajectoryHistory_unique hK hK' hstep hstep'
  funext j
  apply Complex.ofReal_injective
  rw [← (hstep j).quartic, same, (hstep' j).quartic]

/-- The free model follows the recursion at every scale. -/
theorem hasPlaneTrajectory_zero : HasPlaneTrajectory 0 (fun _ => 0) := by
  refine ⟨fun _ => 0, planeBare_zero.symm, fun j => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, planeGroupedConnectedUpdate_zero j⟩
  · simp [PlaneAlternating]
  · simp [PlaneTranslationInvariant]
  · refine ⟨?_, fun γ => ⟨?_, ?_, ?_⟩⟩
    · exact summable_zero.congr (fun x => by simp [planeQuarticTerm])
    · exact summable_zero.congr (fun r => by simp [planeRootedQuadratic])
    · exact summable_zero.congr (fun r => by simp [planeSineTerm, planeRootedQuadratic])
    · exact summable_zero.congr (fun r => by simp [planeSineTerm, planeRootedQuadratic])
  · simp [PlaneKineticForm]
  · simp [PlaneDressingDefined]
  · simp [planeNormalizedQuartic]

end TiltedIsing.Impl.Reference.GMT17Native
