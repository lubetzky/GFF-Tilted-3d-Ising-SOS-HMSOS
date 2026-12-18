-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.Basic

/-! # Candidate reference two-point asymptotics

GMT20 (4.17)–(4.20), arXiv:1904.07526, §4.2. The dictionary uses
the native ordered bilinears (4.10), the covariance and quartic
normalizations of (4.3) and (4.9), and the order (4.16). The lattice
comparison in (6.152) concerns the GMT20 dimer and is distinct
from the separated-point continuum assertion below.
-/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Topology

/-- The finite connected two-insertion readout of GMT20 (4.15).
The partition value records the domain of the connected expectation. -/
structure GMT20TwoPointCutoffs where
  partition : Set.Ici (1 : ℝ) → ℕ → ℂ
  connected : Set.Ici (1 : ℝ) → ℕ → Bool → Bool → Bool → (ℝ × ℝ) → ℂ

/-- The iterated limit in GMT20 (4.16), on nonzero partitions. -/
@[expose] def GMT20TwoPointCutoffs.HasLimit (Q : GMT20TwoPointCutoffs)
    (mass ω ω' : Bool) (x : ℝ × ℝ) (S : ℂ) : Prop :=
  ∃ U : Set.Ici (1 : ℝ) → ℂ,
    (∀ᶠ L in atTop, (∀ᶠ N in atTop, Q.partition L N ≠ 0) ∧
      Tendsto (fun N => Q.connected L N mass ω ω' x) atTop (𝓝 (U L))) ∧
    Tendsto U atTop (𝓝 S)

/-- The fixed dispersion and field factors of GMT20 (4.17)–(4.20).
The inputs are in the paper's physical position coordinates. -/
structure GMT20TwoPointChart where
  Z : {z : ℝ // 0 < z}
  Δ : {d : ℝ // 0 < d}
  phi : Bool → (ℝ × ℝ) → ℂ
  phi_ne_zero : ∀ ω x, x ≠ 0 → phi ω x ≠ 0

/-- The anomaly coefficient in GMT20 (4.18). -/
@[expose] noncomputable def gmt20ReferenceTau (Δ g : ℝ) : ℝ :=
  -g / (4 * Δ * Real.pi)

/-- The exponent in GMT20 (4.20). -/
@[expose] noncomputable def gmt20ReferenceNu (τ : ℝ) : ℝ :=
  (1 - τ) / (1 + τ)

/-- Euclidean length in the two physical coordinates of (4.17). -/
@[expose] noncomputable def gmt20ReferenceLength (x : ℝ × ℝ) : ℝ :=
  Real.sqrt (x.1 ^ 2 + x.2 ^ 2)

/-- Candidate for GMT20 (4.17)–(4.20) at a fixed coupling
in the domain of the anomaly denominators. -/
@[expose] def GMT20ReferenceTwoEdgeAsymptoticsCandidate
    (P : GMT20TwoPointChart) (Q : GMT20TwoPointCutoffs) (g : ℝ) (B : ℂ)
    (_hτ : |gmt20ReferenceTau P.Δ.val g| < 1) : Prop :=
  let τ := gmt20ReferenceTau P.Δ.val g
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : Bool, ∀ x : ℝ × ℝ, x ≠ 0 →
    ∃ Sd Sm : ℂ,
      Q.HasLimit false ω ω x Sd ∧ Q.HasLimit true ω (!ω) x Sm ∧
      ‖Sd - (1 : ℂ) /
        ((4 * Real.pi ^ 2 * P.Z.val ^ 2 * (1 - τ ^ 2) : ℝ) * P.phi ω x ^ 2)‖
        ≤ C * gmt20ReferenceLength x ^ (-3 : ℝ) ∧
      ‖Sm - B / ((4 * Real.pi ^ 2 * P.Z.val ^ 2 *
        ‖P.phi ω x‖ ^ (2 * gmt20ReferenceNu τ) : ℝ) : ℂ)‖
        ≤ C * gmt20ReferenceLength x ^ (-(2 + 1 / 2) : ℝ)

/-- Small-coupling form of (4.17)–(4.20) with an analytic mass
amplitude. The cutoff family varies only the bare quartic coupling. -/
@[expose] def GMT20ReferenceTwoEdgeFamilyCandidate
    (P : GMT20TwoPointChart) (Q : ℝ → GMT20TwoPointCutoffs) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ → ℂ, AnalyticAt ℝ B 0 ∧ B 0 = 1 ∧
    ∀ g : ℝ, |g| < ε →
      ∃ hτ : |gmt20ReferenceTau P.Δ.val g| < 1,
        GMT20ReferenceTwoEdgeAsymptoticsCandidate P (Q g) g (B g) hτ

end TiltedIsing.Impl.RG
