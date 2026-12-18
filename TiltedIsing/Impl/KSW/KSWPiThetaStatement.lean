-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWPiStrip
public import TiltedIsing.External.Defs.KSWShape

/-! # KSW Lemma 6.5: statements only

`kswPiTheta n A R S = n ∑_{r∈R} avg^h (avgprect − intprect)(r)` with `n·avgprect(r) = ∑_{s∈S}
log|P̃(e^{2πir}, e^{2πis})|`, `S` the half-open strip `h(ψ+ℤ) ∩ [−1/2, 1/2)` (`n` points).
`KSWPiThetaStatement` is Lemma 6.5 in the form of the replacement argument (no distance
cutoff): the error is `K / (n^{2/5} 𝐫)` for every `𝐫 > 0`, `𝐫` = Euclidean distance of
`(e^{2πiφ}, e^{2πiψ})` to `(1,1)`. `KSWPiVDecompStatement` is the strip reduction
`Π_V = Π_cts · Π_θ` (Eq. (V) of KSW). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set
open scoped Classical Matrix

noncomputable section

/-- `log Π_θ = ∑_{r∈R} avg^h (n·avgprect − n·intprect)(r)`, `h = 1/n`. -/
def kswPiTheta (n : ℕ) (A : Hessian) (R S : Finset ℝ) : ℝ :=
  ∑ r ∈ R, kswSimp1 (fun r' => (∑ s ∈ S, kswPrect A r' s) - (n : ℝ) * kswIntPrect A r') r
    (1 / (n : ℝ))

/-- Euclidean distance `𝐫` between `(e^{2πiφ}, e^{2πiψ})` and `(1,1)`. -/
def kswDist (φ ψ : ℝ) : ℝ :=
  Real.sqrt (‖kswCirc (2 * Real.pi * φ) - 1‖ ^ 2 + ‖kswCirc (2 * Real.pi * ψ) - 1‖ ^ 2)

/-- The grid specification: `R = h(φ+ℤ) ∩ [−μ,μ]`, `μ = n^{-4/5}`; `S = h(ψ+ℤ) ∩ [−1/2,1/2)`. -/
def KSWGridSpec (n : ℕ) (φ ψ : ℝ) (R S : Finset ℝ) : Prop :=
  (∀ r, r ∈ R ↔ (∃ i : ℤ, r = 1 / (n : ℝ) * ((i : ℝ) + φ)) ∧ |r| ≤ (n : ℝ) ^ (-(4 / 5 : ℝ))) ∧
  (∀ s, s ∈ S ↔ (∃ j : ℤ, s = 1 / (n : ℝ) * ((j : ℝ) + ψ)) ∧ -(1 / 2) ≤ s ∧ s < 1 / 2)

/-- Strip reduction `Π_V = Π_cts Π_θ` on `V = R × S`. -/
def KSWPiVDecompStatement : Prop :=
  ∀ c B : ℝ, 0 < c → ∃ N₀ : ℕ, ∀ A ∈ kswPDSet c B, ∀ n : ℕ, N₀ ≤ n → ∀ φ ψ : ℝ,
    ∀ R S : Finset ℝ, KSWGridSpec n φ ψ R S →
      kswPiV (1 / (n : ℝ)) A (R ×ˢ S) = kswPiCts n A R + kswPiTheta n A R S

/-- **KSW Lemma 6.5** (with the replacement argument, no distance cutoff):
`log Π_θ = 2 log |ϑ₀₀(φ_min τ − ψ_min | τ) / G(q_τ)| + O(n^{-2/5} 𝐫⁻¹)`, `τ = shape A`,
`G(q_τ) = ∏_{j≥1} (1 − e^{2πijτ})`, `−e^{2πiφ} = e^{2πiφ_min}`, `−e^{2πiψ} = e^{2πiψ_min}`,
`φ_min, ψ_min ∈ (−1/2, 1/2]`. -/
def KSWPiThetaStatement : Prop :=
  ∀ c B : ℝ, 0 < c → ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ A ∈ kswPDSet c B, ∀ n : ℕ, N₀ ≤ n →
    ∀ φ ψ φm ψm : ℝ, -(1 / 2) < φm → φm ≤ 1 / 2 → -(1 / 2) < ψm → ψm ≤ 1 / 2 →
      (∃ k : ℤ, φm = φ + 1 / 2 + k) → (∃ l : ℤ, ψm = ψ + 1 / 2 + l) →
      ∀ R S : Finset ℝ, KSWGridSpec n φ ψ R S → 0 < kswDist φ ψ →
        |kswPiTheta n A R S -
          2 * Real.log (‖jacobiTheta₂ ((φm : ℂ) * shape A - (ψm : ℂ)) (shape A)‖ /
            ‖∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * shape A))‖)|
          ≤ K / ((n : ℝ) ^ (2 / 5 : ℝ) * kswDist φ ψ)

end

end TiltedIsing.KSWDraft
