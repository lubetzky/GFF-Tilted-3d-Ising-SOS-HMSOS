-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWColumnIdentities
public import TiltedIsing.Impl.KSW.KSWSimpson
public import TiltedIsing.Impl.KSW.KSWNodeData
public import TiltedIsing.External.Defs.KSWNearestNode
public import TiltedIsing.External.Defs.KSWBulk
public import TiltedIsing.External.Defs.KSWCharacterGrid
public import TiltedIsing.External.Defs.KSWTransformed

/-! # Definitions for KSW Lemma 6.3

The model log-symbol `log P̃(e^{2πir}, e^{2πis})`, the rectangular model lattice
`h(φ+ℤ) × h(ψ+ℤ)`, and the model sum `Π_V = ∑_{v∈V} (avg^h − avgint^h) log P̃ (v)` of
KSW (Lemma 6.3). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open scoped Classical

noncomputable section

/-- `log P̃(e^{2πir}, e^{2πis})` for the model symbol of the Hessian `A` (Eq. (61)). -/
def kswPrect (A : Hessian) (r s : ℝ) : ℝ :=
  Real.log ‖kswModelSymbol A (kswCirc (2 * Real.pi * r)) (kswCirc (2 * Real.pi * s))‖

/-- The rectangular model lattice `h(φ+ℤ) × h(ψ+ℤ)`. -/
def kswModelGrid (h φ ψ : ℝ) : Set (ℝ × ℝ) :=
  {v | ∃ i j : ℤ, v = (h * ((i : ℝ) + φ), h * ((j : ℝ) + ψ))}

/-- The model sum `Π_V = ∑_{v ∈ V} (avg^h − avgint^h) log P̃ (v)`: Simpson stencil minus cell mean,
spacing `h`. -/
def kswPiV (h : ℝ) (A : Hessian) (V : Finset (ℝ × ℝ)) : ℝ :=
  ∑ v ∈ V, (kswSimp2 (kswPrect A) v.1 v.2 h - kswCellAvg2 (kswPrect A) v.1 v.2 h)

/-- `𝐋_μ`-containment: `V` contains every model lattice point with sup-norm at most `μ`, is
contained in the model lattice, and lies in the square `𝐇 = [-1/2,1/2]²`. -/
def KSWAdmissibleSet (h φ ψ μ : ℝ) (V : Finset (ℝ × ℝ)) : Prop :=
  (∀ v ∈ V, v ∈ kswModelGrid h φ ψ ∧ |v.1| ≤ 1 / 2 ∧ |v.2| ≤ 1 / 2) ∧
  ∀ v ∈ kswModelGrid h φ ψ, |v.1| ≤ μ → |v.2| ≤ μ → v ∈ V

end

end TiltedIsing.KSWDraft

end
