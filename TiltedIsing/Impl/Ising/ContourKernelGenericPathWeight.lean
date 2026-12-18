-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourPathTransfer

import Mathlib.Tactic

/-! # Carrier-parametric contour path weights

The transfer-operator estimate used in the contour-kernel switching proof.  The type of contour
is abstract: only a nonnegative transfer matrix, a rooted activity budget, and the ancestor
contraction enter the path sum (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace TiltedIsing.Impl.Ising
attribute [local instance] Classical.propDecidable

/-- A carrier-parametric form of the contour path-weight estimate.  `T` records incompatibility
and the weighted activity of the next contour; `m` is the positive contour size used in the
ancestor budget. -/
theorem contourCarrierPathWeightBound_of_budgets
    {C V : Type*} [Fintype C]
    (T : C → C → ℝ) (w m : C → ℝ) (hits : V → C → Prop)
    (A : Finset V) (κ η : ℝ)
    (hT : ∀ γ δ, 0 ≤ T γ δ)
    (hw : ∀ γ, 0 ≤ w γ)
    (hm : ∀ γ, 1 ≤ m γ)
    (hκ : 0 ≤ κ) (hκ' : κ < 1)
    (hη : 0 ≤ η)
    (hancestor : ∀ γ, (∑ δ, T γ δ * m δ) ≤ κ * m γ)
    (hroot : ∀ v ∈ A, (∑ γ, if hits v γ then w γ * m γ else 0) ≤ η) :
    Summable (contourWindowPathLevel T w hits A) ∧
      (∑' n, contourWindowPathLevel T w hits A n) ≤
        2 * (A.card : ℝ) * η / (1 - κ) := by
  exact contourPathWeightBound_of_budgets T w m hits A κ η
    hT hw hm hκ hκ' hη hancestor hroot

/-- The concrete exponential transfer matrix obtained from a contour type, mass, activity and
incompatibility relation.  Repeated contour types are retained in the transfer walks. -/
noncomputable def contourCarrierTransfer {C : Type*}
    (incompatible : C → C → Prop) (activity : C → ℝ) : C → C → ℝ :=
  fun γ δ => if incompatible γ δ then activity δ else 0

/-- The carrier-parametric path estimate in source notation.  The two analytic inputs are the
uniform ancestor budget and the per-window-root budget. -/
theorem contourCarrierExponentialPathWeightBound
    {C V : Type*} [Fintype C]
    (incompatible : C → C → Prop) (mass : C → ℝ) (activity : C → ℝ)
    (hits : V → C → Prop) (A : Finset V) (κ η : ℝ)
    (hincompat : ∀ γ δ : C, 0 ≤ activity δ)
    (hmass : ∀ γ, 1 ≤ mass γ)
    (hκ : 0 ≤ κ) (hκ' : κ < 1)
    (hη : 0 ≤ η)
    (hancestor : ∀ γ,
      (∑ δ, contourCarrierTransfer incompatible activity γ δ * mass δ) ≤ κ * mass γ)
    (hroot : ∀ v ∈ A,
      (∑ γ, if hits v γ then activity γ * mass γ else 0) ≤ η) :
    Summable (contourWindowPathLevel
      (contourCarrierTransfer incompatible activity) activity hits A) ∧
      (∑' n, contourWindowPathLevel
        (contourCarrierTransfer incompatible activity) activity hits A n) ≤
        2 * (A.card : ℝ) * η / (1 - κ) := by
  apply contourCarrierPathWeightBound_of_budgets
    (contourCarrierTransfer incompatible activity) activity mass hits A κ η
  · intro γ δ
    dsimp [contourCarrierTransfer]
    split_ifs
    · exact hincompat γ δ
    · exact le_rfl
  · exact fun γ => hincompat γ γ
  · exact hmass
  · exact hκ
  · exact hκ'
  · exact hη
  · exact hancestor
  · exact hroot

end TiltedIsing.Impl.Ising
end
