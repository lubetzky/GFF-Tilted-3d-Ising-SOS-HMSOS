-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBItem5NamedDegree

/-! # Common predecessor bounds at the named Item 5 degree -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 Packet3.Item5PrescribedExpansion FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference.Packet7R1

/-- The named degree retains the two-source predecessor estimate from the
same choice that provides the uniform Item 5 cost. -/
theorem packet8RouteBItem5CostAndTwoSourceMassAt_with_namedDegree
    {c₁ cΓ κ₀ ρ Cend Cz Cs Ujet : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ₀ : 0 < κ₀) (hρ : 0 < ρ) (hE : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs)
    (hUjet : 0 ≤ Ujet) :
    ∃ k ε κVac bVac : ℝ, 0 < ε ∧ 0 < κVac ∧ 8 * Real.sqrt cΓ ≤ bVac ∧
      ∀ AD : AdaptedInfraredCutoffData,
      let D := physicalKernelChart AD false
      (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Ujet →
      Packet8RouteBItem5CostAt D c₁ cΓ κ₀ ρ Cend Cz Cs k
        (packet8RouteBItem5Degree h₁ hΓ hκ₀ hρ hE hz hs hUjet) ε ∧
      ∀ (P : Item5PrescribedExpansion D) {δ : ℝ} {j : ℕ},
        0 ≤ δ → δ ≤ ε →
        P.Admissible k (packet8RouteBItem5Degree h₁ hΓ hκ₀ hρ hE hz hs hUjet)
          ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
        ‖(1 + (P.history j).2)⁻¹‖ ≤ 2 →
        ∃ C : ENNReal, C < ⊤ ∧
          let s := infraredScale D.shell j
          Env (fun u (a : Item5RelativeSourceSlot 1) =>
            let p := a.atAnchor u
            a.weight κVac bVac s s u *
              ‖P.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C := by
  let H := packet8RouteBItem5CostAndTwoSourceMassAt_withDegree_of_uniformUnitJet
    h₁ hΓ hκ₀ hρ hE hz hs hUjet
  obtain ⟨ε, κVac, bVac, hε, _, hκVac, hVac, hCost⟩ :=
    Classical.choose_spec (Classical.choose_spec H)
  exact ⟨Classical.choose H, ε, κVac, bVac, hε, hκVac, hVac, hCost⟩

end TiltedIsing.Impl.RG.Weak51
