-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingDerivativeTails

/-! # A common size and spatial cutoff for the moving one-edge derivative -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge
open scoped ENNReal Topology

/-- Choose a common integer cutoff for both exponential tail factors. -/
theorem torusFirstTrees_movingDerivativeReserveCutoff_exists
    (m η : ℝ) (hm : 0 < m) (hη : 0 < η)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, (ENNReal.ofReal (Real.exp (-η*Q)) + ENNReal.ofReal (Real.exp (-m*Q))) * B <
      ENNReal.ofReal ε := by
  have hlim (a : ℝ) (ha : 0 < a) :
      Tendsto (fun q : ℕ => Real.exp (-a*(q : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr ha))
  have h := ((hlim η hη).add (hlim m hm)).mul_const B.toReal
  have hsmall : ∀ᶠ q : ℕ in atTop,
      (Real.exp (-η*q) + Real.exp (-m*q)) * B.toReal < ε :=
    h.eventually_lt_const (by simpa using hε)
  obtain ⟨Q, hQ⟩ := hsmall.exists
  refine ⟨Q, ?_⟩
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← ENNReal.ofReal_toReal hB,
    ← ENNReal.ofReal_mul (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hQ

/-- A finite footprint mass cap determines one cutoff for the entire
one-edge derivative tail, uniformly over the tori and running parameters
satisfying that cap. The positive radius multiplying the derivative is
the same as the one used in the saturated mass (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingDerivativeCutoff_exists_of_massBound
    (a s η ρ : ℝ) (ha : 0 ≤ a) (hs : 0 < s - 2*a) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ,
      ∀ {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
        (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
        (rB rW : ℝ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
        (base : TorusFirstTreesInput T J → ℂ)
        (root : QuotientHexVertex (rgPeriodLattice T.basis)) (E : RGTorusEdgeOrbit T),
        torusFirstTreesMovingFullFootprintRootedMass w y fast slow rB rW s η ρ out base root ≤ B →
        let Γ := rgPeriodLattice T.basis
        let support := torusFirstTreesInputSupport (T := T) (F := J)
        let marked (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T J)) (U : Finset (Fin (2*d))) :=
          deriv (fun t : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
            (fun f => if f = E then t else 0) U) 0
        (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T J),
          (∑ U : Finset (Fin (2*d)),
            let S := (Finset.univ.biUnion fun j => support (i.2 j)) ∪ U.image out
            let ell : Finset (QuotientHexVertex Γ) → ℝ := torusFirstTreesQuotientTreeLength Γ Prod.fst
            if out.symm root ∈ U ∧
              ((Q : ℝ) ≤ ∑ j, ((support (i.2 j)).card : ℝ) ∨ (Q : ℝ) ≤ ell S) then
              ENNReal.ofReal (ρ * ‖marked i U‖ * Real.exp (a * ell (U.image out))) else 0) /
            ((i.1+1).factorial : ℝ≥0∞)) < ENNReal.ofReal ε := by
  obtain ⟨Q, hQ⟩ := torusFirstTrees_movingDerivativeReserveCutoff_exists (s-2*a) η hs hη B hB ε hε
  refine ⟨Q, ?_⟩
  intro T J d w y fast slow rB rW out base root E hmass
  exact ((torusFirstTrees_movingDerivativeTail_le_of_reservedMass w y fast slow rB rW
    a s η ρ Q Q ha hs.le hη.le hρ out base root E).trans
    (mul_le_mul_of_nonneg_left hmass bot_le)).trans_lt hQ

end TiltedIsing.Impl.RG
