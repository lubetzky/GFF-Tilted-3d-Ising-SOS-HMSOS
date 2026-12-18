-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementCarriers
public import TiltedIsing.Impl.Transfer.FreeWeightsLiquid

/-! # The free central atom and absolute free normalization on bounded-shape tori -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators Classical

noncomputable section

local instance freeSectorMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The number of black sites, one per fundamental cell of the honeycomb torus.
This is the volume in Lemma 5.41 [`lem:free-central-sector`]; the proof of Lemma 5.41 [`lem:free-central-sector`]. -/
def freeSectorVolume (T : RGTorusShape) : ℝ :=
  Fintype.card (RGTorusBlackVertex T)

/-- The unnormalized free matching mass at the source's density-matched weights
(Lemma 5.41 [`lem:free-central-sector`]). The geometric orientation labels are ordered
`c,b,a`; the weights in the source's dispersion are ordered `a,b,c`. -/
def freeSectorMatchingWeight (ρ : OpenDensitySimplex) {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) : ℝ :=
  ∏ e ∈ M.1, freeWeights ρ e.2.rev

theorem freeSectorMatchingWeight_pos (ρ : OpenDensitySimplex) {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) : 0 < freeSectorMatchingWeight ρ M := by
  have h (i : Fin 3) : 0 < freeWeights ρ i := by
    fin_cases i
    · exact zero_lt_one
    · exact div_pos (Transfer.densitySineWeight_pos ρ 1) (Transfer.densitySineWeight_pos ρ 0)
    · exact div_pos (Transfer.densitySineWeight_pos ρ 2) (Transfer.densitySineWeight_pos ρ 0)
  exact Finset.prod_pos fun e _ => h e.2.rev

/-- The unconditioned free law on the geometric edge-orbit carrier (eq. (5.53) [`eq:free-central-sector`]).
The witness for normalization follows from the attainability of the target counts. -/
def freeSectorMatchingLaw (ρ : OpenDensitySimplex) (T : RGTorusShape)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) : PMF (RGTorusPerfectEdgeMatching T) := by
  let mass (M : RGTorusPerfectEdgeMatching T) := ENNReal.ofReal (freeSectorMatchingWeight ρ M)
  have hpos : 0 < ∑' M, mass M := by
    obtain ⟨M⟩ := hne
    rw [tsum_fintype]
    exact (ENNReal.ofReal_pos.mpr (freeSectorMatchingWeight_pos ρ M)).trans_le
      (Finset.single_le_sum (f := mass) (fun _ _ => bot_le) (Finset.mem_univ M))
  apply PMF.normalize mass hpos.ne'
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top

/-- The absolute free partition sum at `ω̄(ρ)` (the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
def freeSectorPartition (ρ : OpenDensitySimplex) (T : RGTorusShape) : ℝ :=
  ∑ M : RGTorusPerfectEdgeMatching T, freeSectorMatchingWeight ρ M

/-- The bulk pressure of the same `a = 1` dispersion (Lemma 5.38 [`lem:deleted-determinant-comparison`]; the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
def freeSectorPressure (ρ : OpenDensitySimplex) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ *
    ∫ k in momentumSquare, Real.log ‖freeDispersion (freeWeights ρ) k‖ ∂(volume.prod volume)

/-- Statement — Lemma 5.41 [`lem:free-central-sector`].
The standing compact density set and shape bound are fixed first (Definition 4.3 [`def:rg-admissible`]; §5.5.3 [`sec:fixed-sector-limit`]). The mass constant and scale threshold precede the scale, torus,
counts and density. The torus has scale `N` and the prescribed shape bound.
`hk` expresses attainability and yields nonemptiness for the free law.
The density equality reads the geometric counts in source weight order.
The last line is the unconditioned law's mass of the exact count event. -/
def FreeCentralSectorMassStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ shapeBound : ℝ,
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N →
        ∀ T : RGTorusShape, (T.scale : ℕ) = N → rgTorusShapeNorm T ≤ shapeBound →
          ∀ (counts : Fin 3 → ℕ)
            (hk : ∃ M : RGTorusPerfectEdgeMatching T,
              rgTorusPerfectMatchingOrientationCounts M = counts)
            (ρ : OpenDensitySimplex), ρ ∈ K →
            (∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T) →
            c₀ ≤ coefficientRgPMFEventMass
              (freeSectorMatchingLaw ρ T (hk.elim fun M _ => ⟨M⟩))
              (fun M => rgTorusPerfectMatchingOrientationCounts M = counts)

/-- Statement — free lower instance of eq. (5.51) [`eq:canonical-normalization-bound`] as used in the proof of Proposition 5.42 [`prop:interacting-central-sector`]. Same compact set, shape bound,
scale threshold and admissible data as for the free central atom. The
normalization here is the positive, unconditioned partition sum and the
right-hand side uses the bulk free pressure in its actual weight gauge.
The proof averages the log determinant over unitary twists, using the
characteristic-polynomial product and Ronkin-pressure method of
Kenyon–Okounkov–Sheffield, §3.2.1–3.2.2.
(R. Kenyon, A. Okounkov, S. Sheffield, Dimers and amoebae, Ann. of Math.
163 (2006), arXiv:math-ph/0311005). -/
def FreeCanonicalNormalizationLowerStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ shapeBound : ℝ,
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N →
        ∀ T : RGTorusShape, (T.scale : ℕ) = N → rgTorusShapeNorm T ≤ shapeBound →
          ∀ (counts : Fin 3 → ℕ),
            (∃ M : RGTorusPerfectEdgeMatching T,
              rgTorusPerfectMatchingOrientationCounts M = counts) →
            ∀ ρ : OpenDensitySimplex, ρ ∈ K →
              (∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T) →
              c * Real.exp (freeSectorVolume T * freeSectorPressure ρ) ≤
                freeSectorPartition ρ T

end

end TiltedIsing.Impl.RG

end
