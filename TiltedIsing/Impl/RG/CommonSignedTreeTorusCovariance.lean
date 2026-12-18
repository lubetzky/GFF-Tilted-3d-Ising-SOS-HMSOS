-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellDecay
import Mathlib.Tactic

/-! # The regular twisted physical covariance

The proof of Lemma 5.20 [`lem:running-curvature`]ff. Relative momenta are in the shifted reciprocal grid of
each flavor. Only the annular modes enter the shell sum.
-/

public section

open Classical
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The regular annular modes in the reciprocal grid shifted by the
residual twist of the flavor. The terminal zero is outside this set. -/
@[expose] noncomputable def physicalTorusRegularModes
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : AddChar (ℤ × ℤ) ℂ)
    (D : AdaptedInfraredCutoffData) (j : ℕ) : Finset (AddChar Q[Γ] ℂ) :=
  Finset.univ.filter (fun χ => infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ) ∈
    adaptedInfraredMomentumAnnulus D j)

/-- Modes below the inner radius, including the selected exact zero,
are excluded from the regular shell carrier. -/
theorem physicalTorusRegularModes_excludes_inner
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : AddChar (ℤ × ℤ) ℂ)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (χ : AddChar Q[Γ] ℂ)
    (hχ : momentumNorm (D.A (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ))) <
      infraredScale D.shell j / 2) :
    χ ∉ physicalTorusRegularModes Γ τ D j := by
  intro h
  exact (not_le_of_gt hχ) (Finset.mem_filter.mp h).2.1

/-- The twisted regular-mode covariance, with the two derivative
symbols in their original order. -/
@[expose] noncomputable def physicalTorusRegularShell
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : AddChar (ℤ × ℤ) ℂ)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (w : Fin 2) (m m' : JetMultiIndex) (x : Q[Γ]) : ℂ :=
  let D := physicalNativeShellChart A
  let p := fun χ => infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
  let lift := infraredTorusImageEquiv Γ (x, 0)
  let g := criticalComplexShells D (physicalShellRatio h) false j
  (Fintype.card Q[Γ] : ℂ)⁻¹ * ∑ χ ∈ physicalTorusRegularModes Γ τ D j,
    jetShellJetSymbol w (g w) m m' (p χ) *
      Complex.exp (Complex.I * (momentumPairing (p χ) (lift.1, lift.2) : ℂ))

/-- The physical spectral covariance agrees with the exact finite Fourier
operator. The omitted modes have zero shell numerator. -/
theorem physicalTorusRegularShell_eq_grid
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : AddChar (ℤ × ℤ) ℂ)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (w : Fin 2) (m m' : JetMultiIndex) (x : Q[Γ]) :
    let D := physicalNativeShellChart A
    let g := criticalComplexShells D (physicalShellRatio h) false j
    physicalTorusRegularShell Γ τ A j h w m m' x = jetFiniteVolumeShellJet Γ τ (g w) w m m' x := by
  intro D g
  let p := fun χ => infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
  let lift := infraredTorusImageEquiv Γ (x, 0)
  change _ * (∑ χ ∈ physicalTorusRegularModes Γ τ D j,
    jetShellJetSymbol w (g w) m m' (p χ) *
      Complex.exp (Complex.I * (momentumPairing (p χ) (lift.1, lift.2) : ℂ))) =
    _ * (∑ χ : AddChar Q[Γ] ℂ,
    jetShellJetSymbol w (g w) m m' (p χ) *
      Complex.exp (Complex.I * (momentumPairing (p χ) (lift.1, lift.2) : ℂ)))
  congr 1
  apply Finset.sum_subset (Finset.subset_univ _)
  intro χ _ hχ
  have hout : p χ ∉ adaptedInfraredMomentumAnnulus D j := by
    simpa only [physicalTorusRegularModes, Finset.mem_filter, Finset.mem_univ, true_and] using hχ
  have hs : Function.support (g w) ⊆ adaptedInfraredMomentumAnnulus D j :=
    jetWickAdaptedRunningMultiplier_support D j w _ _ _ false
  have hz : g w (p χ) = 0 :=
    Function.notMem_support.mp (fun hmem => hout (hs hmem))
  simp [jetShellJetSymbol, hz]

/-- The regular covariance in the periodic gauge used by finite
Berezin contractions. -/
@[expose] noncomputable def physicalTorusGaugeShell
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : AddChar (ℤ × ℤ) ℂ)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (w : Fin 2) (m m' : JetMultiIndex) (x : Q[Γ]) : ℂ :=
  τ (infraredTorusImageEquiv Γ (x, 0)) * physicalTorusRegularShell Γ τ A j h w m m' x

/-- The regular-mode filter is compatible with the quotient gauge. -/
theorem physicalTorusGaugeShell_eq_grid
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : AddChar (ℤ × ℤ) ℂ)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (w : Fin 2) (m m' : JetMultiIndex) (x : Q[Γ]) :
    let D := physicalNativeShellChart A
    let g := criticalComplexShells D (physicalShellRatio h) false j
    physicalTorusGaugeShell Γ τ A j h w m m' x = finiteVolumeJetGaugeShell Γ τ (g w) w m m' x := by
  intro D g
  unfold physicalTorusGaugeShell finiteVolumeJetGaugeShell
  rw [physicalTorusRegularShell_eq_grid]

/-- The actual regular covariance has the discrete Gram bound with
the direct-period geometry and the positive stopping radius. -/
theorem physicalTorusGaugeShell_gram_of_shellBounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
    (B b N cstar : ℝ) (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hc : 0 < cstar)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (κ c₁ cΓ : ℝ) (w : Fin 2)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart A) j < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart A) j κ c₁ cΓ
      (criticalComplexShells (physicalNativeShellChart A) (physicalShellRatio h) false j))
    (hstop : cstar ≤ N * infraredScale (physicalNativeShellChart A).shell j) :
    let s := infraredScale (physicalNativeShellChart A).shell j
    let L := max 1 ‖jetAdaptedMomentumInverse (physicalNativeShellChart A)‖
    let C := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * L ^ 2 * c₁
    ∃ U W : JetMultiIndex → Q[Γ] → EuclideanSpace ℂ (AddChar Q[Γ] ℂ),
      (∀ m m' x y, physicalTorusGaugeShell Γ τ A j h w m m' (x - y) =
        ⟪U m x, W m' y⟫_ℂ) ∧
      (∀ m x, ‖U m x‖ ≤ Real.sqrt (C * s) * (2 * L * s) ^ m.order) ∧
      (∀ m y, ‖W m y‖ ≤ Real.sqrt (C * s) * (2 * L * s) ^ m.order) := by
  intro s L C
  simp_rw [physicalTorusGaugeShell_eq_grid]
  exact sourceRGShellBounds_quotient_gram Γ P B b N cstar hB hb hN hc hupper hlower
    τ hτ (physicalNativeShellChart A) j κ c₁ cΓ _ w hm hg hstop

/-- One short lifted displacement of the actual truncated covariance has
the first winding exponential. The two operator entries use the same
native multiplier, including curvature normalization. -/
theorem physicalTorusRegularShell_winding_of_shellBounds
    (A : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hc : 0 < cstar) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
      (N : ℝ), 0 < N →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
      ∀ (τ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖τ z‖ = 1) →
      ∀ j (h : ConditionalRenormalizedTreesHistoryCoordinates j) c₁ cΓ,
        let D := physicalNativeShellChart A
        let g := criticalComplexShells D (physicalShellRatio h) false j
        let s := infraredScale D.shell j
        ‖jetAdaptedMomentumInverse D‖ * (4*s) < Real.pi →
        SourceRGShellBounds D j κ c₁ cΓ g → cstar ≤ N * s →
        ∀ w m m' (x : Q[Γ]),
          let y := infraredTorusImageEquiv Γ (x, 0)
          momentumNorm (y.1, y.2) ≤ b*N/4 →
          let f := jetShellMultiplierJets (fun ν => jetShellInverseDensity 1 (g ν)) m m' w
          ‖physicalTorusRegularShell Γ τ A j h w m m' x - f y‖ ≤
            M * c₁ * s ^ (1 + m.order + m'.order) * Real.exp (-a * Real.sqrt (N*s)) := by
  let D := physicalNativeShellChart A
  obtain ⟨M,a,hM,ha,hwind⟩ := sourceRGShellBounds_shortImage_le D κ b cstar hκ hb hc
  refine ⟨M,a,hM,ha,?_⟩
  intro Γ inst P N hN hlower τ hτ j h c₁ cΓ D' g s hm hg hstop w m m' x y hy f
  have hm' : jetWickAdaptedRadius D' j < Real.pi := by
    have hs : 0 < s := div_pos D'.shell.dStar.property (by positivity)
    change ‖jetAdaptedMomentumInverse D'‖ * (2*s) < Real.pi
    exact (mul_le_mul_of_nonneg_left (show 2*s ≤ 4*s by linarith) (norm_nonneg _)).trans_lt hm
  rw [physicalTorusRegularShell_eq_grid,
    sourceRGShellBounds_grid_eq_periodization Γ τ hτ D' j κ c₁ cΓ g w m m' hm' hg,
    ← infraredTorusImageCovariance_lift]
  exact hwind Γ P N hN hlower τ hτ j c₁ cΓ g hm hg hstop w m m' y hy

end TiltedIsing.Impl.RG.Packet3

