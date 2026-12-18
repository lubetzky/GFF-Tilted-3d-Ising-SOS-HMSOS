-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesFatSupport

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance fatNodeTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The geometric error of the actual six-class presentation (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
def sosFatGeometryError (K β : ℝ) : ℝ :=
  70 / historyRadius β + 32 * (historyThinThreshold β + K * historyLength β / historyBudget β)

theorem sosFatGeometryError_tendsto (K : ℝ) :
    Tendsto (sosFatGeometryError K) atTop (𝓝 0) := by
  have hR : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hi : Tendsto (fun β => 22 / historyRadius β) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hR).const_mul 22
  convert (mixedFatGeometryError_tendsto K).add hi using 1
  · funext β
    dsimp [sosFatGeometryError, mixedFatGeometryError]
    ring
  · simp

/-- The fat geometric and entropy conclusions, with the full already-summed coefficient
budget. All constants and the vanishing error are fixed before the reference and periods
(`prop:sos-mixed-envelopes#fat-geometry-and-entropy`, the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedEnvelopes_fatGeometryEntropy_node :
    ∃ (C D : ℝ) (η : ℝ → ℝ), 0 < C ∧ 0 < D ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr : 0 < historyRadius β / 2),
      (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0 →
        2 * Real.sqrt β < (P.card : ℝ) ∧
        IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
          ⟨η β, hη⟩ ⟨historyRadius β / 2, hr⟩ ∧
        sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ)))) ∧
      (∀ (n Θ₁ Θ₂ : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
        (sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s).Finite ∧
        ((sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s).ncard : ℝ) ≤
          Real.exp ((η β + D / flatTorusSystole n Θ₁ Θ₂) * (s : ℝ))) := by
  obtain ⟨C, β₀, hC, hbudget⟩ := sosEnlargedCoefficient_uniformBudget
  let K := sosFatSixClassConstant
  have hK : 0 < K := sosFatSixClassConstant_pos
  obtain ⟨D, hD, hcount⟩ := mixedPeriodicSixUnions_entropy K hK
  let η := fun β => |mixedRootedEntropyRate K D β| + |sosFatGeometryError K β| + Real.exp (-β)
  have hηlim : Tendsto η atTop (𝓝 0) := by
    simpa only [η, abs_zero, add_zero] using
      (((mixedRootedEntropyRate_tendsto K D).abs).add
        (sosFatGeometryError_tendsto K).abs).add Real.tendsto_exp_neg_atTop_nhds_zero
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have hRatTop : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  refine ⟨C, 2 * D, η, hC, by linarith, hηlim, ?_⟩
  filter_upwards [hcount, eventually_ge_atTop β₀, eventually_ge_atTop (1 : ℝ),
    hd.eventually (eventually_lt_nhds zero_lt_one),
    hRatTop.eventually (eventually_gt_atTop (2 * sosWitnessTorusSystoleConstant)),
    hRatTop.eventually (eventually_ge_atTop 2)] with β hcount hβ₀ hβ hd hRbig hR
  have hη : 0 < η β := by dsimp [η]; positivity
  have hr : 0 < historyRadius β / 2 := by linarith
  have hsys {n Θ₁ Θ₂ : ℕ+} (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) :
      2 < flatTorusSystole n Θ₁ Θ₂ := by
    have hsc := S.torusRadiusBound
    have hc := sosWitnessTorusConstantProperties.2.1
    nlinarith
  have hfat {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (P : Finset (PeriodicTile n Θ₁ Θ₂))
      (hc : sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0) :=
    sosEnlargedFatCoefficient_presentation hβ S P hc hd (hsys S)
  refine ⟨hη, hr, ?_, ?_⟩
  · intro n Θ₁ Θ₂ φ hφ S P hc
    obtain ⟨hsize, _, hconn, hp⟩ := hfat φ hφ S P hc
    obtain ⟨root⟩ := hconn.nonempty
    obtain ⟨p, hp⟩ := hp root.val root.property
    have hδ : 0 ≤ historyThinThreshold β + K * historyLength β / historyBudget β := by
      unfold historyThinThreshold historyLength historyBudget
      positivity
    have hh := p.isFatTorus hR hδ
    rw [hp] at hh
    refine ⟨hsize, hh.mono_error ?_, (hbudget β hβ₀ n Θ₁ Θ₂ φ hφ S P).2⟩
    change sosFatGeometryError K β ≤ η β
    dsimp [η]
    linarith [le_abs_self (sosFatGeometryError K β), abs_nonneg (mixedRootedEntropyRate K D β), Real.exp_pos (-β)]
  · intro n Θ₁ Θ₂ root s
    by_cases hex : ∃ Q, Q ∈ sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s
    · obtain ⟨Q₀, _, φ₀, hφ₀, S₀, P₀, hsize₀, _, hc₀⟩ := hex
      have hs : witnessBudget β ≤ (s : ℝ) := by
        have hh := (hfat φ₀ hφ₀ S₀ P₀ hc₀).2.1
        simpa only [hsize₀, ← TiltedIsing.Impl.RG.markedHistoryBudget_eq] using hh
      obtain ⟨hf, hb⟩ := hcount n Θ₁ Θ₂ s root (hsys S₀).le hs
      let f : (sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s) →
          periodicSixUnionPatterns n Θ₁ Θ₂ (witnessRadius β)
            (β ^ (-(1 / 10 : ℝ)) + K * witnessLength β / witnessBudget β)
            (witnessKappa K β) s root := fun Q => ⟨Q.val, by
        obtain ⟨hroot, φ, hφ, S, P, hsize, hPQ, hc⟩ := Q.property
        have hrootP : root ∈ periodicPatternSupport n Θ₁ Θ₂ P := by
          rw [← hPQ, periodicTilePattern_support] at hroot
          exact hroot
        obtain ⟨p, hp⟩ := (hfat φ hφ S P hc).2.2.2 root hrootP
        have hh : ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
            (historyThinThreshold β + K * historyLength β / historyBudget β)
            (K * historyRadius β ^ 2 / historyLength β) P.card root, p.tiles = Q.val :=
          ⟨p, hp.trans hPQ⟩
        rw [hsize, TiltedIsing.Impl.RG.markedHistoryBudget_eq β] at hh
        exact hh⟩
      have hi : Function.Injective f := by
        intro Q V he
        apply Subtype.ext
        exact congrArg (fun q : periodicSixUnionPatterns n Θ₁ Θ₂ (witnessRadius β)
          (β ^ (-(1 / 10 : ℝ)) + K * witnessLength β / witnessBudget β)
          (witnessKappa K β) s root => q.val) he
      letI := hf
      letI : Finite (sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s) := Finite.of_injective f hi
      refine ⟨Set.toFinite _, ?_⟩
      have hc : ((sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s).ncard : ℝ) ≤
          Nat.card (periodicSixUnionPatterns n Θ₁ Θ₂ (witnessRadius β)
            (β ^ (-(1 / 10 : ℝ)) + K * witnessLength β / witnessBudget β)
            (witnessKappa K β) s root) := by exact_mod_cast Nat.card_le_card_of_injective f hi
      apply (hc.trans hb).trans
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      dsimp [η]
      linarith [le_abs_self (mixedRootedEntropyRate K D β), abs_nonneg (sosFatGeometryError K β), Real.exp_pos (-β)]
    · have he : sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro Q hQ
        exact hex ⟨Q, hQ⟩
      rw [he]
      exact ⟨Set.finite_empty, by simp [Real.exp_nonneg]⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## `prop:sos-mixed-envelopes#fat-geometry-and-entropy`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopes_fatGeometryEntropy_node:
 ∃ (C D: ℝ) (η : ℝ → ℝ), 0 < C ∧ 0 < D ∧ Tendsto η atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr: 0 < historyRadius β / 2),
 (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1) (S: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0 →
 2 * Real.sqrt β < (P.card: ℝ) ∧
 IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)
 ⟨η β, hη⟩ ⟨historyRadius β / 2, hr⟩ ∧
 sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card: ℝ)))) ∧
 (∀ (n Θ₁ Θ₂ : ℕ+) (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ+),
 (sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s).Finite ∧
 ((sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s).ncard: ℝ) ≤
 Real.exp ((η β + D / flatTorusSystole n Θ₁ Θ₂) * (s: ℝ)))
```

* Absolute constants: `∃ C D η` precedes every temperature, period, reference and pattern.
* Large temperature: `∀ᶠ β in atTop`; no datum-dependent threshold is introduced.
* Vanishing geometric and counting error (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): `Tendsto η atTop (𝓝 0)`.
* Periodic histories and the source scale regime: `φ`, `hφ`, and
 `S: SosEnlargedCoefficientScales ... β` are the carrier and typing data.
 The proof derives `2 < flatTorusSystole` from this regime and the eventual growth of R;
 it is not an extra premise in the declaration.
* Complementary summands (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): nonzero `sosEnlargedFatCoefficient S P` yields
 an actual contributing `twoStepHistory` and the strict complement of the thin test, via
 `sosEnlargedFatCoefficient_exists_summand`.
* Low-excess component and strict minimum size: `2 * sqrt β < P.card` is the first
 conclusion; `sosEnlargedFatSummand_low_and_size` derives it from the actual component
 minimum excess, with threshold B exactly `sqrt β`.
* Disjoint base footprints (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): `sosComponentPeriodicTiles_disjoint` and
 `sosEnlargedSummand_base_mass` prove their total mass is at most `P.card` on the quotient.
* Six-class geometry (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): `sosEnlargedFatSummand_sixClasses` unites the actual
 retained-row classes. High-excess footprints enter the remainder; their size is q.
 `sosFatSixClass_budgets` only enlarges the absolute constant to compare the enumeration
 ceiling of B with the exact source threshold. It does not change the classification.
* Fatness (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): `IsFatTorusPattern ... ⟨η β,hη⟩ ⟨historyRadius β/2,hr⟩`.
* Rooted entropy and periodic correction (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): the last universal clause counts
 `sosRootedEnlargedFatPatterns`, the set of actual distinct quotient patterns of size s.
 References and histories are existential witnesses, never additional counting labels.
 Its exponent is `(η β + D / flatTorusSystole ...) * s`; noncontractible supports are included.
* All histories already summed (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): the coefficient inequality is on the actual
 ENNReal history sum, obtained from `sosEnlargedCoefficient_uniformBudget`.
* Locality is not needed to prove this numerical bound, and no locality hypothesis is added.

-/
