-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusCollarTranslate
public import TiltedIsing.Impl.Dimers.EntropyTorusLimit
public import TiltedIsing.Impl.Dimers.TorusPressureLimit
public import TiltedIsing.External.FreeLiquidEntropyPressure
import Mathlib.Tactic

/-!
# Entropy convergence for the unconditioned finite honeycomb tori

The grid tiling, finite collar Markov property, and local convergence of fixed rectangles yield
the entropy half of the internal proof of the free-liquid entropy–pressure input (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open Filter MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The quotient block-count ratio tends to the reciprocal block side. -/
theorem squareTorusGridBlockRatio_tendsto (L : ℕ) (hL : 0 < L) :
    Tendsto (fun n : ℕ => (((n + 3) / L : ℕ) : ℝ) / (n + 3 : ℝ))
      atTop (nhds (1 / (L : ℝ))) := by
  have hM : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop := by
    have hle : ∀ n : ℕ, (n : ℝ) ≤ (n + 3 : ℝ) := by
      intro n
      norm_num
    exact (tendsto_atTop_mono (l := atTop)
      (f := fun n : ℕ => (n : ℝ)) (g := fun n => (n + 3 : ℝ)) hle)
      tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n + 3 : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hM
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  have hbounds (n : ℕ) :
      1 / (L : ℝ) - 1 / (n + 3 : ℝ) ≤
          (((n + 3) / L : ℕ) : ℝ) / (n + 3 : ℝ) ∧
        (((n + 3) / L : ℕ) : ℝ) / (n + 3 : ℝ) ≤ 1 / (L : ℝ) := by
    let m : ℕ := n + 3
    let q : ℕ := m / L
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hqL : q * L ≤ m := Nat.div_mul_le_self m L
    have hfloor : m < (q + 1) * L :=
      (Nat.div_lt_iff_lt_mul hL).1 (Nat.lt_succ_self q)
    have hqLR : (q : ℝ) * L ≤ (m : ℝ) := by
      exact_mod_cast hqL
    have hfloorR : (m : ℝ) < (q : ℝ) * L + L := by
      have hcast : (m : ℝ) < ((q + 1) * L : ℕ) := by exact_mod_cast hfloor
      push_cast at hcast
      nlinarith
    constructor
    · have hlo : 1 / (L : ℝ) - 1 / (m : ℝ) ≤ (q : ℝ) / (m : ℝ) := by
        field_simp [ne_of_gt hLreal, ne_of_gt hmpos]
        nlinarith
      simpa [m, q] using hlo
    · have hup : (q : ℝ) / (m : ℝ) ≤ 1 / (L : ℝ) := by
        field_simp [ne_of_gt hLreal, ne_of_gt hmpos]
        exact hqLR
      simpa [m, q] using hup
  have hbelow : Tendsto
      (fun n : ℕ => 1 / (L : ℝ) - 1 / (n + 3 : ℝ)) atTop
      (nhds (1 / (L : ℝ))) := by
    simpa using (tendsto_const_nhds.sub hinv)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hbelow tendsto_const_nhds
    (Eventually.of_forall fun n => (hbounds n).1)
    (Eventually.of_forall fun n => (hbounds n).2)

/-- The normalized collar error used in the entropy squeeze. It is twice the leading collar
loss, leaving room for the fixed-block convergence step. -/
@[expose] noncomputable def squareTorusEntropyCollarError (L : ℕ) : ℝ :=
  (48 * Real.log 3) / (L : ℝ)

theorem squareTorusEntropyCollarError_tendsto :
    Tendsto squareTorusEntropyCollarError atTop (nhds 0) := by
  have hinv : Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  change Tendsto (fun L : ℕ => (48 * Real.log 3) * (L : ℝ)⁻¹)
    atTop (nhds 0)
  simpa using hinv.const_mul (48 * Real.log 3)

/-- The finite torus's normalized entropy converges to the matching specific entropy. The upper
bound is the square-grid cover; the lower bound uses the full-exterior/collar Markov equality
and the `24L` boundary collar estimate (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem squareTorusMatchingEntropy_tendsto (w : LiquidHoneycombWeights)
    (μ : Measure PlaneHoneycombMatching) [IsProbabilityMeasure μ]
    (hμ : IsTranslationInvariant μ) (hlim : IsFreeTorusLocalLimit w μ) :
    Tendsto (fun n : ℕ => squareTorusEntropyPerCell n w) atTop
      (nhds (matchingSpecificEntropy μ)) := by
  let x : ℕ → ℝ := fun n => squareTorusEntropyPerCell n w
  let block : ℕ → ℝ := planeBlockEntropyPerCell μ
  let err : ℕ → ℝ := squareTorusEntropyCollarError
  have hblock : Tendsto block atTop (nhds (matchingSpecificEntropy μ)) := by
    exact (entropyPatch_block_entropy_lower_bound μ hμ).1
  have herr : Tendsto err atTop (nhds 0) := squareTorusEntropyCollarError_tendsto
  have hupper (L : ℕ) (hL : 0 < L) : ∀ᶠ n in atTop, x n ≤ block L + err L := by
    let upper : ℕ → ℝ := fun n =>
      squareTorusRecordEntropy n w (squareTorusRectBlock n L) / (L : ℝ)^2 +
        (2 * (L : ℝ) / (n + 3 : ℝ)) * Real.log 3
    have hrect := squareTorusRectangleEntropy_tendsto w μ hlim L
    have htorusRect : Tendsto
        (fun n : ℕ => squareTorusRecordEntropy n w (squareTorusRectBlock n L))
        atTop (nhds (matchingRectangleEntropy μ L L)) := by
      simpa only [squareTorusRecordEntropy_eq_matchingRectangleEntropy] using hrect
    have hinv : Tendsto (fun n : ℕ => (n + 3 : ℝ)⁻¹) atTop (nhds 0) := by
      have hM : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop := by
        have hle : ∀ n : ℕ, (n : ℝ) ≤ (n + 3 : ℝ) := by
          intro n
          norm_num
        exact (tendsto_atTop_mono (l := atTop)
          (f := fun n : ℕ => (n : ℝ)) (g := fun n => (n + 3 : ℝ)) hle)
          tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp hM
    have hupperTendsto : Tendsto upper atTop (nhds (block L)) := by
      have hfirst := htorusRect.div_const ((L : ℝ)^2)
      have hsecond : Tendsto
          (fun n : ℕ => (2 * (L : ℝ) / (n + 3 : ℝ)) * Real.log 3)
          atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          (hinv.const_mul (2 * (L : ℝ) * Real.log 3))
      simpa [upper, block, planeBlockEntropyPerCell] using hfirst.add hsecond
    have herrpos : 0 < err L := by
      unfold err squareTorusEntropyCollarError
      have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
      positivity
    have hthreshold : block L < block L + err L := by linarith
    have hevent := hupperTendsto.eventually (gt_mem_nhds hthreshold)
    have hgrid (n : ℕ) : x n ≤ upper n := by
      exact squareTorusEntropyPerCell_le_gridBlock n L hL w
    filter_upwards [hevent] with n hn
    exact (hgrid n).trans (le_of_lt hn)
  have hlower (L : ℕ) (hL : 0 < L) :
      ∀ᶠ n in atTop, block L - err L ≤ x n := by
    let lower : ℕ → ℝ := fun n =>
      (((((n + 3) / L : ℕ) : ℝ)^2) / (n + 3 : ℝ)^2) *
        (squareTorusRecordEntropy n w (squareTorusRectBlock n L) -
          (24 * L : ℝ) * Real.log 3)
    have hrect := squareTorusRectangleEntropy_tendsto w μ hlim L
    have htorusRect : Tendsto
        (fun n : ℕ => squareTorusRecordEntropy n w (squareTorusRectBlock n L))
        atTop (nhds (matchingRectangleEntropy μ L L)) := by
      simpa only [squareTorusRecordEntropy_eq_matchingRectangleEntropy] using hrect
    have hratio := squareTorusGridBlockRatio_tendsto L hL
    have hfactor : Tendsto
        (fun n : ℕ => (((((n + 3) / L : ℕ) : ℝ)^2) / (n + 3 : ℝ)^2))
        atTop (nhds (1 / (L : ℝ)^2)) := by
      have hpow := hratio.pow 2
      simpa [div_pow] using hpow
    have hlowerTendsto : Tendsto lower atTop
        (nhds (block L - (24 * Real.log 3) / (L : ℝ))) := by
      have hrect' := htorusRect.sub_const ((24 * L : ℝ) * Real.log 3)
      have hprod := hfactor.mul hrect'
      have hlimit : (1 / (L : ℝ)^2) *
          (matchingRectangleEntropy μ L L - (24 * L : ℝ) * Real.log 3) =
            block L - (24 * Real.log 3) / (L : ℝ) := by
        unfold block planeBlockEntropyPerCell
        have hLreal : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
        field_simp
      simpa only [hlimit] using hprod
    have hlogpos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hmargin : block L - err L < block L - (24 * Real.log 3) / (L : ℝ) := by
      unfold err squareTorusEntropyCollarError
      have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
      have hcoeff : 24 * Real.log 3 < 48 * Real.log 3 := by
        nlinarith [hlogpos]
      have hquot : (24 * Real.log 3) / (L : ℝ) <
          (48 * Real.log 3) / (L : ℝ) := div_lt_div_of_pos_right hcoeff hLreal
      nlinarith
    have hevent := hlowerTendsto.eventually (lt_mem_nhds hmargin)
    have hgrid (n : ℕ) : lower n ≤ x n := by
      exact squareTorusEntropyPerCell_ge_gridCollar n L hL w
    filter_upwards [hevent] with n hn
    exact (le_of_lt hn).trans (hgrid n)
  exact tendsto_of_additive_block_collar_bounds x block err
    (matchingSpecificEntropy μ) hblock herr hupper hlower

/-- Internal discharge of the free liquid entropy-pressure identity from the parity
sign input. The entropy half is proved above; the only remaining conditional input is the
already-proved torus pressure limit (§5.1 [`sec:fat-determinant`]). -/
theorem freeLiquidEntropyPressure_discharge_of_paritySignInput
    (hInput : HoneycombTorusParitySignInput) : FreeLiquidEntropyPressureInput := by
  intro w μ hμ hlim htranslation
  have hentropy : Tendsto
      (fun n : ℕ => squareTorusMatchingEntropy n w /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ))
      atTop (nhds (matchingSpecificEntropy μ)) := by
    simpa [squareTorusEntropyPerCell] using
      squareTorusMatchingEntropy_tendsto w μ htranslation hlim
  have hpressure : Tendsto
      (fun n : ℕ => Real.log (squareTorusPartitionFunction n w) /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ))
      atTop (nhds (freeDimerPressure w)) := by
    have h := squareTorusPressureTerm_tendsto_of_paritySignInput w hInput
    simpa [squareTorusPressureTerm, squareTorusCoordinate_card,
      div_eq_mul_inv, mul_comm] using h
  exact freeLiquidEntropyPressure_of_torus_limits
    w μ htranslation hlim hpressure hentropy

/-!
### Statement — `freeLiquidEntropyPressure_discharge_of_paritySignInput`

Lean statement, verbatim:

```lean
theorem freeLiquidEntropyPressure_discharge_of_paritySignInput
    (hInput : HoneycombTorusParitySignInput) : FreeLiquidEntropyPressureInput
```

- Parity/flux input: `hInput`, used only to obtain the square-torus pressure
  limit.
- Universal weights and limit measure: introduced by unfolding `FreeLiquidEntropyPressureInput`.
- Probability, local convergence, and translation invariance: the three source premises of that
  input, passed to the entropy-pressure identity.
- Entropy limit: `squareTorusMatchingEntropy_tendsto`, proved internally by the finite grid,
  collar Markov property, and block/collar squeeze.
- Pressure limit: `squareTorusPressureTerm_tendsto_of_paritySignInput`.
- Conclusion: the full free liquid entropy-pressure identity.
-/

/-!
### Statement — `squareTorusMatchingEntropy_tendsto`

Lean statement, verbatim:

```lean
theorem squareTorusMatchingEntropy_tendsto (w : LiquidHoneycombWeights)
    (μ : Measure PlaneHoneycombMatching) [IsProbabilityMeasure μ]
    (hμ : IsTranslationInvariant μ) (hlim : IsFreeTorusLocalLimit w μ) :
    Tendsto (fun n : ℕ => squareTorusEntropyPerCell n w) atTop
      (nhds (matchingSpecificEntropy μ))
```

- Positive plane law: `[IsProbabilityMeasure μ]`.
- Translation invariance: `hμ`, used by the square-block specific-entropy limit.
- Local convergence: `hlim`, used for every fixed rectangle's finite-record entropy.
- Conclusion: the unconditioned finite-torus matching entropy per black vertex converges to
  `matchingSpecificEntropy μ`.
- Finite upper/lower comparisons: proved internally from the repeated-block grid cover, the
  finite exterior-to-collar Markov property, and the `24L` collar-card bound.
-/

end TiltedIsing.Impl.Dimers

end
