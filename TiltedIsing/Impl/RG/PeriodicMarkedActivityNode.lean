-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedActivity
public import TiltedIsing.Impl.RG.MarkedWitnessEntropy

/-! # The uniform physical marked-activity estimate

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The scalar rate is independent of the reference, periods,
root and threshold. Large-volume entropy is absorbed using Rβ ≤ ηλ.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical

/-- The supremum over triangle roots in the source definition of aβ
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). All summands are physical mixed coefficients. -/
def periodicMarkedActivitySup {n Θ₁ Θ₂ : ℕ+} (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (A ζ : ℝ) : ℝ :=
  sSup (Set.range (periodicMarkedRootActivity ρ β hR A ζ))

/-- `lem:marked-union-envelopes#activity-sum`, the proof of Lemma 4.12 [`lem:marked-union-envelopes`].
One vanishing scalar rate bounds the defined supremum in every sufficiently
large physical torus; no coefficient estimate is a premise. -/
theorem markedUnionEnvelopes_activitySum (K : ℝ) (hK : 0 ≤ K) :
    ∃ (c η : ℝ) (ε a : ℝ → ℝ), 0 < c ∧ 0 < η ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        0 < ε β ∧ 0 < markedDamping ε β ∧ markedDamping ε β ≤ 1 ∧
        ∀ (n Θ₁ Θ₂ : ℕ+) (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂),
          historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
          0 ≤ periodicMarkedActivitySup ρ β hR (c * β ^ (2 / 5 : ℝ)) (markedDamping ε β) ∧
          periodicMarkedActivitySup ρ β hR (c * β ^ (2 / 5 : ℝ)) (markedDamping ε β) ≤
            2 * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3) +
              4 * (markedDamping ε β)⁻¹ *
                Real.exp (-markedDamping ε β * historyBudget β / 2) ∧
          periodicMarkedActivitySup ρ β hR (c * β ^ (2 / 5 : ℝ)) (markedDamping ε β) ≤ a β ∧
          ∀ (k : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
            historyBudget β ≤ (k : ℝ) →
            (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ k root) : ℝ) ≤
              Real.exp (ε β * k) := by
  obtain ⟨c,C,D,C₀,ε₀,hc,hC,hD,hC₀,hlim,hconcl⟩ := mixedEnvelopes
  obtain ⟨Wc,Wη,hWc,hWη,hw⟩ := rootedMarkedWitnesses_uniformEntropy
  obtain ⟨hwlim,hwcount⟩ := hw K hK
  let ε := fun β => |ε₀ β| + C * Real.exp (-β / 64) + (historyRadius β)⁻¹ + markedWitnessUniformRate Wc Wη K β
  let a := fun β => 4 * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3) +
    4 * Real.sqrt (historyBudget β) * Real.exp (-Real.sqrt (historyBudget β) / 2)
  have hRlim : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hClim : Tendsto (fun β : ℝ => C * Real.exp (-β / 64)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,neg_div,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 64))).const_mul C
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,Function.comp_def,abs_zero,add_zero] using
      (((hlim.abs).add hClim).add (tendsto_inv_atTop_zero.comp hRlim)).add hwlim
  have hBlim : Tendsto historyBudget atTop atTop := by
    convert witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 1
    funext β
    unfold historyBudget witnessPowerScale
    rw [Real.sqrt_eq_rpow]
  refine ⟨c,min D⁻¹ Wη,ε,a,hc,lt_min (inv_pos.mpr hD) hWη,hεlim,markedActivityMajorant_tendsto 4 c hc,?_⟩
  filter_upwards [hwcount,hconcl,markedThinRatios_eventually C₀ c hc,
    (markedDamping_tendsto_of_rate hεlim).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    hBlim.eventually (eventually_gt_atTop 0)] with β hwcount hconcl hthin hζ1 hB
  obtain ⟨hR,hε₀,hr,_,hconcl⟩ := hconcl
  have hRp : 0 < historyRadius β := by linarith
  have hε : 0 < ε β := by
    have hwpos : 0 ≤ markedWitnessUniformRate Wc Wη K β := abs_nonneg _
    dsimp [ε]
    positivity
  have hζ : 0 < markedDamping ε β := by
    unfold markedDamping
    positivity
  refine ⟨hR,hε,hζ,hζ1,?_⟩
  intro n Θ₁ Θ₂ ρ hsys
  have hsysD : historyRadius β ≤ D⁻¹ * flatTorusSystole n Θ₁ Θ₂ := hsys.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (flatTorusSystole_pos n Θ₁ Θ₂).le)
  have hsysW : historyRadius β ≤ Wη * flatTorusSystole n Θ₁ Θ₂ := hsys.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (flatTorusSystole_pos n Θ₁ Θ₂).le)
  have hwpos : 0 ≤ markedWitnessUniformRate Wc Wη K β := abs_nonneg _
  have hent : ε₀ β + D / flatTorusSystole n Θ₁ Θ₂ ≤ ε β := by
    have hd : D / flatTorusSystole n Θ₁ Θ₂ ≤ (historyRadius β)⁻¹ := by
      rw [div_le_iff₀ (flatTorusSystole_pos n Θ₁ Θ₂)]
      have hh := mul_le_mul_of_nonneg_left hsysD hD.le
      have hprod : D * historyRadius β ≤ flatTorusSystole n Θ₁ Θ₂ := by
        simpa [mul_assoc,hD.ne'] using hh
      have h := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hRp.le)
      simpa [← mul_assoc,hRp.ne',mul_comm,mul_left_comm] using h
    dsimp [ε]
    linarith [hwpos,le_abs_self (ε₀ β),show 0 ≤ C * Real.exp (-β / 64) by positivity]
  have hfat : C * Real.exp (-β / 64) ≤ ε β := by
    dsimp [ε]
    linarith [hwpos,abs_nonneg (ε₀ β),inv_nonneg.mpr hRp.le]
  have hEζ : 4 * ε β ≤ markedDamping ε β := by
    unfold markedDamping
    linarith [inv_nonneg.mpr (Real.sqrt_nonneg (historyBudget β))]
  have hb (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
    periodicMarkedRootActivity_le_of_mixedConclusions hconcl n Θ₁ Θ₂ ρ (ε β)
      (markedDamping ε β) hε.le hfat hent hζ hζ1 hEζ hthin.1 hthin.2 v
  let M := 2 * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3) +
    4 * (markedDamping ε β)⁻¹ * Real.exp (-markedDamping ε β * historyBudget β / 2)
  have hbounded : BddAbove (Set.range (periodicMarkedRootActivity ρ β hR
      (c * β ^ (2 / 5 : ℝ)) (markedDamping ε β))) := ⟨M,by rintro _ ⟨v,rfl⟩; exact (hb v).2⟩
  have hnonempty : (Set.range (periodicMarkedRootActivity ρ β hR
      (c * β ^ (2 / 5 : ℝ)) (markedDamping ε β))).Nonempty := Set.range_nonempty _
  have hsup : periodicMarkedActivitySup ρ β hR (c * β ^ (2 / 5 : ℝ))
      (markedDamping ε β) ≤ M := csSup_le hnonempty (by rintro _ ⟨v,rfl⟩; exact (hb v).2)
  have hzero : 0 ≤ periodicMarkedActivitySup ρ β hR (c * β ^ (2 / 5 : ℝ))
      (markedDamping ε β) := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    exact (hb v).1.trans (le_csSup hbounded (Set.mem_range_self v))
  have hmajor : M ≤ a β := by
    have htail := markedDamping_tail_bound_of_nonneg (historyBudget β) (ε β) hB hε.le
    change 2 * _ + 4 * _ * _ ≤ 4 * _ + 4 * _ * _
    change (markedDamping ε β)⁻¹ * Real.exp (-markedDamping ε β * historyBudget β / 2) ≤ _ at htail
    nlinarith [Real.exp_nonneg (-(c * β ^ (2 / 5 : ℝ)) / 3)]

  refine ⟨hzero,hsup,hsup.trans hmajor,?_⟩
  intro k root hk
  apply (hwcount n Θ₁ Θ₂ k root hsysW hk).2.trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  dsimp [ε]
  linarith [abs_nonneg (ε₀ β),inv_nonneg.mpr hRp.le,
    show 0 ≤ C * Real.exp (-β / 64) by positivity]

end
end TiltedIsing.Impl.RG

/-!
## `markedUnionEnvelopes_activitySum`

```lean
theorem markedUnionEnvelopes_activitySum (K: ℝ) (hK: 0 ≤ K):
 ∃ (c η : ℝ) (ε a: ℝ → ℝ), 0 < c ∧ 0 < η ∧
 Tendsto ε atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ hR: 2 ≤ historyRadius β,
 0 < ε β ∧ 0 < markedDamping ε β ∧ markedDamping ε β ≤ 1 ∧
 ∀ (n Θ₁ Θ₂ : ℕ+) (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂),
 historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
 0 ≤ periodicMarkedActivitySup ρ β hR (c * β ^ (2 / 5 : ℝ)) (markedDamping ε β) ∧
 periodicMarkedActivitySup ρ β hR (c * β ^ (2 / 5 : ℝ)) (markedDamping ε β) ≤
 2 * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3) +
 4 * (markedDamping ε β)⁻¹ *
 Real.exp (-markedDamping ε β * historyBudget β / 2) ∧
 periodicMarkedActivitySup ρ β hR (c * β ^ (2 / 5 : ℝ)) (markedDamping ε β) ≤ a β ∧
 ∀ (k: ℕ+) (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
 historyBudget β ≤ (k: ℝ) →
 (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ k root): ℝ) ≤
 Real.exp (ε β * k)
```

* Source node: `lem:marked-union-envelopes#activity-sum`, the proof of Lemma 4.12 [`lem:marked-union-envelopes`].
* Witness family: K is its fixed enlarged constant; hK is its nonnegativity.
* The physical coefficients and all rooted counts are derived from `mixedEnvelopes`.
* `ρ P` chooses the compatible reference for each pattern separately. Setting
 `ρ = canonicalPeriodicReference fallback` includes every extendable connected pattern,
 by `canonicalPeriodicReference_compatible_iff`; no common-tiling restriction is imposed.
* Constants and rates: c,η,ε,a precede β, periods, reference choices and roots; c,η are positive.
* Aβ is `c * β ^ (2 / 5 : ℝ)`; Bβ is `historyBudget β`.
* ζβ is `markedDamping ε β`, exactly `4 * ε β + (sqrt Bβ)⁻¹`.
* aβ for a fixed torus/reference choice is the defined `periodicMarkedActivitySup`.
* The second conjunct is the two-tail estimate, with absolute constants 2 and 4.
* The third conjunct and `Tendsto a ...` prove uniform o(1).
* The last conjunct proves that the SAME ε controls rooted witness counts; no witness-count premise occurs.
* The large-volume standing assumption is the radius/systole bound; all quotient supports, including wrapping ones, remain in the sums.
* Uniformity in root and threshold: the supremum ranges over every root; s does not enter the activity sum.
-/
