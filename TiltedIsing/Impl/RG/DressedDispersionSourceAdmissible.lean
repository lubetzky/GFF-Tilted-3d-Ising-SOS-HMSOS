-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceFastCovariance
import Mathlib.Tactic

/-!
# Intrinsic admissibility of the moving fast scales 

`lem:dressed-dispersion-family` (Lemma 5.26 [`lem:dressed-dispersion-family`]) holds "for sufficiently
small `s₀, b⋆`". The moving families carry an admissible witness (`DressedSourceWitness`), and
the smallness of `(s₀, b⋆)` is the intrinsic predicate `DressedSourceFastAdmissible`: the scales
lie below the fast scale of SOME witness. No comparison with a constant selected by
`Classical.choose` remains in it.

This module proves:
* monotonicity and per-source existence of the predicate, and the families it produces;
* an explicit lower bound for the fast scale of a witness in terms of bounds on its constants
 (`dressedSourceFastScale_ge_lowerBound`), whence the predicate is uniform over any index set on
 which witnesses with uniformly bounded constants exist
 (`dressedSourceFastAdmissible_uniform_of_witnessBounds`): uniformity of the predicate on a
 compact weight set (§5.5.2 [`sec:finite-volume-sources`]) is reduced to uniform bounds for the witness constants;
* an admissible pair forces the domain of the inverse chart `physicalParameterLocalInverseData`
 (`CriticalFlowDefs`) to contain a closed ball (`DressedSourceFastAdmissible.closedBall_subset`).
 Valid inverse data exist with arbitrarily small domains
 (`PhysicalParameterLocalInverseData.restrictBall`); since the chart of
 `CriticalFlowDefs` is the canonical one (`U = B(p₀, r)`, `V = μ(U)`, `π = (μ|_U)⁻¹`), whose
 domain contains the explicit ball `B(0, r/(2‖Dμ(p₀)⁻¹‖))`, so this is no longer a dependence on
 a selection. The uniform bounds themselves are proved in `DressedDispersionChartQuantitative`
 and `FirstStepFamilyKasteleynUniformWitness`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- **Intrinsic admissibility of the scales `s₀, b⋆`** for the bare source data `B`
(Lemma 5.26 [`lem:dressed-dispersion-family`], "for sufficiently small `s₀, b⋆`"): there is
an admissible witness whose fast scale dominates both. -/
def DressedSourceFastAdmissible (B : DressedDispersionSourceData) (s₀ b : ℝ) : Prop :=
  ∃ W : DressedSourceWitness B,
    s₀ ≤ dressedSourceFastScale { toDressedDispersionSourceData := B, witness := W } ∧
    b ≤ dressedSourceFastScale { toDressedDispersionSourceData := B, witness := W }

/-- The predicate is downward closed in both scales. -/
theorem DressedSourceFastAdmissible.mono {B : DressedDispersionSourceData} {s₀ b s b' : ℝ}
    (h : DressedSourceFastAdmissible B s₀ b) (hs : s ≤ s₀) (hb : b' ≤ b) :
    DressedSourceFastAdmissible B s b' := by
  obtain ⟨W, h1, h2⟩ := h
  exact ⟨W, hs.trans h1, hb.trans h2⟩

/-- Every source datum is admissible at the fast scale of its default witness. -/
theorem dressedSourceFastAdmissible_default (B : DressedDispersionSourceData) :
    DressedSourceFastAdmissible B (dressedSourceFastScale B.withDefaultWitness)
      (dressedSourceFastScale B.withDefaultWitness) :=
  ⟨B.defaultWitness, le_rfl, le_rfl⟩

/-- Every source datum has a positive admissible scale. -/
theorem exists_dressedSourceFastAdmissible (B : DressedDispersionSourceData) :
    ∃ s : ℝ, 0 < s ∧ DressedSourceFastAdmissible B s s :=
  ⟨_, (dressedSourceFastScale_spec B.withDefaultWitness).1, dressedSourceFastAdmissible_default B⟩

/-- An admissible pair of positive scales carries a moving fast family over the source datum. -/
theorem DressedSourceFastAdmissible.exists_family {B : DressedDispersionSourceData} {s b : ℝ}
    (h : DressedSourceFastAdmissible B s b) (hs : 0 < s) (hb : 0 < b) :
    ∃ F : DressedDispersionSourceFastFamily,
      F.source.toDressedDispersionSourceData = B ∧ F.s₀.1 = s ∧ F.bStar = b := by
  obtain ⟨W, h1, h2⟩ := h
  exact ⟨{ source := { toDressedDispersionSourceData := B, witness := W }
           s₀ := ⟨s, hs⟩
           bStar := b
           bStar_pos := hb
           s₀_small := h1
           bStar_small := h2 }, rfl, rfl, rfl⟩

/-- A fast family is admissible for its own source datum. -/
theorem DressedDispersionSourceFastFamily.admissible (F : DressedDispersionSourceFastFamily) :
    DressedSourceFastAdmissible F.source.toDressedDispersionSourceData F.s₀.1 F.bStar :=
  ⟨F.source.witness, F.s₀_small, F.bStar_small⟩

/-! ### Uniformity: an explicit lower bound for the fast scale -/

/-- The explicit lower bound for the fast scale of a witness whose chart scale is at least `ε`,
matrix bound in `[k, K]`, branch radius at least `δ`, point constant at most `C`, point scale
at least `η` and zero separation at least `σ`. It has the shape of `dressedSourceFastScale`. -/
noncomputable def dressedSourceFastScaleLowerBound (ε K k δ C η σ : ℝ) : ℝ :=
  min (min (min (min (min ε (Real.pi / (K + 1))) (δ / (δ + 1))) (η / 2)) (σ / (8 * (C + 1))))
    (min k (min 1 (1 / (8 * K * (C + 1)))))

theorem dressedSourceFastScaleLowerBound_pos {ε K k δ C η σ : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (hk : 0 < k) (hδ : 0 < δ) (hC : 0 < C) (hη : 0 < η) (hσ : 0 < σ) :
    0 < dressedSourceFastScaleLowerBound ε K k δ C η σ := by
  unfold dressedSourceFastScaleLowerBound
  have h1 : 0 < Real.pi / (K + 1) := div_pos Real.pi_pos (by linarith)
  have h2 : 0 < δ / (δ + 1) := div_pos hδ (by linarith)
  have h3 : 0 < σ / (8 * (C + 1)) := div_pos hσ (by linarith)
  have h4 : 0 < 1 / (8 * K * (C + 1)) := by positivity
  exact lt_min (lt_min (lt_min (lt_min (lt_min hε h1) h2) (by linarith)) h3)
    (lt_min hk (lt_min one_pos h4))

/-- **The fast scale of a witness is bounded below by bounds on its constants.** -/
theorem dressedSourceFastScale_ge_lowerBound (B : DressedSourceWitnessedData)
    {ε K k δ C η σ : ℝ} (hε : ε ≤ B.witness.chart.scaleBound)
    (hK : B.witness.chart.matrixBound ≤ K) (hk : k ≤ B.witness.chart.matrixBound)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ B.witness.branchRadius) (hC : B.witness.point.pointBound ≤ C)
    (hη : η ≤ B.witness.point.scaleBound) (hσ : σ ≤ B.witness.separation) :
    dressedSourceFastScaleLowerBound ε K k δ C η σ ≤ dressedSourceFastScale B := by
  have hK' : 0 < B.witness.chart.matrixBound := B.witness.chart.matrixBound_pos
  have hC' : 0 < B.witness.point.pointBound := B.witness.point.pointBound_pos
  have hσ' : 0 < B.witness.separation := B.witness.separation_pos
  unfold dressedSourceFastScaleLowerBound dressedSourceFastScale dressedDispersionSourceSmallScale
    dressedSourceContinuityEpsilon dressedSourceChartEpsilon dressedSourceChartControl
    dressedSourceBranchRadius dressedSourcePointEstimate dressedSourceBareZeroSeparation
  have hpi : Real.pi / (K + 1) ≤ Real.pi / (B.witness.chart.matrixBound + 1) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith)
  have hfrac : δ / (δ + 1) ≤ B.witness.branchRadius / (B.witness.branchRadius + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsep : σ / (8 * (C + 1)) ≤
      B.witness.separation / (8 * (B.witness.point.pointBound + 1)) :=
    div_le_div₀ hσ'.le hσ (by linarith) (by linarith)
  have hinv : 1 / (8 * K * (C + 1)) ≤
      1 / (8 * B.witness.chart.matrixBound * (B.witness.point.pointBound + 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have := mul_le_mul hK (by linarith : B.witness.point.pointBound + 1 ≤ C + 1)
      (by linarith) (by linarith)
    nlinarith
  exact min_le_min
    (min_le_min (min_le_min (min_le_min (min_le_min hε hpi) hfrac) (by linarith)) hsep)
    (min_le_min hk (min_le_min le_rfl hinv))

/-- **Uniform admissibility from uniformly bounded witnesses.** If every source datum of an
indexed family admits a witness whose constants obey common bounds, one positive scale is
admissible for all of them. This is the reduction of the uniformity asserted at §5.5.2 [`sec:finite-volume-sources`] ("the constants below are uniform in `θ` and in the allowed torus shapes") to uniform bounds for the witness constants. -/
theorem dressedSourceFastAdmissible_uniform_of_witnessBounds {ι : Type*}
    (B : ι → DressedDispersionSourceData) (S : Set ι) {ε K k δ C η σ : ℝ} (hε : 0 < ε)
    (hK : 0 < K) (hk : 0 < k) (hδ : 0 < δ) (hC : 0 < C) (hη : 0 < η) (hσ : 0 < σ)
    (hW : ∀ i ∈ S, ∃ W : DressedSourceWitness (B i),
      ε ≤ W.chart.scaleBound ∧ W.chart.matrixBound ≤ K ∧ k ≤ W.chart.matrixBound ∧
        δ ≤ W.branchRadius ∧ W.point.pointBound ≤ C ∧ η ≤ W.point.scaleBound ∧
        σ ≤ W.separation) :
    ∃ s : ℝ, 0 < s ∧ ∀ i ∈ S, DressedSourceFastAdmissible (B i) s s := by
  refine ⟨dressedSourceFastScaleLowerBound ε K k δ C η σ,
    dressedSourceFastScaleLowerBound_pos hε hK hk hδ hC hη hσ, ?_⟩
  intro i hi
  obtain ⟨W, h1, h2, h3, h4, h5, h6, h7⟩ := hW i hi
  have hle := dressedSourceFastScale_ge_lowerBound
    { toDressedDispersionSourceData := B i, witness := W } h1 h2 h3 hδ.le h4 h5 h6 h7
  exact ⟨W, hle, hle⟩

/-! ### The domain of the inverse chart -/

/-- **An admissible pair forces a ball in the chart domain.** The chart domain is
`{y | s₀ y₀ ∈ V}` for the inverse data `physicalParameterLocalInverseData` of `CriticalFlowDefs`
(canonical since ); the witness's `chartValid` field puts the whole parameter ball
`|y| ≤ b⋆ s₀` in it, hence the closed ball of radius `b⋆ s₀²` in `V`. -/
theorem DressedSourceFastAdmissible.closedBall_subset {B : DressedDispersionSourceData}
    {s b : ℝ} (h : DressedSourceFastAdmissible B s b) (hs : 0 < s) (hb : 0 < b) :
    Metric.closedBall (0 : ℂ) (b * s ^ 2) ⊆
      (physicalParameterLocalInverseData B.chart.D (B.chart.p 0) (B.chart.simpleZero 0)).V := by
  obtain ⟨W, h1, h2⟩ := h
  let BW : DressedSourceWitnessedData := { toDressedDispersionSourceData := B, witness := W }
  have hchain : dressedSourceFastScale BW ≤ W.chart.scaleBound :=
    ((dressedSourceFastScale_spec BW).2.1.trans
      (dressedDispersionSourceSmallScale_spec BW).2.1).trans
      (dressedSourceContinuityEpsilon_spec BW).2.1
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  let y : PhysicalChartParameter := (z / (s : ℂ), (0, 0))
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hnorm : physicalChartParameterNorm y = ‖z‖ / s := by
    simp only [physicalChartParameterNorm, y, norm_zero]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq (div_nonneg (norm_nonneg z) hs.le)
  have hy : physicalChartParameterNorm y ≤ b * s := by
    rw [hnorm, div_le_iff₀ hs]
    nlinarith
  have hmem := W.chart.chartValid s hs (h1.trans hchain) b hb (h2.trans hchain) y hy
  have hz' : (s : ℂ) * y.1 = z := by
    simp only [y]
    field_simp
  simpa [physicalParameterChartDomain, hz'] using hmem

/-- Valid inverse-chart data restrict to any ball around zero: the domain `V` of local inverse
data is not determined by the data's defining properties. This is why fixes the
canonical data in `physicalParameterLocalInverseData` rather than selecting one. -/
def PhysicalParameterLocalInverseData.restrictBall {D : BareDispersion} {p₀ : ℂ}
    (I : PhysicalParameterLocalInverseData D p₀) (ε : ℝ) (hε : 0 < ε) :
    PhysicalParameterLocalInverseData D p₀ where
  U := I.U
  V := I.V ∩ Metric.ball 0 ε
  π := I.π
  U_open := I.U_open
  V_open := I.V_open.inter Metric.isOpen_ball
  p₀_mem := I.p₀_mem
  zero_mem := ⟨I.zero_mem, Metric.mem_ball_self hε⟩
  smoothAtZero := I.smoothAtZero
  π_zero := I.π_zero
  leftInverse := I.leftInverse
  rightInverse := fun w hw => I.rightInverse w hw.1
  uniquePreimage := fun w hw => I.uniquePreimage w hw.1

theorem PhysicalParameterLocalInverseData.restrictBall_V_subset {D : BareDispersion} {p₀ : ℂ}
    (I : PhysicalParameterLocalInverseData D p₀) (ε : ℝ) (hε : 0 < ε) :
    (I.restrictBall ε hε).V ⊆ Metric.ball 0 ε :=
  fun _ hw => hw.2

end TiltedIsing.Impl.RG

/-!
## `DressedSourceFastAdmissible`

```lean
def DressedSourceFastAdmissible (B: DressedDispersionSourceData) (s₀ b: ℝ): Prop :=
 ∃ W: DressedSourceWitness B,
 s₀ ≤ dressedSourceFastScale ⟨B, W⟩ ∧ b ≤ dressedSourceFastScale ⟨B, W⟩
```

* Source: Lemma 5.26 [`lem:dressed-dispersion-family`] ("for sufficiently small `s₀, b_*`"),
 with the quantitative hypotheses listed in its proof (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]: invertible differentials at
 two separated simple zeros, the chart estimates `|p(y)-p⁰| ≤ C s₀|y|`, `|ℓ(y)-ℓ⁰| ≤ C|y|`;
 §5.4.1 [`sec:infrared-scales`]: Gevrey bounds) and the plateau condition (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]: the centers move less than
 the plateau radius of the adapted cutoffs, the `1/(8K(C+1))` term of `dressedSourceFastScale`).
* Quantifiers: `B` first, then the scales; the witness is existential. Nothing selected by
 `Classical.choose` enters the predicate. The witness fields refer to the inverse chart
 `physicalParameterLocalInverseData` of `CriticalFlowDefs`, which is canonical since 
 (`U = B(p₀, r)`, `V = μ(U)`, `π = (μ|_U)⁻¹`); `closedBall_subset` records the constraint on its
 domain, which the uniform witnesses of `FirstStepFamilyKasteleynUniformWitness` meet.

## `dressedSourceFastAdmissible_uniform_of_witnessBounds` (PROVEN)

* Statement: common bounds `ε ≤ scaleBound`, `k ≤ matrixBound ≤ K`, `δ ≤ branchRadius`,
 `pointBound ≤ C`, `η ≤ point.scaleBound`, `σ ≤ separation` for witnesses of every member of an
 indexed family give one positive admissible scale, namely
 `dressedSourceFastScaleLowerBound ε K k δ C η σ` (explicit).
* Premises: the bounds; no compactness is used. Discharging them on a compact weight set is the
 uniform chart theorem (continuity of the Kasteleyn chart data in the weights), not proved here.
-/
