-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearCoefficients
public import TiltedIsing.Impl.RG.ReferencePlanarWidthCoefficientTransfer
import Mathlib.Tactic

/-! # Fixed-cutoff spatial limits for two-chirality marks

The fixed-order tail bound uses the same two types of lines as the
density proof. Chirality enters only in the contracted covariance
entries, and the majorant already covers both choices on every line.
-/

public section

open MeasureTheory Filter Topology Set Function
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Classical Grassmann

/-- The side of the real-period exhaustion, kept positive at all parameters. -/
@[expose] def referencePlanar_bilinearSide (L : ℝ) : ℝ := max 1 L

theorem referencePlanar_one_le_bilinearSide (L : ℝ) : 1 ≤ referencePlanar_bilinearSide L :=
  le_max_left _ _

theorem referencePlanar_bilinearSide_pos (L : ℝ) : 0 < referencePlanar_bilinearSide L :=
  one_pos.trans_le (referencePlanar_one_le_bilinearSide L)

theorem referencePlanar_bilinearSide_tendsto : Tendsto referencePlanar_bilinearSide atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_id

/-- The combinatorial data of a retained selection. This is the torus selection at
side `1` with the zero potential; only its measure field depends on these two
parameters, and the planar construction never reads that field. -/
@[expose] noncomputable def referencePlanar_bilinearSelection {r q f : ℕ} (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    ReferenceUVSelectedCoefficient (ReferenceUVBarePositions r q)
      (ℝ × ℝ) (Fin f ⊕ Fin q) (Fin (r+q)) :=
  referenceUV_bilinearSelectedCoefficient 1 (fun _ => 0) χ s j

/-- The band integrand of a torus selection does not depend on the side or the
potential of the torus selection. -/
theorem referencePlanar_bilinearSelection_bandLogDensity {r q f : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (K : Bool → ℝ × ℝ → ℂ) (x : ReferenceUVBarePositions r q) :
    (referenceUV_bilinearSelectedCoefficient L v χ s j).bandLogDensity K x =
      (referencePlanar_bilinearSelection χ s j).bandLogDensity K x := by
  dsimp only [referencePlanar_bilinearSelection, ReferenceUVSelectedCoefficient.bandLogDensity,
    referenceUV_bilinearSelectedCoefficient]

/-- The black and white contracted occurrences of a retained selection sit at sites of
their blocks. -/
theorem referencePlanar_bilinearSelection_sites {r q f : ℕ} (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    ∃ bs ws : Fin (referencePlanar_bilinearSelection χ s j).contractedPairs → Fin (2*r+q),
      (∀ x i, (referencePlanar_bilinearSelection χ s j).blackPosition x i = x (bs i)) ∧
      (∀ x i, (referencePlanar_bilinearSelection χ s j).whitePosition x i = x (ws i)) ∧
      (∀ i, referencePlanar_siteBlock (bs i) =
        (referencePlanar_bilinearSelection χ s j).occurrences.blackVertex i) ∧
      (∀ i, referencePlanar_siteBlock (ws i) =
        (referencePlanar_bilinearSelection χ s j).occurrences.whiteVertex i) :=
  ⟨_, _, fun _ _ => rfl, fun _ _ => rfl, fun _ => referencePlanar_siteBlock_bareSite _,
    fun _ => referencePlanar_siteBlock_bareSite _⟩

/-- The probes of a retained selection do not depend on the configuration. -/
theorem referencePlanar_bilinearSelection_probes {r q f : ℕ} (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    (referencePlanar_bilinearSelection χ s j).retainedProbes x =
      (referencePlanar_bilinearSelection χ s j).retainedProbes 0 := rfl

/-- The selected density with the full width-`w` Gaussian interaction. -/
@[expose] noncomputable def referencePlanar_widthBilinearSelectedDensity {r q f : ℕ}
    (w : ℝ) (χ : ReferenceUVBilinearChiralities q) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (n : ℕ) (x : ReferenceUVBarePositions r q) : ℂ :=
  referencePlanar_barePotential (referencePlanar_widthPotential w) x *
    (referencePlanar_bilinearSelection χ s j).bandLogDensity (referencePlanar_spatialBand h n) x

/-- The corresponding anchored selected coefficient. -/
@[expose] noncomputable def referencePlanar_widthBilinearSelectedLog {r q f : ℕ}
    (w : ℝ) (χ : ReferenceUVBilinearChiralities q) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (n : ℕ) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).withDensityᵥ
      (referencePlanar_widthBilinearSelectedDensity w χ s j h n)).map
    (referenceUV_reanchor j ∘ fun x i => x (referenceUV_bareOutputSite s i))

/-- Ordered coefficients with the width-`w` potential. -/
@[expose] noncomputable def referencePlanar_widthBilinearOrderedCoefficient {r q f : ℕ}
    (w : ℝ) (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) •
    ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
      referenceUV_bilinearRetainedWord χ s = α), referencePlanar_widthBilinearSelectedLog w χ s j h n

/-- Alternating and source-symmetric planar coefficients with width `w`. -/
@[expose] noncomputable def referencePlanar_widthBilinearCoefficient {r q f : ℕ}
    (w : ℝ) (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeBilinearCoefficient
    (fun χ' α' j' => referencePlanar_widthBilinearOrderedCoefficient (r := r) w χ' α' h n j') χ α j

/-- The Gaussian logarithm of the torus band is continuous in the configuration. -/
theorem referencePlanar_torusBilinearBandLog_continuous {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Continuous ((referencePlanar_bilinearSelection χ s j).bandLogDensity
      (referenceUV_spatialBand L hL M h n)) := by
  let D : ReferenceUVBarePositions r q → ℂ :=
    (referencePlanar_bilinearSelection χ s j).bandLogDensity (referenceUV_spatialBand L hL M h n)
  have hD : Continuous D := by
    have hfun : D = fun x => gaussianMarkedTreeCoefficient
        (referencePlanar_bilinearSelection χ s j).occurrences id id
        ((referencePlanar_bilinearSelection χ s j).retainedProbes x)
        (referenceUV_bandOccurrenceCovariance (referenceUV_spatialBand L hL M h n)
          (referencePlanar_bilinearSelection χ s j).blackChirality
          (referencePlanar_bilinearSelection χ s j).whiteChirality
          ((referencePlanar_bilinearSelection χ s j).blackPosition x)
          ((referencePlanar_bilinearSelection χ s j).whitePosition x))
        (referencePlanar_bilinearSelection χ s j).monomial := by
      funext x
      exact ReferenceUVSelectedCoefficient.bandLogDensity_eq_markedTree _ _ x
    rw [hfun]
    have hC : Continuous fun x : ReferenceUVBarePositions r q => (fun i k =>
        referenceUV_bandOccurrenceCovariance (referenceUV_spatialBand L hL M h n)
          (referencePlanar_bilinearSelection χ s j).blackChirality
          (referencePlanar_bilinearSelection χ s j).whiteChirality
          ((referencePlanar_bilinearSelection χ s j).blackPosition x)
          ((referencePlanar_bilinearSelection χ s j).whitePosition x) i k :
        Fin (referencePlanar_bilinearSelection χ s j).contractedPairs →
          Fin (referencePlanar_bilinearSelection χ s j).contractedPairs → ℂ) := by
      refine continuous_pi fun i => continuous_pi fun k => ?_
      simp only [referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
      split_ifs
      · refine ((referencePlanar_torusSpatialBand_continuous L hL M h n _).comp ?_).neg
        exact (continuous_apply i).comp (continuous_pi fun _ => continuous_apply _) |>.sub
          ((continuous_apply k).comp (continuous_pi fun _ => continuous_apply _))
      · exact continuous_const
    exact (referenceUV_gaussianMarkedTreeCoefficient_continuous _ _ _).comp hC
  exact hD

/-- **The torus band tends to the planar band** at every displacement, at fixed
cutoff data with `h + n ≤ M`. -/
theorem referencePlanar_bilinearSpatialBand_tendsto (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (ω : Bool) (d : ℝ × ℝ) :
    Tendsto (fun k : ℝ => referenceUV_spatialBand (referencePlanar_bilinearSide k)
      (referencePlanar_bilinearSide_pos k) M h n ω d) atTop (𝓝 (referencePlanar_spatialBand h n ω d)) := by
  let s : ℝ := (2 : ℝ) ^ (h + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨C, c, hC, hc, hbound⟩ := referenceTorus_finiteShell_sub_planar_bound s hs
  unfold referenceUV_spatialBand referencePlanar_spatialBand
  refine tendsto_finsetSum _ fun j hj => ?_
  have hj' : (j : ℤ) < n := by exact_mod_cast Finset.mem_range.mp hj
  set e : ℤ := h + 1 + (j : ℤ) with he
  have he0 : s ≤ (2 : ℝ) ^ e := zpow_le_zpow_right₀ one_le_two (by omega)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℝ => C * (2 : ℝ) ^ e *
      Real.exp (-c * Real.sqrt ((2 : ℝ) ^ e * referencePlanar_bilinearSide k))) atTop (𝓝 0) := by
    have hs : Tendsto (fun k : ℝ => Real.sqrt ((2 : ℝ) ^ e * referencePlanar_bilinearSide k)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (referencePlanar_bilinearSide_tendsto.const_mul_atTop (by positivity))
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hs.const_mul_atTop hc)
    have h2 := h1.const_mul (C * (2 : ℝ) ^ e)
    rw [mul_zero] at h2
    refine h2.congr fun k : ℝ => ?_
    simp only [Function.comp_apply, neg_mul]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ k : ℝ in atTop, 4 * ‖d‖ ≤ referencePlanar_bilinearSide k :=
    referencePlanar_bilinearSide_tendsto.eventually_ge_atTop _
  filter_upwards [hev] with k hk
  refine hbound _ _ M e ω d (by omega) ?_ (by linarith)
  exact he0.trans (le_mul_of_one_le_left (by positivity) (referencePlanar_one_le_bilinearSide k))

/-- The untruncated selected densities converge at each configuration as the
side grows. The fixed cutoff and coupling order are retained. -/
theorem referencePlanar_widthBilinearSelectedDensity_tendsto {r q f : ℕ} [Nonempty (Fin (r + q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    Tendsto (fun k : ℝ => referencePlanar_barePotential
        (referencePlanar_widthPeriodicLift w (referencePlanar_bilinearSide k)) x *
      (referencePlanar_bilinearSelection χ s j).bandLogDensity
        (referenceUV_spatialBand (referencePlanar_bilinearSide k) (referencePlanar_bilinearSide_pos k)
          M h n) x) atTop
      (𝓝 (referencePlanar_widthBilinearSelectedDensity w χ s j h n x)) := by
  have hp := (referencePlanar_widthPotentialProduct_tendsto w hw x).comp
    referencePlanar_bilinearSide_tendsto
  have hl := (referencePlanar_bilinearSelection χ s j).bandLogDensity_tendsto
    (fun k : ℝ => referenceUV_spatialBand (referencePlanar_bilinearSide k) (referencePlanar_bilinearSide_pos k) M h n)
    (referencePlanar_spatialBand h n) x
    (fun c d => referencePlanar_bilinearSpatialBand_tendsto M h n hM c d)
  exact hp.mul hl

/-- The selected torus density lifted to the pinned central configuration cell. -/
@[expose] noncomputable def referencePlanar_widthBilinearLiftedDensity {r q f : ℕ}
    (w L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    ReferenceUVBarePositions r q → ℂ :=
  (referencePlanar_centralConfigs L (referenceUV_bareOutputSite s j)).indicator fun x =>
    referencePlanar_barePotential (referencePlanar_widthPeriodicLift w L) x *
      (referencePlanar_bilinearSelection χ s j).bandLogDensity (referenceUV_spatialBand L hL M h n) x

/-- The lifted density is measurable when the side is at least the width. -/
theorem referencePlanar_widthBilinearLiftedDensity_measurable {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w L : ℝ) (hw : 0 < w) (hL : 0 < L) (hwL : w ≤ L)
    (M : ℕ) (h : ℤ) (n : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Measurable (referencePlanar_widthBilinearLiftedDensity w L hL M h n χ s j) := by
  unfold referencePlanar_widthBilinearLiftedDensity
  refine Measurable.indicator ?_ ?_
  · have hp : Continuous (referencePlanar_barePotential (r := r) (q := q)
        (referencePlanar_widthPeriodicLift w L)) := by
      unfold referencePlanar_barePotential
      apply continuous_finsetProd
      intro i _
      exact (referencePlanar_widthPotentialLine_continuous w L hw hwL).comp
        ((continuous_apply _).sub (continuous_apply _))
    exact (hp.mul (referencePlanar_torusBilinearBandLog_continuous L hL M h n χ s j)).measurable
  · unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet

/-- The fixed-width lifted selected densities converge pointwise to the planar
selected density as the side tends to infinity. -/
theorem referencePlanar_widthBilinearLiftedDensity_tendsto {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    Tendsto (fun k : ℝ => referencePlanar_widthBilinearLiftedDensity w (referencePlanar_bilinearSide k)
      (referencePlanar_bilinearSide_pos k) M h n χ s j x) atTop
      (𝓝 (referencePlanar_widthBilinearSelectedDensity w χ s j h n x)) := by
  have hin : ∀ᶠ k : ℝ in atTop,
      x ∈ referencePlanar_centralConfigs (referencePlanar_bilinearSide k)
        (referenceUV_bareOutputSite s j) := by
    have hfin : ∀ i, ∀ᶠ k : ℝ in atTop, ‖x i‖ ≤ referencePlanar_bilinearSide k / 2 := fun i =>
      (referencePlanar_bilinearSide_tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop _
    filter_upwards [eventually_all.mpr hfin] with k hk
    intro i _
    dsimp only
    split_ifs
    · exact Set.mem_univ _
    · exact mem_closedBall_zero_iff.mpr (hk i)
  refine (referencePlanar_widthBilinearSelectedDensity_tendsto w hw M h n hM χ s j x).congr' ?_
  filter_upwards [hin] with k hk
  unfold referencePlanar_widthBilinearLiftedDensity
  rw [Set.indicator_of_mem hk]

/-- Local bounds and uniform tails of the fixed-width lifted densities. -/
@[expose] def ReferencePlanarWidthBilinearTorusSelectionTails {r q f : ℕ} (w : ℝ)
    (M : ℕ) (h : ℤ) (n : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) : Prop :=
  (∀ R : ℕ, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ k : ℝ in atTop, ∀ x ∈ referencePlanar_boxConfigs R,
    ‖referencePlanar_widthBilinearLiftedDensity w (referencePlanar_bilinearSide k) (referencePlanar_bilinearSide_pos k)
      M h n χ s j x‖ₑ ≤ K) ∧
  (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℕ, ∀ᶠ k : ℝ in atTop,
    ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ,
      ‖referencePlanar_widthBilinearLiftedDensity w (referencePlanar_bilinearSide k) (referencePlanar_bilinearSide_pos k)
        M h n χ s j x‖ₑ ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j) ≤ ε)

/-- Fixed-width analogue of the all-site selection tails. -/
theorem referencePlanar_widthBilinearTorusSelectionTails {r q f : ℕ} [Nonempty (Fin (r+q))] (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ)
    (n : ℕ) (hM : h + (n : ℤ) ≤ M) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    ReferencePlanarWidthBilinearTorusSelectionTails w M h n χ s j := by
  classical
  obtain ⟨g, hgm, hgi, hge, B, hB, hB1, hgB, hmaj⟩ := referencePlanar_widthLineMajorant w hw M h n hM
  set A := referencePlanar_bilinearSelection χ s j with hA
  set root := referenceUV_bareOutputSite s j with hroot
  obtain ⟨bs, ws, hbp, hwp, hbs, hws⟩ := referencePlanar_bilinearSelection_sites χ s j
  set β : ℝ := B.toReal with hβdef
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  -- the line values and their global bounds
  have hbandB : ∀ L (hL1 : max 1 w ≤ L) (hL : 0 < L) ω d,
      ‖referenceUV_spatialBand L hL M h n ω d‖ₑ ≤ B := fun L hL1 hL ω d => by
    obtain ⟨z, hz, -⟩ := referencePlanar_exists_wrap hL d
    rw [← referencePlanar_spatialBand_enorm_add_shift L hL M h n ω d z]
    exact ((hmaj L hL1 hL).1 ω _ hz).trans (hgB _)
  have hpotB : ∀ L (hL1 : max 1 w ≤ L) d,
      ‖referencePlanar_widthPeriodicLift w L d‖ₑ ≤ B :=
    fun L hL1 d => by
    have hL : 0 < L := lt_of_lt_of_le (by positivity : 0 < max 1 w) hL1
    obtain ⟨z, hz, -⟩ := referencePlanar_exists_wrap hL d
    rw [← referencePlanar_widthPotentialLine_add_shift w L hw d z]
    exact ((hmaj L hL1 hL).2 _ hz).trans (hgB _)
  have hbandβ : ∀ L (hL1 : max 1 w ≤ L) (hL : 0 < L) ω d,
      ‖referenceUV_spatialBand L hL M h n ω d‖ ≤ β := fun L hL1 hL ω d => by
    rw [hβdef, ← toReal_enorm]
    exact ENNReal.toReal_mono hB (hbandB L hL1 hL ω d)
  -- the index set of tree terms
  let T := Σ S : Finset (ForestPair (Fin (r+q))),
    ContractionHistory A.contractedPairs S.toList.length
  let Tset : Finset T := (wickSpanningTrees (V := Fin (r+q))).sigma fun S =>
    compatibleContractionHistories S.toList A.occurrences.blackVertex A.occurrences.whiteVertex
  let ends : ∀ t : T, Fin r ⊕ Fin t.1.toList.length → Fin (2*r+q) × Fin (2*r+q) := fun t =>
    referencePlanar_lineEnds bs ws (jetKernelOneStepHistoryBlackEmbedding t.2)
      (jetKernelOneStepHistoryWhiteEmbedding t.2)
  let V : ∀ L : ℝ, 0 < L → ∀ t : T, Fin r ⊕ Fin t.1.toList.length → ℝ × ℝ → ℝ≥0∞ :=
    fun L hL t => Sum.elim
      (fun _ d => ‖referencePlanar_widthPeriodicLift w L d‖ₑ)
      (fun l d => ‖referenceUV_spatialBand L hL M h n
        (A.blackChirality (jetKernelOneStepHistoryBlackEmbedding t.2 l)) d‖ₑ)
  let c : T → ℝ≥0∞ := fun t => if t ∈ Tset then
      ‖(monomialBasis A.probeSize).coord A.monomial
          (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes 0))‖ₑ *
        ENNReal.ofReal ((A.contractedPairs - t.1.toList.length).factorial *
          β ^ (A.contractedPairs - t.1.toList.length))
    else 0
  have hc : ∀ t, c t ≠ ∞ := fun t => by
    dsimp only [c]; split_ifs
    · exact ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  -- the pointwise expansion of the lifted density into line systems
  have hexp : ∀ L (hL1 : max 1 w ≤ L) (hL : 0 < L) (x : ReferenceUVBarePositions r q),
      ‖referencePlanar_widthBilinearLiftedDensity w L hL M h n χ s j x‖ₑ ≤
        (referencePlanar_centralConfigs L root).indicator
          (fun x => ∑ t, c t * ∏ l, V L hL t l (x (ends t l).1 - x (ends t l).2)) x := by
    intro L hL1 hL x
    unfold referencePlanar_widthBilinearLiftedDensity
    rw [enorm_indicator_eq_indicator_enorm]
    refine indicator_le_indicator ?_
    set Cx := referenceUV_bandOccurrenceCovariance (referenceUV_spatialBand L hL M h n)
      A.blackChirality A.whiteChirality (A.blackPosition x) (A.whitePosition x) with hCx
    have hCβ : ∀ i i', ‖Cx i i'‖ ≤ β := by
      intro i i'
      simp only [Cx, referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
      split_ifs
      · rw [norm_neg]; exact hbandβ L hL1 hL _ _
      · simpa using hβ0
    have hCline : ∀ i i', ‖Cx i i'‖ₑ ≤
        ‖referenceUV_spatialBand L hL M h n (A.blackChirality i) (x (bs i) - x (ws i'))‖ₑ := by
      intro i i'
      rw [hCx, ← hbp x i, ← hwp x i']
      simp only [referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
      split_ifs
      · rw [enorm_neg]
      · simp
    set K0 := ‖(monomialBasis A.probeSize).coord A.monomial
      (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes 0))‖ₑ
    have hpot : ‖referencePlanar_barePotential (fun y => referencePlanar_widthPeriodicLift w L y) x‖ₑ = ∏ c', ‖referencePlanar_widthPeriodicLift w L
            (x (referenceUV_barePair c' 0) - x (referenceUV_barePair c' 1))‖ₑ := by
      simp only [referencePlanar_barePotential, enorm_eq_nnnorm, nnnorm_prod,
        ENNReal.ofNNReal_finsetProd]
    have hterm : ∀ t : T, ‖referencePlanar_barePotential
          (fun y => referencePlanar_widthPeriodicLift w L y) x‖ₑ *
        (K0 * ENNReal.ofReal ((A.contractedPairs - t.1.toList.length).factorial *
            β ^ (A.contractedPairs - t.1.toList.length)) *
          ∏ l, ‖Cx (jetKernelOneStepHistoryBlackEmbedding t.2 l)
            (jetKernelOneStepHistoryWhiteEmbedding t.2 l)‖ₑ) ≤
        K0 * ENNReal.ofReal ((A.contractedPairs - t.1.toList.length).factorial *
            β ^ (A.contractedPairs - t.1.toList.length)) *
          ∏ l, V L hL t l (x (ends t l).1 - x (ends t l).2) := by
      intro t
      rw [Fintype.prod_sum_type, hpot]
      simp only [V, ends, referencePlanar_lineEnds, Sum.elim_inl, Sum.elim_inr]
      calc _ = K0 * ENNReal.ofReal ((A.contractedPairs - t.1.toList.length).factorial *
              β ^ (A.contractedPairs - t.1.toList.length)) *
            ((∏ c', ‖referencePlanar_widthPeriodicLift w L
              (x (referenceUV_barePair c' 0) - x (referenceUV_barePair c' 1))‖ₑ) *
            ∏ l, ‖Cx (jetKernelOneStepHistoryBlackEmbedding t.2 l)
              (jetKernelOneStepHistoryWhiteEmbedding t.2 l)‖ₑ) := by ring
        _ ≤ _ := by gcongr with l; exact hCline _ _
    rw [enorm_mul, ReferenceUVSelectedCoefficient.bandLogDensity_eq_markedTree,
      referencePlanar_bilinearSelection_probes χ s j x]
    refine (mul_le_mul' le_rfl
      (referencePlanar_markedTree_enorm_le A.occurrences _ _ Cx β hCβ)).trans ?_
    rw [Finset.sum_sigma', Finset.mul_sum]
    have hRHS : (∑ t, c t * ∏ l, V L hL t l (x (ends t l).1 - x (ends t l).2)) =
        ∑ t ∈ Tset, K0 * ENNReal.ofReal ((A.contractedPairs - t.1.toList.length).factorial *
            β ^ (A.contractedPairs - t.1.toList.length)) *
          ∏ l, V L hL t l (x (ends t l).1 - x (ends t l).2) := by
      simp only [c, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hRHS]
    exact Finset.sum_le_sum fun t _ => hterm t
  have hVB : ∀ L (hL1 : max 1 w ≤ L) (hL : 0 < L) (t : T) l d, V L hL t l d ≤ B := by
    intro L hL1 hL t l d
    cases l with
    | inl c' => exact hpotB L hL1 d
    | inr l => exact hbandB L hL1 hL _ d
  have hVm : ∀ L (hL1 : max 1 w ≤ L) (hL : 0 < L) (t : T) l, Measurable (V L hL t l) := by
    intro L hL1 hL t l
    cases l with
    | inl c' => exact (referencePlanar_widthPotentialLine_continuous w L hw ((le_max_right _ _).trans hL1)).enorm.measurable
    | inr l => exact (referencePlanar_torusSpatialBand_continuous L hL M h n _).enorm.measurable
  have hcentral : ∀ L, MeasurableSet (referencePlanar_centralConfigs (r := r) (q := q) L root) :=
    fun L => MeasurableSet.univ_pi fun i => by
      split_ifs
      · exact MeasurableSet.univ
      · exact Metric.isClosed_closedBall.measurableSet
  unfold ReferencePlanarWidthBilinearTorusSelectionTails
  refine ⟨fun R => ⟨∑ t, c t * B ^ Fintype.card (Fin r ⊕ Fin t.1.toList.length), ?_,
    ((referencePlanar_bilinearSide_tendsto.eventually_ge_atTop (max 1 w)).mono fun k hk x _ => ?_)⟩, fun ε hε => ?_⟩
  · exact ENNReal.sum_ne_top.mpr fun t _ => ENNReal.mul_ne_top (hc t) (ENNReal.pow_ne_top hB)
  · refine (hexp _ (hk) _ x).trans
      ((Set.indicator_le_self _ _ x).trans (Finset.sum_le_sum fun t _ => mul_le_mul' le_rfl ?_))
    calc ∏ l, V _ _ t l _ ≤ ∏ _l : Fin r ⊕ Fin t.1.toList.length, B :=
          Finset.prod_le_prod fun l _ => hVB _ (hk) _ t l _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  · have hUt : ∀ t : T, ∃ U : ℕ → ℝ≥0∞, Tendsto U atTop (𝓝 0) ∧
        ∀ L (hL1 : max 1 w ≤ L) (hL : 0 < L) (R : ℕ), c t * ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ,
          (referencePlanar_centralConfigs L root).indicator
            (fun x => ∏ l, V L hL t l (x (ends t l).1 - x (ends t l).2)) x
          ∂referencePlanar_barePinnedMeasure root ≤ U R := by
      intro t
      by_cases ht : t ∈ Tset
      · obtain ⟨hS, hhist⟩ := Finset.mem_sigma.mp ht
        have hcomp := (Finset.mem_filter.mp hhist).2
        have hconn := referencePlanar_lineEnds_connected A.occurrences.blackVertex
          A.occurrences.whiteVertex bs ws hbs hws t.1 hS t.2 hcomp
        obtain ⟨U, hU, hbound⟩ :=
          referencePlanar_lineSystem_tail root (ends t) hconn g hgm hgi hge B hB hB1 hgB
        refine ⟨fun R => c t * U R, ?_, fun L hL1 hL R => mul_le_mul' le_rfl ?_⟩
        · simpa using ENNReal.Tendsto.const_mul hU (Or.inr (hc t))
        · refine hbound L hL (V L hL t) (fun l d z => ?_) (fun l d hd => ?_) R
          · cases l with
            | inl c' =>
              simp only [V, Sum.elim_inl]
              rw [referencePlanar_widthPotentialLine_add_shift w L hw]
            | inr l => exact referencePlanar_spatialBand_enorm_add_shift L hL M h n _ d z
          · cases l with
            | inl c' => exact (hmaj L hL1 hL).2 d hd
            | inr l => exact (hmaj L hL1 hL).1 _ d hd
      · exact ⟨fun _ => 0, tendsto_const_nhds, fun L hL1 hL R => by simp [c, ht]⟩
    choose U hU0 hUb using hUt
    have hsum : Tendsto (fun R => ∑ t, U t R) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun t _ => hU0 t
    obtain ⟨R, hR⟩ := (hsum.eventually (Iic_mem_nhds hε)).exists
    refine ⟨R, (referencePlanar_bilinearSide_tendsto.eventually_ge_atTop (max 1 w)).mono fun k hk => ?_⟩
    have hL1 := hk
    have hL := referencePlanar_bilinearSide_pos k
    have hPm : ∀ t : T, Measurable ((referencePlanar_centralConfigs (referencePlanar_bilinearSide k)
        root).indicator (fun x : ReferenceUVBarePositions r q =>
          ∏ l, V _ hL t l (x (ends t l).1 - x (ends t l).2))) := fun t =>
      (Finset.measurable_prod _ fun l _ => (hVm _ hL1 hL t l).comp
        ((measurable_pi_apply (ends t l).1).sub (measurable_pi_apply (ends t l).2))).indicator
        (hcentral _)
    calc _ ≤ ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ, ∑ t, c t *
            (referencePlanar_centralConfigs (referencePlanar_bilinearSide k) root).indicator
              (fun x => ∏ l, V _ hL t l (x (ends t l).1 - x (ends t l).2)) x
            ∂referencePlanar_barePinnedMeasure root := by
          refine lintegral_mono fun x => (hexp _ hL1 hL x).trans ?_
          by_cases hx : x ∈ referencePlanar_centralConfigs (referencePlanar_bilinearSide k) root
          · simp only [indicator_of_mem hx, le_refl]
          · simp only [indicator_of_notMem hx, mul_zero, Finset.sum_const_zero, le_refl]
      _ = ∑ t, c t * ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ,
            (referencePlanar_centralConfigs (referencePlanar_bilinearSide k) root).indicator
              (fun x => ∏ l, V _ hL t l (x (ends t l).1 - x (ends t l).2)) x
            ∂referencePlanar_barePinnedMeasure root := by
          rw [lintegral_finsetSum _ fun t _ => (hPm t).const_mul _]
          exact Finset.sum_congr rfl fun t _ => lintegral_const_mul _ (hPm t)
      _ ≤ ∑ t, U t R := Finset.sum_le_sum fun t _ => hUb t _ hL1 hL R
      _ ≤ ε := hR

/-- The fixed-width lifted density is integrable on its pinned cell. -/
theorem referencePlanar_widthBilinearLiftedDensity_integrable {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w L : ℝ) (hw : 0 < w) (hL : 0 < L) (hwL : w ≤ L)
    (M : ℕ) (h : ℤ) (n : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Integrable (referencePlanar_widthBilinearLiftedDensity w L hL M h n χ s j)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) := by
  have hQ : MeasurableSet (referencePlanar_centralConfigs (r := r) (q := q) L
      (referenceUV_bareOutputSite s j)) := by
    unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  have hp : Continuous (referencePlanar_barePotential (r := r) (q := q)
      (referencePlanar_widthPeriodicLift w L)) := by
    unfold referencePlanar_barePotential
    apply continuous_finsetProd
    intro i _
    exact (referencePlanar_widthPotentialLine_continuous w L hw hwL).comp
      ((continuous_apply _).sub (continuous_apply _))
  unfold referencePlanar_widthBilinearLiftedDensity
  refine (integrable_indicator_iff hQ).mpr ?_
  change Integrable _ ((referencePlanar_barePinnedMeasure _).restrict _)
  rw [← referencePlanar_torusPinned_eq_restrict]
  exact referencePlanar_torusPinned_integrable L _ _
    (hp.mul (referencePlanar_torusBilinearBandLog_continuous L hL M h n χ s j))

/-- **`L¹` convergence from local bounds and uniform tails.** Let `B R` be sets of
finite measure. If `F k → f` almost everywhere, each `F k` is eventually bounded on
`B R` uniformly in `k`, and the tails of `F k` off `B R` are eventually small
uniformly in `k` for suitable `R`, then `F k → f` in `L¹(ν)`. The tail of `f` is
controlled by Fatou's lemma, so no separate integrability of `f` is assumed. -/
private theorem lintegral_sub_tendsto_of_real_tails {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (F : ℝ → X → ℂ) (f : X → ℂ) (hF : ∀ k, AEStronglyMeasurable (F k) ν)
    (hf : AEStronglyMeasurable f ν) (B : ℕ → Set X) (hB : ∀ R, MeasurableSet (B R))
    (hBfin : ∀ R, ν (B R) ≠ ∞)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun k => F k x) atTop (𝓝 (f x)))
    (hloc : ∀ R, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ k in atTop, ∀ x ∈ B R, ‖F k x‖ₑ ≤ K)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R, ∀ᶠ k in atTop, ∫⁻ x in (B R)ᶜ, ‖F k x‖ₑ ∂ν ≤ ε) :
    Tendsto (fun k => ∫⁻ x, ‖F k x - f x‖ₑ ∂ν) atTop (𝓝 0) := by
  have hlimE : ∀ᵐ x ∂ν, Tendsto (fun k => ‖F k x‖ₑ) atTop (𝓝 ‖f x‖ₑ) :=
    hlim.mono fun x hx => (continuous_enorm.tendsto _).comp hx
  -- the tail of `f`, by Fatou
  have hftail (R : ℕ) (ε : ℝ≥0∞) (hR : ∀ᶠ k in atTop, ∫⁻ x in (B R)ᶜ, ‖F k x‖ₑ ∂ν ≤ ε) :
      ∫⁻ x in (B R)ᶜ, ‖f x‖ₑ ∂ν ≤ ε := by
    calc
      ∫⁻ x in (B R)ᶜ, ‖f x‖ₑ ∂ν
          = ∫⁻ x in (B R)ᶜ, liminf (fun k => ‖F k x‖ₑ) atTop ∂ν := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        exact hlimE.mono fun x hx => hx.liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x in (B R)ᶜ, ‖F k x‖ₑ ∂ν) atTop :=
        lintegral_liminf_le' fun k => (hF k).enorm.restrict
      _ ≤ ε := liminf_le_of_frequently_le' hR.frequently
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨R, hR⟩ := htail (ε / 3) hε3
  obtain ⟨K, hK, hKev⟩ := hloc R
  have hfloc : ∀ᵐ x ∂ν, x ∈ B R → ‖f x‖ₑ ≤ K := by
    filter_upwards [hlimE] with x hx hxB
    exact le_of_tendsto hx (hKev.mono fun k hk => hk x hxB)
  -- local convergence on `B R` by dominated convergence
  have hdct : Tendsto (fun k => ∫⁻ x in B R, ‖F k x - f x‖ₑ ∂ν) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ in B R, (0 : ℝ≥0∞) ∂ν := by simp
    rw [h0]
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => 2 * K)
      (Eventually.of_forall fun k => ((hF k).sub hf).enorm.restrict) ?_ ?_ ?_
    · filter_upwards [hKev] with k hk
      refine (ae_restrict_iff' (hB R)).mpr ?_
      filter_upwards [hfloc] with x hfx hxB
      calc
        ‖F k x - f x‖ₑ ≤ ‖F k x‖ₑ + ‖f x‖ₑ := enorm_sub_le
        _ ≤ K + K := add_le_add (hk x hxB) (hfx hxB)
        _ = 2 * K := (two_mul K).symm
    · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hK) (hBfin R)
    · refine ae_restrict_of_ae ?_
      filter_upwards [hlim] with x hx
      have h := (continuous_enorm.tendsto _).comp (hx.sub_const (f x))
      rw [sub_self, enorm_zero] at h
      exact h
  have hev := (hdct.eventually (ge_mem_nhds hε3)).and hR
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hN k hk
  have h3 := hftail R (ε / 3) hR
  rw [← lintegral_add_compl _ (hB R)]
  calc
    ∫⁻ x in B R, ‖F k x - f x‖ₑ ∂ν + ∫⁻ x in (B R)ᶜ, ‖F k x - f x‖ₑ ∂ν
        ≤ ε / 3 + (∫⁻ x in (B R)ᶜ, ‖F k x‖ₑ ∂ν + ∫⁻ x in (B R)ᶜ, ‖f x‖ₑ ∂ν) := by
      refine add_le_add h1 ?_
      rw [← lintegral_add_left' (hF k).enorm.restrict]
      exact lintegral_mono fun x => enorm_sub_le
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add le_rfl (add_le_add h2 h3)
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- The selected fixed-width planar density is integrable and is the L¹ limit of
its lifted torus counterparts. -/
theorem referencePlanar_widthBilinearSelection_tendsto {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Integrable (referencePlanar_widthBilinearSelectedDensity w χ s j h n)
        (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) ∧
      Tendsto (fun k : ℝ => ∫⁻ x, ‖referencePlanar_widthBilinearSelectedDensity w χ s j h n x -
          referencePlanar_widthBilinearLiftedDensity w (referencePlanar_bilinearSide k) (referencePlanar_bilinearSide_pos k)
            M h n χ s j x‖ₑ
          ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) atTop (𝓝 0) := by
  classical
  set ν := referencePlanar_barePinnedMeasure (r := r) (q := q) (referenceUV_bareOutputSite s j)
  let F : ℝ → ReferenceUVBarePositions r q → ℂ := fun k : ℝ =>
    if w ≤ referencePlanar_bilinearSide k then
      referencePlanar_widthBilinearLiftedDensity w (referencePlanar_bilinearSide k) (referencePlanar_bilinearSide_pos k)
        M h n χ s j else 0
  let g := referencePlanar_widthBilinearSelectedDensity w χ s j h n
  have he : ∀ᶠ k : ℝ in atTop, w ≤ referencePlanar_bilinearSide k :=
    referencePlanar_bilinearSide_tendsto.eventually_ge_atTop w
  have hF : ∀ᶠ k : ℝ in atTop, F k = referencePlanar_widthBilinearLiftedDensity w
      (referencePlanar_bilinearSide k) (referencePlanar_bilinearSide_pos k) M h n χ s j := by
    filter_upwards [he] with k hk
    simp [F, hk]
  have hFm (k : ℝ) : Measurable (F k) := by
    dsimp only [F]
    split_ifs with hk
    · exact referencePlanar_widthBilinearLiftedDensity_measurable w _ hw _ hk M h n χ s j
    · exact measurable_const
  have hlim (x : ReferenceUVBarePositions r q) : Tendsto (fun k : ℝ => F k x) atTop (𝓝 (g x)) :=
    (referencePlanar_widthBilinearLiftedDensity_tendsto w hw M h n hM χ s j x).congr'
      (hF.mono fun k hk => congrFun hk x |>.symm)
  have hgm : Measurable g := measurable_of_tendsto_metrizable (fun k : ℕ => hFm k)
    (tendsto_pi_nhds.mpr fun x => (hlim x).comp tendsto_natCast_atTop_atTop)
  have hT := referencePlanar_widthBilinearTorusSelectionTails w hw M h n hM χ s j
  have hlocal : ∀ R : ℕ, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ k : ℝ in atTop,
      ∀ x ∈ referencePlanar_boxConfigs R, ‖F k x‖ₑ ≤ K := by
    intro R
    obtain ⟨K, hK, hk⟩ := hT.1 R
    refine ⟨K, hK, ?_⟩
    filter_upwards [hk, hF] with k hk heq
    simpa only [heq] using hk
  have htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℕ, ∀ᶠ k : ℝ in atTop,
      ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ, ‖F k x‖ₑ ∂ν ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hT.2 ε hε
    refine ⟨R, ?_⟩
    filter_upwards [hR, hF] with k hk heq
    simpa only [heq] using hk
  have hL1 := lintegral_sub_tendsto_of_real_tails ν F g
    (fun k : ℝ => (hFm k).aestronglyMeasurable) hgm.aestronglyMeasurable
    referencePlanar_boxConfigs referencePlanar_boxConfigs_measurableSet
    (referencePlanar_barePinnedMeasure_boxConfigs_ne_top _) (ae_of_all _ hlim) hlocal htail
  have hL1' : Tendsto (fun k : ℝ => ∫⁻ x, ‖g x - F k x‖ₑ ∂ν) atTop (𝓝 0) :=
    hL1.congr fun k : ℝ => lintegral_congr fun x => enorm_sub_rev _ _
  have hgoal : Tendsto (fun k : ℝ => ∫⁻ x, ‖g x -
      referencePlanar_widthBilinearLiftedDensity w (referencePlanar_bilinearSide k) (referencePlanar_bilinearSide_pos k)
        M h n χ s j x‖ₑ ∂ν) atTop (𝓝 0) := by
    apply hL1'.congr'
    filter_upwards [hF] with k hk
    rw [hk]
  refine ⟨⟨hgm.aestronglyMeasurable, ?_⟩, hgoal⟩
  obtain ⟨k, hk, hwk⟩ := ((hL1'.eventually (gt_mem_nhds zero_lt_one)).and he).exists
  have hFi : Integrable (F k) ν := by
    simp only [F, if_pos hwk]
    exact referencePlanar_widthBilinearLiftedDensity_integrable w _ hw _ hwk M h n χ s j
  have hle : ∫⁻ x, ‖g x‖ₑ ∂ν ≤ ∫⁻ x, ‖g x - F k x‖ₑ ∂ν + ∫⁻ x, ‖F k x‖ₑ ∂ν := by
    calc ∫⁻ x, ‖g x‖ₑ ∂ν ≤ ∫⁻ x, (‖g x - F k x‖ₑ + ‖F k x‖ₑ) ∂ν :=
          lintegral_mono fun x => by
            calc ‖g x‖ₑ = ‖(g x - F k x) + F k x‖ₑ := by rw [sub_add_cancel]
              _ ≤ ‖g x - F k x‖ₑ + ‖F k x‖ₑ := enorm_add_le _ _
      _ = _ := lintegral_add_left (hgm.sub (hFm k)).enorm _
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hk.trans ENNReal.one_lt_top, hFi.2⟩)

/-- Taking a cutoff difference commutes with the finite signed projection. -/
theorem referenceUV_symmetrizeBilinearCoefficient_sub {f q : ℕ}
    (W V : (ReferenceUVBilinearChiralities q) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    referenceUV_symmetrizeBilinearCoefficient (fun c a p => W c a p - V c a p) χ α j =
      referenceUV_symmetrizeBilinearCoefficient W χ α j - referenceUV_symmetrizeBilinearCoefficient V χ α j := by
  have hmap (μ ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
      (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ((Fin f ⊕ Fin q) → ℝ × ℝ)) :
      (μ - ν).map g = μ.map g - ν.map g :=
    map_sub (VectorMeasure.mapGm g) μ ν
  simp only [referenceUV_symmetrizeBilinearCoefficient, hmap, smul_sub, Finset.sum_sub_distrib]

/-- The signed permutation projection costs at most the average of the total
variations of the ordered measures. -/
theorem referencePlanar_symmetrizeBilinear_variation_le {f q : ℕ}
    (W : (ReferenceUVBilinearChiralities q) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    (referenceUV_symmetrizeBilinearCoefficient W χ α j).variation univ ≤
      ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
          (W (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)).variation univ := by
  unfold referenceUV_symmetrizeBilinearCoefficient
  refine (referencePlanar_variation_smul_univ_le _ _).trans (mul_le_mul' le_rfl ?_)
  refine (referencePlanar_variation_finsetSum_univ_le _ _).trans
    (Finset.sum_le_sum fun p _ => ?_)
  refine (referencePlanar_variation_finsetSum_univ_le _ _).trans
    (Finset.sum_le_sum fun t _ => ?_)
  dsimp only
  refine (referencePlanar_variation_smul_univ_le _ _).trans ?_
  have hs : ‖((p.sign : ℤ) : ℂ)‖ₑ = 1 := by
    rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]
  rw [hs, one_mul]
  exact referencePlanar_variation_map_univ_le _
    (Measurable.of_eval fun i => measurable_pi_apply ((p.sumCongr t) i))

/-- The selected torus coefficient is the pushforward of its fixed-width lifted density. -/
theorem referencePlanar_widthBilinearAnchoredLog_eq_lifted {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w T : ℝ) (hw : 0 < w) (hT : 0 < T) (hT₁ : 1 ≤ T) (M : ℕ) (h : ℤ) (n : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    let L := w * T
    let hL : 0 < L := mul_pos hw hT
    (referenceUV_bilinearSelectedCoefficient L (referencePlanar_widthTorusPotential T w hT hw) χ s j).anchoredLog
        L hL M h n j =
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).withDensityᵥ
          (referencePlanar_widthBilinearLiftedDensity w L hL M h n χ s j)).map
        (referenceUV_reanchor j ∘ fun x i => x (referenceUV_bareOutputSite s i)) := by
  let L := w * T
  have hL : 0 < L := mul_pos hw hT
  have hwL : w ≤ L := by dsimp [L]; nlinarith
  set a := referenceUV_bilinearSelectedCoefficient L (referencePlanar_widthTorusPotential T w hT hw) χ s j
  set anchor := referenceUV_bareOutputSite s j
  set m := Measure.pi (referencePlanar_torusPinnedFactor L anchor) with hm
  let P : ReferenceUVBarePositions r q → ℂ := referencePlanar_barePotential
    (fun y => referencePlanar_widthTorusPotential T w hT hw (referenceUV_toSquareTorus L y))
  let D : ReferenceUVBarePositions r q → ℂ :=
    (referencePlanar_bilinearSelection χ s j).bandLogDensity (referenceUV_spatialBand L hL M h n)
  have hP : Continuous P := by
    have hlift := referencePlanar_widthTorusPotential_lift T w hT hw
    have hp : Continuous (referencePlanar_widthPeriodicLift w L) :=
      referencePlanar_widthPotentialLine_continuous w L hw hwL
    unfold P referencePlanar_barePotential
    apply continuous_finsetProd
    intro i _
    have heq : (fun y => referencePlanar_widthTorusPotential T w hT hw
        (referenceUV_toSquareTorus L y)) = referencePlanar_widthPeriodicLift w L := hlift
    rw [heq]
    exact hp.comp ((continuous_apply _).sub (continuous_apply _))
  have hD : Continuous D := referencePlanar_torusBilinearBandLog_continuous L hL M h n χ s j
  have hPi := referencePlanar_torusPinned_integrable L anchor P hP
  have hPD := referencePlanar_torusPinned_integrable L anchor _ (hP.mul hD)
  have hmeas : a.measure = m.withDensityᵥ P := rfl
  have hlog : a.logDensity L hL M h n = D := by
    funext x
    rw [ReferenceUVSelectedCoefficient.logDensity_eq_band]
    exact referencePlanar_bilinearSelection_bandLogDensity L _ χ s j _ x
  have hi : (m.withDensityᵥ P).Integrable D := by
    change Integrable D (m.withDensityᵥ P).variation
    rw [Measure.variation_withDensityᵥ hPi]
    have hfin : IsFiniteMeasure (m.withDensity fun x => ‖P x‖ₑ) :=
      ⟨by simpa [MeasureTheory.withDensity_apply] using
        (show (∫⁻ x, ‖P x‖ₑ ∂m) < ⊤ from hPi.2)⟩
    let K : Set (ReferenceUVBarePositions r q) :=
      Set.univ.pi (fun _ => Metric.closedBall 0 (|L|/2))
    have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
    have hk : ∀ᵐ x ∂m, x ∈ K := by
      have hi (i : Fin (2*r+q)) : ∀ᵐ u ∂referencePlanar_torusPinnedFactor L anchor i,
          u ∈ Metric.closedBall (0 : ℝ × ℝ) (|L|/2) := by
        unfold referencePlanar_torusPinnedFactor
        split_ifs
        · rw [ae_dirac_eq]
          exact Metric.mem_closedBall_self (by positivity)
        · refine (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun u hu => ?_
          exact Metric.closedBall_subset_closedBall
            (div_le_div_of_nonneg_right (le_abs_self L) (by norm_num)) hu
      filter_upwards [eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (hi i))]
        with x hx
      exact fun i _ => hx i
    have hk' : ∀ᵐ x ∂(m.withDensity fun x => ‖P x‖ₑ), x ∈ K :=
      (withDensity_absolutelyContinuous _ _).ae_le hk
    rw [← Measure.restrict_eq_self_of_ae_mem hk']
    exact hD.continuousOn.integrableOn_compact hK
  have hQ : MeasurableSet (referencePlanar_centralConfigs (r := r) (q := q) L anchor) := by
    unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  change a.anchoredLog L hL M h n j = _
  unfold ReferenceUVSelectedCoefficient.anchoredLog
  rw [hmeas, hlog, referenceUV_withDensityᵥ_mul m P D hPi hD.measurable hi hPD, hm,
    referencePlanar_torusPinned_eq_restrict,
    referencePlanar_withDensityᵥ_restrict _ hQ]
  have hp : P = referencePlanar_barePotential (referencePlanar_widthPeriodicLift w L) := by
    dsimp only [P]
    have hlift := referencePlanar_widthTorusPotential_lift T w hT hw
    exact congrArg referencePlanar_barePotential hlift
  rw [hp]
  rfl

theorem referencePlanar_widthBilinearOrderedCoefficient_sub_variation_le {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w T : ℝ) (hw : 0 < w) (hT : 0 < T) (hT₁ : 1 ≤ T) (M : ℕ) (h : ℤ) (n : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (hP : ∀ s : {s // s ∈ referenceUV_bareSelections r q f},
      Integrable (referencePlanar_widthBilinearSelectedDensity w χ s j h n)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j))) :
    (referencePlanar_widthBilinearOrderedCoefficient (r := r) w χ α h n j -
        referenceUV_torusOrderedBilinearCoefficient (r := r) (w * T) (mul_pos hw hT) (referencePlanar_widthTorusPotential T w hT hw)
          χ α M h n j).variation univ ≤
      ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bilinearRetainedWord χ s = α),
          ∫⁻ x, ‖referencePlanar_widthBilinearSelectedDensity w χ s j h n x -
            referencePlanar_widthBilinearLiftedDensity w (w * T) (mul_pos hw hT) M h n χ s j x‖ₑ
            ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j) := by
  unfold referencePlanar_widthBilinearOrderedCoefficient referenceUV_torusOrderedBilinearCoefficient
    referenceUV_anchoredCoefficient
  simp_rw [referencePlanar_widthBilinearAnchoredLog_eq_lifted w T hw hT hT₁ M h n χ _ j]
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  refine (referencePlanar_variation_smul_univ_le _ _).trans (mul_le_mul' le_rfl ?_)
  refine (referencePlanar_variation_finsetSum_univ_le _ _).trans
    (Finset.sum_le_sum fun s _ => ?_)
  unfold referencePlanar_widthBilinearSelectedLog
  exact referencePlanar_variation_map_sub_le _ (hP s)
    (referencePlanar_widthBilinearLiftedDensity_integrable w (w * T) hw (mul_pos hw hT) (by nlinarith) M h n χ s j)
    ((referenceUV_reanchor_measurable j).comp
      (Measurable.of_eval fun i => measurable_pi_apply _))

/-- **One coefficient, torus against plane**, after the fermion and source
projections. -/
theorem referencePlanar_widthBilinearCoefficient_sub_variation_le {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w T : ℝ) (hw : 0 < w) (hT : 0 < T) (hT₁ : 1 ≤ T) (M : ℕ) (h : ℤ) (n : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (hP : ∀ (χ' : ReferenceUVBilinearChiralities q) (s : {s // s ∈ referenceUV_bareSelections r q f})
      (j' : Fin f ⊕ Fin q), Integrable (referencePlanar_widthBilinearSelectedDensity w χ' s j' h n)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j'))) :
    (referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j -
        referenceUV_torusBilinearCoefficient (r := r) (w * T) (mul_pos hw hT) (referencePlanar_widthTorusPotential T w hT hw)
          χ α M h n j).variation univ ≤
      ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
          ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
            ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
                referenceUV_bilinearRetainedWord (χ ∘ t.symm) s = α ∘ p.symm),
              ∫⁻ x, ‖referencePlanar_widthBilinearSelectedDensity w (χ ∘ t.symm) s ((p.sumCongr t) j) h n x -
                referencePlanar_widthBilinearLiftedDensity w (w * T) (mul_pos hw hT) M h n (χ ∘ t.symm) s
                  ((p.sumCongr t) j) x‖ₑ
                ∂referencePlanar_barePinnedMeasure
                  (referenceUV_bareOutputSite s ((p.sumCongr t) j)) := by
  unfold referencePlanar_widthBilinearCoefficient referenceUV_torusBilinearCoefficient
  rw [← referenceUV_symmetrizeBilinearCoefficient_sub]
  refine (referencePlanar_symmetrizeBilinear_variation_le _ χ α j).trans (mul_le_mul' le_rfl ?_)
  exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ =>
    referencePlanar_widthBilinearOrderedCoefficient_sub_variation_le w T hw hT hT₁ M h n _ _ _ (hP _ · _)

/-- At fixed width the symmetrized torus coefficients converge in total variation
along all real periods tending to infinity. -/
theorem referencePlanar_widthBilinearCoefficient_tendsto {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : ReferenceUVBilinearChiralities q)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    Tendsto (fun k : ℝ =>
      (referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j -
        referenceUV_torusBilinearCoefficient (r := r) (w * (referencePlanar_bilinearSide k / w))
          (mul_pos hw (div_pos (referencePlanar_bilinearSide_pos k) hw))
          (referencePlanar_widthTorusPotential (referencePlanar_bilinearSide k / w) w
            (div_pos (referencePlanar_bilinearSide_pos k) hw) hw) χ α M h n j).variation univ)
      atTop (𝓝 0) := by
  have hS (χ' : ReferenceUVBilinearChiralities q) (s : {s // s ∈ referenceUV_bareSelections r q f}) (j') :=
    referencePlanar_widthBilinearSelection_tendsto w hw M h n hM χ' s j'
  have hP : ∀ (χ' : ReferenceUVBilinearChiralities q) (s : {s // s ∈ referenceUV_bareSelections r q f})
      (j' : Fin f ⊕ Fin q), Integrable (referencePlanar_widthBilinearSelectedDensity w χ' s j' h n)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j')) :=
    fun χ' s j' => (hS χ' s j').1
  have he : ∀ᶠ k : ℝ in atTop, 1 ≤ referencePlanar_bilinearSide k / w := by
    filter_upwards [referencePlanar_bilinearSide_tendsto.eventually_ge_atTop w] with k hk
    exact (one_le_div hw).2 hk
  have heq (k : ℝ) : w * (referencePlanar_bilinearSide k / w) = referencePlanar_bilinearSide k := by
    field_simp
  have hb : ∀ᶠ k : ℝ in atTop,
      (referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j -
        referenceUV_torusBilinearCoefficient (r := r) (w * (referencePlanar_bilinearSide k / w))
          (mul_pos hw (div_pos (referencePlanar_bilinearSide_pos k) hw))
          (referencePlanar_widthTorusPotential (referencePlanar_bilinearSide k / w) w
            (div_pos (referencePlanar_bilinearSide_pos k) hw) hw) χ α M h n j).variation univ ≤
      ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
          ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
            ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
                referenceUV_bilinearRetainedWord (χ ∘ t.symm) s = α ∘ p.symm),
              ∫⁻ x, ‖referencePlanar_widthBilinearSelectedDensity w (χ ∘ t.symm) s ((p.sumCongr t) j) h n x -
                referencePlanar_widthBilinearLiftedDensity w (referencePlanar_bilinearSide k) (referencePlanar_bilinearSide_pos k)
                  M h n (χ ∘ t.symm) s ((p.sumCongr t) j) x‖ₑ
                ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s ((p.sumCongr t) j)) := by
    filter_upwards [he] with k hk
    have hb := referencePlanar_widthBilinearCoefficient_sub_variation_le w (referencePlanar_bilinearSide k / w)
      hw (div_pos (referencePlanar_bilinearSide_pos k) hw) hk M h n χ α j hP
    simpa only [heq k] using hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ => zero_le) hb
  have hc (c : ℂ) : ‖c‖ₑ ≠ ∞ := enorm_ne_top
  rw [show (0 : ℝ≥0∞) = ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
      ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
        ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
          ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bilinearRetainedWord (χ ∘ t.symm) s = α ∘ p.symm), (0 : ℝ≥0∞) by simp]
  exact ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun t _ =>
    ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun s _ => (hS _ s _).2) (Or.inr (hc _)))
    (Or.inr (hc _))

/-- The constant-test marked coefficient converges to the total mass of its
planar measure at fixed coupling order and fixed UV cutoff. -/
theorem referencePlanar_widthBilinearCoefficient_mass_tendsto {r q f : ℕ}
    [Nonempty (Fin (r+q))] (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : ReferenceUVBilinearChiralities q)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    Tendsto (fun L : ℝ =>
      referenceUV_torusBilinearCoefficient (r := r) (w * (referencePlanar_bilinearSide L / w))
        (mul_pos hw (div_pos (referencePlanar_bilinearSide_pos L) hw))
        (referencePlanar_widthTorusPotential (referencePlanar_bilinearSide L / w) w
          (div_pos (referencePlanar_bilinearSide_pos L) hw) hw) χ α M h n j univ)
      atTop (𝓝 (referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j univ)) := by
  let P := referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j
  let T (L : ℝ) :=
    referenceUV_torusBilinearCoefficient (r := r) (w * (referencePlanar_bilinearSide L / w))
      (mul_pos hw (div_pos (referencePlanar_bilinearSide_pos L) hw))
      (referencePlanar_widthTorusPotential (referencePlanar_bilinearSide L / w) w
        (div_pos (referencePlanar_bilinearSide_pos L) hw) hw) χ α M h n j
  change Tendsto (fun L => T L univ) atTop (𝓝 (P univ))
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (referencePlanar_widthBilinearCoefficient_tendsto (r := r) w hw M h n hM χ α j) (fun _ => zero_le)
    (fun L => ?_)
  rw [edist_comm, edist_eq_enorm_sub]
  exact VectorMeasure.enorm_measure_le_variation (P - T L) univ

end TiltedIsing.Impl.RG
