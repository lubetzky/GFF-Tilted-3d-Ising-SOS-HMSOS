-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafSectorReduction
public import TiltedIsing.Impl.Transfer.HmsosInteractingWitnessTailStatement
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.AddCircle.Real
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureDerivative
import TiltedIsing.Impl.Transfer.CofinalCoefficientRgApplications
import TiltedIsing.Impl.RG.CoefficientRgSectorUniformCylinder
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Pressure inputs on the actual HMSOS family -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open Filter Set Topology
open scoped BigOperators
open MeasureTheory

/-- The two-sided empty-source comparison at a fixed temperature and family
parameter. Both partition functions are expressed in the gauge `a = 1`:
the middle expression is the actual zero-source canonical sum and the
bulk normalization is `exp (V_N * P)` (Lemma 5.38 [`lem:deleted-determinant-comparison`]; eq. (5.51) [`eq:canonical-normalization-bound`]; the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
def HmsosCanonicalNormalizationAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {β : ℝ}
    (hβ : β ∈ ((FH K hK).slice β).betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ ((FH K hK).slice β).parameterRange)
    (W : CoefficientRgCompactLiquidWeightSet) (NP : ℕ)
    (c C : ℝ) (P : ℝ × ℝ → ℝ) : Prop :=
  ∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
    NP ≤ (T.scale : ℕ) → ∀ w ∈ W.weights,
      c * Real.exp (coefficientRgCanonicalVolume T * P (coefficientRgLogLiquidCoordinates w)) ≤
          Real.exp (coefficientRgCanonicalLogPartitionAGauge ((FH K hK).slice β) hβ hξ T hT w) ∧
        Real.exp (coefficientRgCanonicalLogPartitionAGauge ((FH K hK).slice β) hβ hξ T hT w) ≤
          C * Real.exp (coefficientRgCanonicalVolume T * P (coefficientRgLogLiquidCoordinates w))

/-- The bulk exponent `p_D + Re Δ` of the deleted determinant comparison
(Lemma 5.38 [`lem:deleted-determinant-comparison`]), for the Fourier-torus dispersion and scalar at the
specified parameter and native liquid weights. -/
noncomputable def hmsosCanonicalBulkExponent
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ) : ℝ :=
  (∫ k in Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi,
      Real.log ‖D ((k.1 : AddCircle (2 * Real.pi)), (k.2 : AddCircle (2 * Real.pi)))‖) /
    (2 * Real.pi) ^ 2 + Δ.re

/-- HMSOS instance of `eq:canonical-normalization-bound` (eq. (5.51) [`eq:canonical-normalization-bound`]). The normalization is the deleted determinant's reference
factor in the native weights. The comparison constants precede temperature.
The cutoff depends on temperature and is shared across the compact weights
and all admitted parameters and tori. -/
def HmsosCanonicalNormalizationBound : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight), IsCompact W →
    ∃ (D : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights →
        AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ)
      (Δ : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → ℂ)
      (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ᶠ β : ℝ in atTop, β ∈ ((FH K hK).slice β).betaRange →
        ∃ NP : ℕ, ∀ ξ : ℝ × ℝ, ξ ∈ (FH K hK).parameterRange →
          ∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
            NP ≤ (T.scale : ℕ) → ∀ w ∈ W,
              let w' := w.toLiquidHoneycombWeights
              let V : ℝ := (T.basis.a * T.basis.d - T.basis.b * T.basis.c).natAbs
              let Z := ∑' M : RGTorusPerfectEdgeMatching T,
                interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient
                  β ξ T hT) w' M
              let M₀ := Real.exp (V * hmsosCanonicalBulkExponent (D β ξ w') (Δ β ξ w'))
              c * M₀ ≤ Z ∧ Z ≤ C * M₀

private def canonicalNormalizationWeight (w : LiquidHoneycombWeights) : NormalizedLiquidWeight :=
  ⟨(w.a, w.b, w.c), w.a_pos, w.b_pos, w.c_pos, w.a_lt, w.b_lt, w.c_lt, w.max_eq_one⟩

private theorem canonicalNormalizationWeight_compact (W : CoefficientRgCompactLiquidWeightSet) :
    IsCompact (canonicalNormalizationWeight '' W.weights) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [Set.image_image]
  let coords (z : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (z 0, z 1, z 2)
  have hc : Continuous coords :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  convert W.coordinates_compact.image hc using 1
  rw [Set.image_image]
  rfl

/-- The law information used by the pressure projection (the proof of Lemma 5.43 [`lem:pressure-equal-density`]).
Each weight has an actual canonical local limit. On one common cofinal
sequence the two one-edge probabilities converge uniformly in the weights. -/
private def HmsosCanonicalPressureLawInput : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K), K.Nonempty →
    ∀ W : CoefficientRgCompactLiquidWeightSet,
      ∃ β₀ : ℝ, 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
          ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
            let F := (FH K hK).slice β
            let hξ := coefficientRgSlopeMemSlice (rangeH K hK) hθ β
            ∃ (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ F.tori)
              (hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k))),
              Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop ∧
              ∃ ν : W.weights → StationaryErgodicLozengeLaw,
                (∀ w : W.weights, CoefficientRgCanonicalInfiniteVolumeLaw F hβ hξ w.val (ν w)) ∧
                ∀ i : Fin 3, i = 1 ∨ i = 0 →
                  TendstoUniformly (fun k (w : W.weights) =>
                    coefficientRgCanonicalCylinderMass
                      (coefficientRgCanonicalLaw F hβ hξ (T k) (hT k) w.val (hne k))
                      {blackVertex (0, 0)} (fun _ => i))
                    (fun w => lozengeOrientationDensity (ν w) i) atTop

/-- Inputs to the pressure projection of `lem:pressure-equal-density`.
The empty-source estimate determines the bulk pressure. The canonical
law input identifies its derivative (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
structure HmsosCanonicalPressureInputs : Prop where
  normalization : HmsosCanonicalNormalizationBound
  law : HmsosCanonicalLocalLimitLawLeaf

/-- The two positive normalization factors give an additive error bounded
uniformly in the torus and log weight. -/
private theorem abs_sub_le_of_exp_comparison {c C q p : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hl : c * Real.exp p ≤ Real.exp q) (hu : Real.exp q ≤ C * Real.exp p) :
    |q - p| ≤ 1 + |Real.log c| + |Real.log C| := by
  rw [← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp] at hl
  rw [← Real.exp_log hC, ← Real.exp_add, Real.exp_le_exp] at hu
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)],
    by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩

private theorem hmsosCanonicalTorusProperties
    {K : Set (ℝ × ℝ)} {T : RGTorusShape} (hT : T ∈ hmsosRgTori K) :
    (T.scale : ℝ) ≤ coefficientRgCanonicalVolume T ∧
      Nonempty (RGTorusPerfectEdgeMatching T) := by
  let p := hmsosRgShapePeriods T hT
  have hL := hmsosRgShapePeriods_lattice T hT
  obtain ⟨M, _⟩ := coefficientRgDiagonalSector_nonempty p.1 p.2.1 p.2.2 hL
  refine ⟨?_, ⟨M⟩⟩
  rw [hmsosRgShapePeriods_scale T hT, coefficientRgCanonicalVolume_eq_torusArea T _ _ _ hL]
  exact_mod_cast (show (p.1 : ℕ) ≤ torusArea p.1 p.2.1 p.2.2 by
    unfold torusArea
    exact Nat.le_mul_of_pos_right _ (by positivity))

/-- Transfer the zero-source bound in the native weights to the pressure
chart. Each configuration has one edge per black site, so the bulk exponent
changes by `-log a` when the canonical partition is expressed in the gauge
`a = 1` (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem hmsosCanonicalNormalizationAt_of_source_bound
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {β : ℝ}
    (hβ : β ∈ ((FH K hK).slice β).betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ ((FH K hK).slice β).parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {NP : ℕ} {c C : ℝ}
    (hc : 0 < c) (p : LiquidHoneycombWeights → ℝ)
    (hn : ∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
      NP ≤ (T.scale : ℕ) → ∀ w ∈ W.weights,
        let Z := ∑' M : RGTorusPerfectEdgeMatching T,
          interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient β ξ T hT) w M
        c * Real.exp (coefficientRgCanonicalVolume T * p w) ≤ Z ∧
          Z ≤ C * Real.exp (coefficientRgCanonicalVolume T * p w)) :
    ∃ P : ℝ × ℝ → ℝ, HmsosCanonicalNormalizationAt (hK := hK) hβ hξ W NP c C P := by
  classical
  let image := coefficientRgLogLiquidCoordinates '' W.weights
  let P (u : ℝ × ℝ) := if hu : u ∈ image then p hu.choose - Real.log hu.choose.a else 0
  refine ⟨P, fun T hT hsize w hw => ?_⟩
  let F := (FH K hK).slice β
  let Z := ∑' M : RGTorusPerfectEdgeMatching T,
    interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M
  have hZ : coefficientRgCanonicalPartitionSum F hβ hξ T hT w = Z := by
    let _ : Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _
    rw [coefficientRgCanonicalPartitionSum, show Z = ∑ M,
      interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M from tsum_fintype _]
    apply Finset.sum_congr rfl
    intro M _
    have hpos (i : Fin 3) : 0 ≤ coefficientRgLiquidEdgeWeight w i := by
      unfold coefficientRgLiquidEdgeWeight
      split_ifs <;> first | exact w.a_pos.le | exact w.b_pos.le | exact w.c_pos.le
    simp only [coefficientRgCanonicalWeight, interactingWitnessCanonicalWeight,
      ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_ofReal
        (F.torusWeight_positive β hβ ξ hξ T hT M).le, ENNReal.toReal_ofReal (hpos _)]
    rfl
  have hwu : coefficientRgLogLiquidCoordinates w ∈ image := ⟨w, hw, rfl⟩
  have hP : P (coefficientRgLogLiquidCoordinates w) = p w - Real.log w.a := by
    dsimp only [P]
    rw [dite_eq_left hwu, coefficientRgLogLiquidCoordinates_injective hwu.choose_spec.2]
  obtain ⟨hl, hu⟩ := hn T hT hsize w hw
  have hZpos : 0 < Z := (mul_pos hc (Real.exp_pos _)).trans_le hl
  rw [hP, coefficientRgCanonicalLogPartitionAGauge, hZ, mul_sub, Real.exp_sub,
    Real.exp_sub, Real.exp_log hZpos, ← mul_div_assoc, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hl (Real.exp_pos _).le,
    div_le_div_of_nonneg_right hu (Real.exp_pos _).le⟩

private theorem hmsosCanonicalPressure_tendsto
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {β : ℝ}
    (hβ : β ∈ ((FH K hK).slice β).betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ ((FH K hK).slice β).parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {NP : ℕ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) {P : ℝ × ℝ → ℝ}
    (hn : HmsosCanonicalNormalizationAt (hK := hK) hβ hξ W NP c C P)
    (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ ((FH K hK).slice β).tori)
    (hscale : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop)
    {u : ℝ × ℝ} (hu : u ∈ coefficientRgLogLiquidCoordinates '' W.weights) :
    Tendsto (fun k => hmsosFiniteCanonicalPressure
      (((FH K hK).slice β).torusCoefficient β ξ (T k) (hT k)) u) atTop (𝓝 (P u)) := by
  obtain ⟨w, hw, rfl⟩ := hu
  let u := coefficientRgLogLiquidCoordinates w
  let V (k : ℕ+) := coefficientRgCanonicalVolume (T k)
  let q (k : ℕ+) := coefficientRgCanonicalLogPartitionAGauge ((FH K hK).slice β)
    hβ hξ (T k) (hT k) w
  have ht : Tendsto V atTop atTop :=
    tendsto_atTop_mono (fun k => (hmsosCanonicalTorusProperties (hT k)).1)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hscale)
  have hv (k : ℕ+) : 0 < V k := lt_of_lt_of_le (by positivity)
    (hmsosCanonicalTorusProperties (hT k)).1
  have hn' : ∀ᶠ k in atTop, |q k - V k * P u| ≤ 1 + |Real.log c| + |Real.log C| := by
    filter_upwards [hscale.eventually_ge_atTop NP] with k hk
    exact abs_sub_le_of_exp_comparison hc hC (hn (T k) (hT k) hk w hw).1
      (hn (T k) (hT k) hk w hw).2
  have herr : Tendsto (fun k => (q k - V k * P u) / V k) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (hn'.mono fun _ hk => (abs_le.mp hk).1)
      (hn'.mono fun _ hk => (abs_le.mp hk).2) ht
  have he := herr.const_add (P u)
  rw [add_zero] at he
  apply he.congr
  intro k
  rw [hmsosFiniteCanonicalPressure_eq_actual _ hβ hξ (T k) (hT k) w
    (hmsosCanonicalTorusProperties (hT k)).2]
  change P u + (q k - V k * P u) / V k = q k / V k
  rw [sub_div, mul_comm (V k) (P u), mul_div_cancel_right₀ _ (hv k).ne']
  ring

/-- The bulk pressure on the liquid weight image is determined by the
actual finite-volume pressures (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). In particular, two
normalization bounds may use different cutoffs and comparison constants
and still give the same pressure. -/
theorem hmsosCanonicalPressure_eqOn_of_normalization
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {β : ℝ}
    (hβ : β ∈ ((FH K hK).slice β).betaRange)
    {θ₁ θ₂ : ℝ} (hθ : (θ₁, θ₂) ∈ K)
    {W : CoefficientRgCompactLiquidWeightSet} {NP NQ : ℕ} {c C d D : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hd : 0 < d) (hD : 0 < D) {P Q : ℝ × ℝ → ℝ}
    (hP : HmsosCanonicalNormalizationAt (hK := hK) hβ
      (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) W NP c C P)
    (hQ : HmsosCanonicalNormalizationAt (hK := hK) hβ
      (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) W NQ d D Q) :
    EqOn P Q (coefficientRgLogLiquidCoordinates '' W.weights) := by
  obtain ⟨_, _, T, hT', hscale⟩ := (hmsosCoefficientRgFamily_cofinal_of_mem K hK hθ).exists
  have hT : ∀ k, T k ∈ ((FH K hK).slice β).tori := hT'
  let hξ := coefficientRgSlopeMemSlice (rangeH K hK) hθ β
  intro u hu
  exact tendsto_nhds_unique
    (hmsosCanonicalPressure_tendsto hβ hξ hc hC hP T hT hscale hu)
    (hmsosCanonicalPressure_tendsto hβ hξ hd hD hQ T hT hscale hu)

/-- Compact-chart convexity follows from the two-sided normalization
and finite-volume convexity along the admitted cofinal HMSOS tori
(the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem hmsosCanonicalPressure_convex_of_normalization
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {β : ℝ}
    (hβ : β ∈ ((FH K hK).slice β).betaRange)
    {θ₁ θ₂ : ℝ} (hθ : (θ₁, θ₂) ∈ K)
    {W : CoefficientRgCompactLiquidWeightSet} {NP : ℕ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) {P : ℝ × ℝ → ℝ}
    (hn : HmsosCanonicalNormalizationAt (hK := hK) hβ
      (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) W NP c C P)
    {U : Set (ℝ × ℝ)} (hU : Convex ℝ U)
    (hsub : U ⊆ coefficientRgLogLiquidCoordinates '' W.weights) :
    ConvexOn ℝ U P := by
  obtain ⟨β', _, T, hT', hscale⟩ := (hmsosCoefficientRgFamily_cofinal_of_mem K hK hθ).exists
  let F := (FH K hK).slice β
  let hξ := coefficientRgSlopeMemSlice (rangeH K hK) hθ β
  have hT : ∀ k, T k ∈ F.tori := hT'
  let f (k : ℕ+) := hmsosFiniteCanonicalPressure (F.torusCoefficient β (θ₁, θ₂) (T k) (hT k))
  have hlim (u : ℝ × ℝ) (hu : u ∈ U) :
      Tendsto (fun k => f k u) atTop (𝓝 (P u)) :=
    hmsosCanonicalPressure_tendsto hβ hξ hc hC hn T hT hscale (hsub hu)
  refine ⟨hU, ?_⟩
  intro u hu v hv a b ha hb hab
  apply le_of_tendsto_of_tendsto' (hlim _ (hU hu hv ha hb hab))
    (((hlim u hu).const_mul a).add ((hlim v hv).const_mul b))
  intro k
  have hmem := hmsosCanonicalTorusProperties (hT k)
  have hvol : 0 < coefficientRgCanonicalVolume (T k) := lt_of_lt_of_le (by positivity) hmem.1
  exact (hmsosFiniteCanonicalPressure_convex _
    (F.torusWeight_positive β hβ _ hξ (T k) (hT k)) hmem.2 hvol).2
      (mem_univ u) (mem_univ v) ha hb hab

private theorem pressureDeriv_eq_coordinates (D : (ℝ × ℝ) →L[ℝ] ℝ) :
    D = D (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      D (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hx, map_add, map_smul, map_smul]
  simp [mul_comm]

private theorem pressureDeriv_dist_le (D E : (ℝ × ℝ) →L[ℝ] ℝ) :
    dist D E ≤ dist (D (1, 0)) (E (1, 0)) + dist (D (0, 1)) (E (0, 1)) := by
  rw [dist_eq_norm, pressureDeriv_eq_coordinates (D - E)]
  apply (norm_add_le _ _).trans
  simp [norm_smul, Real.dist_eq]

private theorem hmsosCanonicalPressure_regular_of_uniformOneEdgeLimits
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {β : ℝ}
    (hβ : β ∈ ((FH K hK).slice β).betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ ((FH K hK).slice β).parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {NP : ℕ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) {P : ℝ × ℝ → ℝ}
    (hn : HmsosCanonicalNormalizationAt (hK := hK) hβ hξ W NP c C P)
    (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ ((FH K hK).slice β).tori)
    (hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)))
    (hscale : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop)
    (ν : W.weights → StationaryErgodicLozengeLaw)
    (hlim : ∀ i : Fin 3, i = 1 ∨ i = 0 →
      TendstoUniformly (fun k (w : W.weights) =>
        coefficientRgCanonicalCylinderMass
          (coefficientRgCanonicalLaw ((FH K hK).slice β) hβ hξ (T k) (hT k) w.val (hne k))
          {blackVertex (0, 0)} (fun _ => i))
        (fun w => lozengeOrientationDensity (ν w) i) atTop) :
    let S := interior (coefficientRgLogLiquidCoordinates '' W.weights)
    ∀ (w : ∀ u : ℝ × ℝ, u ∈ S → W.weights),
      (∀ u hu, coefficientRgLogLiquidCoordinates (w u hu).val = u) →
      ContDiffOn ℝ 1 P S ∧ ∀ u hu,
        fderiv ℝ P u (1, 0) = lozengeOrientationDensity (ν (w u hu)) 1 ∧
        fderiv ℝ P u (0, 1) = lozengeOrientationDensity (ν (w u hu)) 0 := by
  classical
  intro S w hw
  let F := (FH K hK).slice β
  let A (k : ℕ+) := F.torusCoefficient β ξ (T k) (hT k)
  let Dk (k : ℕ+) := hmsosFiniteCanonicalPressureDeriv (A k)
  let D (u : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
    if hu : u ∈ S then lozengeOrientationDensity (ν (w u hu)) 1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      lozengeOrientationDensity (ν (w u hu)) 0 • ContinuousLinearMap.snd ℝ ℝ ℝ else 0
  have hD₁ (u : ℝ × ℝ) (hu : u ∈ S) : D u (1, 0) = lozengeOrientationDensity (ν (w u hu)) 1 := by
    simp [D, hu]
  have hD₂ (u : ℝ × ℝ) (hu : u ∈ S) : D u (0, 1) = lozengeOrientationDensity (ν (w u hu)) 0 := by
    simp [D, hu]
  have hpos (k : ℕ+) (M : RGTorusPerfectEdgeMatching (T k)) :
      0 < rgTorusPatternCompletion (A k) M.1 :=
    F.torusWeight_positive β hβ ξ hξ (T k) (hT k) M
  have hV (k : ℕ+) : 0 < coefficientRgCanonicalVolume (T k) :=
    lt_of_lt_of_le (by positivity) (hmsosCanonicalTorusProperties (hT k)).1
  have hr (i : Fin 3) (hi : i = 1 ∨ i = 0) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, ∀ u (hu : u ∈ S),
        dist (Dk k u (if i = 1 then (1, 0) else (0, 1))) (lozengeOrientationDensity (ν (w u hu)) i)
          < ε := by
    filter_upwards [Metric.tendstoUniformly_iff.mp (hlim i hi) ε hε] with k hk
    intro u hu
    have he := hmsosFiniteCanonicalPressureDeriv_eq_cylinder F hβ hξ (T k) (hT k)
      (w u hu).val (hne k) (hV k) hi
    rw [hw u hu] at he
    change Dk k u _ = _ at he
    rw [he, dist_comm]
    exact hk (w u hu)
  have huniform : TendstoUniformlyOn Dk D atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hr 1 (Or.inl rfl) (ε / 2) (half_pos hε),
      hr 0 (Or.inr rfl) (ε / 2) (half_pos hε)] with k h₁ h₂ u hu
    have h₁' := h₁ u hu
    have h₂' := h₂ u hu
    rw [ite_eq_left (show (1 : Fin 3) = 1 from rfl)] at h₁'
    rw [ite_eq_right (by decide : (0 : Fin 3) ≠ 1)] at h₂'
    rw [dist_comm]
    apply (pressureDeriv_dist_le _ _).trans_lt
    rw [hD₁ u hu, hD₂ u hu]
    linarith
  have hD : ContinuousOn D S := huniform.continuousOn <| (Eventually.of_forall fun k =>
    (hmsosFiniteCanonicalPressureDeriv_continuous (A k) (hpos k) (hne k)).continuousOn).frequently
  have hopen : IsOpen S := isOpen_interior
  have hP (u : ℝ × ℝ) (hu : u ∈ S) : HasFDerivAt P (D u) u := by
    apply hasFDerivAt_of_tendstoUniformlyOn hopen huniform
      (f := fun k => hmsosFiniteCanonicalPressure (A k)) _ _ hu
    · exact fun k v _ => hmsosFiniteCanonicalPressure_hasFDerivAt (A k) (hpos k) (hne k) v
    · exact fun v hv => hmsosCanonicalPressure_tendsto hβ hξ hc hC hn T hT hscale (interior_subset hv)
  refine ⟨?_, fun u hu => ?_⟩
  · have hwithin : EqOn (fderivWithin ℝ P S) D S := fun u hu =>
      (hP u hu).hasFDerivWithinAt.fderivWithin (hopen.uniqueDiffOn u hu)
    exact (contDiffOn_succ_iff_fderivWithin (n := 0) hopen.uniqueDiffOn).mpr
      ⟨fun u hu => (hP u hu).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.mpr (hD.congr hwithin)⟩
  · rw [(hP u hu).fderiv]
    exact ⟨hD₁ u hu, hD₂ u hu⟩

/-- The compact-uniform canonical local limit supplies the weaker law
input used by pressure, with the rates needed only for two singleton
edge windows (§5.5.2 [`sec:finite-volume-sources`]; the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
private theorem hmsosCanonicalPressureLawInput_of_canonicalLocalLimit
    (localLimit : HmsosCanonicalLocalLimitLawLeaf) : HmsosCanonicalPressureLawInput := by
  classical
  intro K hK hKne W
  obtain ⟨κ, hκ, rE, CE, _, _, βD, hβD, hd⟩ :=
    coefficientRgCanonicalCylinderComparison_of_uniformLocalLimit (localLimit K hK hKne) W
  refine ⟨βD, hβD, fun β hβle hβ θ₁ θ₂ hθ => ?_⟩
  dsimp only
  let F := (FH K hK).slice β
  obtain ⟨Ncan, hlocal⟩ := hd β hβle hβ
  have hlaw (w : W.weights) := hlocal (θ₁, θ₂) (rangeH K hK hθ) w.val w.property
  let ν (w : W.weights) := (hlaw w).choose
  obtain ⟨_, _, T, hT', hscale⟩ := (hmsosCoefficientRgFamily_cofinal_of_mem K hK hθ).exists
  have hT : ∀ k, T k ∈ F.tori := hT'
  have hne (k : ℕ+) : Nonempty (RGTorusPerfectEdgeMatching (T k)) :=
    (hmsosCanonicalTorusProperties (hT k)).2
  refine ⟨T, hT, hne, hscale, ν, fun w => (hlaw w).choose_spec.2.1, ?_⟩
  have hi (k : ℕ+) (v : QuotientHexVertex (rgPeriodLattice (T k).basis)) :
      Function.Injective (quotientNeighbor (rgPeriodLattice (T k).basis) v) := by
    have hm : T k ∈ hmsosRgTori (expandedSlopes K hK) := hT k
    let p := hmsosRgShapePeriods (T k) hm
    have hh := quotientNeighbor_injective_positive p.1 p.2.1 p.2.2
    rw [← hmsosRgShapePeriods_lattice (T k) hm] at hh
    exact hh v
  intro i _
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let B : Finset HexVertex := {blackVertex (0, 0)}
  let η : B → Fin 3 := fun _ => i
  let E := coefficientRgCylinderSourceEdges B η
  have hscale' : Tendsto (fun k => ((T k).scale : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hscale
  let err (k : ℕ+) := (2 : ℝ) ^ E.card * (CE E * Real.rpow ((T k).scale : ℝ) (-κ)) /
    (Real.exp (rE E / 2) - 1) ^ E.card
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, Real.rpow_eq_pow, Function.comp_apply, mul_zero, zero_div] using
      ((((tendsto_rpow_neg_atTop hκ).comp hscale').const_mul (CE E)).const_mul
        ((2 : ℝ) ^ E.card)).div_const ((Real.exp (rE E / 2) - 1) ^ E.card)
  filter_upwards [herr.eventually_lt_const hε, hscale.eventually_ge_atTop (Ncan E)] with k hk hsize w
  have hb := (hlaw w).choose_spec.2.2.canonical T hT hscale hi hne B η k hsize
  have hB : {M : PlaneHoneycombMatching | ∀ v : B, M.val v.val = η v} =
      {M | M.val (blackVertex (0, 0)) = i} := by
    ext M
    simp [B, η, Subtype.forall]
  rw [hB] at hb
  rw [dist_comm, Real.dist_eq, lozengeOrientationDensity]
  exact hb.trans_lt hk

/-- Assemble exactly the HMSOS pressure leaf from the normalization
and the interacting canonical local limit.

`lem:pressure-equal-density#pressure-gradient-affine`
(Lemma 5.43 [`lem:pressure-equal-density`]), pressure projection. The compact set and positive
constants precede temperature, the normalization cutoff precedes slope
and chart, and the actual gauged log partition is used at every size. -/
theorem hmsosCanonicalPressureLeaf_of_inputs
    (inputs : HmsosCanonicalPressureInputs) : HmsosCanonicalPressureLeaf := by
  classical
  intro K hK W
  by_cases hKne : K.Nonempty
  swap
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ => ⟨0, ?_⟩⟩
    intro θ₁ θ₂ hθ
    exact (hKne ⟨(θ₁, θ₂), hθ⟩).elim
  obtain ⟨D, Δ, c, C, hc, hC, hbound⟩ :=
    inputs.normalization K hK _ (canonicalNormalizationWeight_compact W)
  obtain ⟨βN, hn⟩ := eventually_atTop.mp hbound
  obtain ⟨βD, hβD, hd⟩ := hmsosCanonicalPressureLawInput_of_canonicalLocalLimit inputs.law K hK hKne W
  let B := 1 + |Real.log c| + |Real.log C|
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, max βN βD, hB, hβD.trans_le (le_max_right _ _), ?_⟩
  intro β hβ₀ hβ
  obtain ⟨NP, hNP⟩ := hn β ((le_max_left _ _).trans hβ₀) hβ
  refine ⟨NP, ?_⟩
  intro θ₁ θ₂ hθ
  obtain ⟨T, hT, hne, hscale, ν, hlaw, hlim⟩ := hd β ((le_max_right _ _).trans hβ₀) hβ θ₁ θ₂ hθ
  intro U _ hconv hU
  let F := (FH K hK).slice β
  let hξ := coefficientRgSlopeMemSlice (rangeH K hK) hθ β
  let p (w : LiquidHoneycombWeights) := hmsosCanonicalBulkExponent (D β (θ₁, θ₂) w) (Δ β (θ₁, θ₂) w)
  obtain ⟨P, hP⟩ := hmsosCanonicalNormalizationAt_of_source_bound hβ hξ hc p
    (fun T hT hsize w hw => by
      rw [coefficientRgCanonicalVolume_eq_periodDet]
      exact hNP (θ₁, θ₂) (rangeH K hK hθ) T hT hsize (canonicalNormalizationWeight w) ⟨w, hw, rfl⟩)
  let S := interior (coefficientRgLogLiquidCoordinates '' W.weights)
  have hmem (u : ℝ × ℝ) (hu : u ∈ S) := interior_subset hu
  let w (u : ℝ × ℝ) (hu : u ∈ S) : W.weights := ⟨(hmem u hu).choose, (hmem u hu).choose_spec.1⟩
  have hw (u : ℝ × ℝ) (hu : u ∈ S) :
      coefficientRgLogLiquidCoordinates (w u hu).val = u := (hmem u hu).choose_spec.2
  obtain ⟨hregular, hgradient⟩ := hmsosCanonicalPressure_regular_of_uniformOneEdgeLimits
    hβ hξ hc hC hP T hT hne hscale ν hlim w hw
  refine ⟨{
    weights := fun u hu => (w u (hU hu)).val
    weights_coordinates := fun u hu => hw u (hU hu)
    law := fun u hu => ν (w u (hU hu))
    pressure := P
    pressure_convex := hmsosCanonicalPressure_convex_of_normalization hβ hθ hc hC hP hconv
      (hU.trans interior_subset)
    pressure_contDiff := hregular.mono hU
    partitionLog := fun T hT u hu => coefficientRgCanonicalLogPartitionAGauge F hβ hξ T hT (w u (hU hu)).val
    pressure_error_constant := B
    pressure_error_constant_nonneg := hB.le
    pressure_asymptotic := ?_
    partitionLog_eq_actual := fun _ _ _ _ => rfl
    gradient_density := fun u hu => hgradient u (hU hu)
    canonical_limit := fun u hu => hlaw (w u (hU hu))
  }, le_rfl⟩
  intro T hT u hu hsize
  obtain ⟨hl, hh⟩ := hP T hT hsize (w u (hU hu)).val (w u (hU hu)).property
  rw [hw u (hU hu)] at hl hh
  exact abs_sub_le_of_exp_comparison hc hC hl hh

/-- The fixed-sector reduction already requires the canonical local-limit
law. Its pressure input therefore reduces to the single zero-source
normalization bound (the proof of Lemma 5.43 [`lem:pressure-equal-density`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem hmsosFixedSectorLeaf_of_normalization_and_sectorLeaves
    (hn : HmsosCanonicalNormalizationBound) (hl : HmsosCanonicalLocalLimitLawLeaf)
    (hs : HmsosTunedSectorPairLeaf) :
    HmsosFixedSectorLeaf :=
  hmsosFixedSectorLeaf_of_sectorLeaves
    ⟨hl, hs, hmsosCanonicalPressureLeaf_of_inputs ⟨hn, hl⟩⟩

end TiltedIsing.Impl.Transfer

end
