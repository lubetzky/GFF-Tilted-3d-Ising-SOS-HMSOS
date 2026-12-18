-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorFiniteSizeStatements
public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureDerivative
import TiltedIsing.Impl.Transfer.WitnessLastModeFieldScale
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic

/-! # Canonical pressure on a general coefficient slice -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Set Topology Transfer

private theorem packetFiveVolume_pos (T : RGTorusShape) :
    0 < coefficientRgCanonicalVolume T := by
  rw [coefficientRgCanonicalVolume_eq_periodDet]
  exact_mod_cast rgPeriodBasisVolume_pos T.basis

private theorem packetFiveVolume_tendsto {T : ℕ+ → RGTorusShape} {H : ℝ} (hH : 0 < H)
    (hshape : ∀ k, rgTorusShapeNorm (T k) ≤ H)
    (hscale : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) :
    Tendsto (fun k => coefficientRgCanonicalVolume (T k)) atTop atTop := by
  have hs : Tendsto (fun k => ((T k).scale : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hscale
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hs.eventually_ge_atTop (b * (H ^ 2 / 2))] with k hk
  have hN : 1 ≤ ((T k).scale : ℝ) := by exact_mod_cast (T k).scale.pos
  have h := witnessLastMode_inverseVolume_le (T k) H (hshape k)
  have he : (rgTorusVolume (T k) : ℝ) = coefficientRgCanonicalVolume (T k) := by
    rw [coefficientRgCanonicalVolume_eq_periodDet]
    rfl
  rw [he, div_le_iff₀ (packetFiveVolume_pos (T k)), mul_comm] at h
  have hsq : ((T k).scale : ℝ) ≤ ((T k).scale : ℝ) ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hN (zero_le_one.trans hN)
  have hmult : b * (H ^ 2 / 2) ≤ coefficientRgCanonicalVolume (T k) * (H ^ 2 / 2) :=
    hk.trans (hsq.trans h)
  exact le_of_mul_le_mul_right hmult (by positivity)

private theorem packetFivePressureDeriv_dist_le (D E : (ℝ × ℝ) →L[ℝ] ℝ) :
    dist D E ≤ dist (D (1, 0)) (E (1, 0)) + dist (D (0, 1)) (E (0, 1)) := by
  have h (A : (ℝ × ℝ) →L[ℝ] ℝ) : A =
      A (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + A (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hx, map_add, map_smul, map_smul]
    simp [mul_comm]
  rw [dist_eq_norm, h (D - E)]
  apply (norm_add_le _ _).trans
  simp [norm_smul, Real.dist_eq]

/-- On any bounded-shape coefficient slice the two-sided native normalization
and the uniform singleton cylinder limits produce the actual pressure chart.
The chart may be restricted to any convex subset of the interior of the
liquid log-weight image (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalPressureChart_of_normalization_and_uniformOneEdgeLimits
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (W : CoefficientRgCompactLiquidWeightSet) {NP : ℕ} {H c C : ℝ}
    (hH : 0 < H) (hc : 0 < c) (hC : 0 < C) (p : W.weights → ℝ)
    (hn : ∀ w : W.weights, HmsosTunedBulkNormalizationAt hb hξ w.val NP c C (p w))
    (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ F.tori)
    (hshape : ∀ k, rgTorusShapeNorm (T k) ≤ H)
    (hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)))
    (hscale : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop)
    (ν : W.weights → StationaryErgodicLozengeLaw)
    (hcanon : ∀ w : W.weights, CoefficientRgCanonicalInfiniteVolumeLaw F hb hξ w.val (ν w))
    (hlim : ∀ i : Fin 3, i = 1 ∨ i = 0 →
      TendstoUniformly (fun k (w : W.weights) => coefficientRgCanonicalCylinderMass
        (coefficientRgCanonicalLaw F hb hξ (T k) (hT k) w.val (hne k))
        {blackVertex (0, 0)} (fun _ => i))
        (fun w => lozengeOrientationDensity (ν w) i) atTop)
    {U : Set (ℝ × ℝ)} (hU : Convex ℝ U)
    (hsub : U ⊆ interior (coefficientRgLogLiquidCoordinates '' W.weights)) :
    ∃ data : CoefficientRgCanonicalPressureTailData F hb hξ U NP,
      (∀ u hu, data.weights u hu ∈ W.weights) ∧
      data.pressure_error_constant ≤ |Real.log c| + |Real.log C| := by
  classical
  let S := interior (coefficientRgLogLiquidCoordinates '' W.weights)
  have hopen : IsOpen S := isOpen_interior
  have hmem (u : ℝ × ℝ) (hu : u ∈ S) := interior_subset hu
  let w (u : ℝ × ℝ) (hu : u ∈ S) : W.weights := ⟨(hmem u hu).choose, (hmem u hu).choose_spec.1⟩
  have hw (u : ℝ × ℝ) (hu : u ∈ S) :
      coefficientRgLogLiquidCoordinates (w u hu).val = u := (hmem u hu).choose_spec.2
  let P (u : ℝ × ℝ) := if hu : u ∈ S then p (w u hu) - Real.log (w u hu).val.a else 0
  let B := |Real.log c| + |Real.log C|
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have herror (L : RGTorusShape) (hL : L ∈ F.tori) (u : ℝ × ℝ) (hu : u ∈ S)
      (hNL : NP ≤ (L.scale : ℕ)) :
      |coefficientRgCanonicalLogPartitionAGauge F hb hξ L hL (w u hu).val -
        coefficientRgCanonicalVolume L * P u| ≤ B := by
    let V := coefficientRgCanonicalVolume L
    let Z := coefficientRgCanonicalPartitionSum F hb hξ L hL (w u hu).val
    obtain ⟨hLeft, hRight⟩ := hn (w u hu) L hL hNL
    change c * Real.exp (V * p (w u hu)) ≤ Z at hLeft
    change Z ≤ C * Real.exp (V * p (w u hu)) at hRight
    have hZ : 0 < Z := (mul_pos hc (Real.exp_pos _)).trans_le hLeft
    rw [← Real.exp_log hc, ← Real.exp_add, ← Real.exp_log hZ, Real.exp_le_exp] at hLeft
    rw [← Real.exp_log hC, ← Real.exp_add, ← Real.exp_log hZ, Real.exp_le_exp] at hRight
    have he : coefficientRgCanonicalLogPartitionAGauge F hb hξ L hL (w u hu).val -
        coefficientRgCanonicalVolume L * P u = Real.log Z - V * p (w u hu) := by
      simp only [coefficientRgCanonicalLogPartitionAGauge, P, dite_eq_left hu]
      change Real.log Z - V * Real.log (w u hu).val.a -
        V * (p (w u hu) - Real.log (w u hu).val.a) = _
      ring
    rw [he]
    exact abs_le.mpr ⟨by dsimp [B]; linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)],
      by dsimp [B]; linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩
  let A (k : ℕ+) := F.torusCoefficient β ξ (T k) (hT k)
  let f (k : ℕ+) := hmsosFiniteCanonicalPressure (A k)
  let V (k : ℕ+) := coefficientRgCanonicalVolume (T k)
  have hf (u : ℝ × ℝ) (hu : u ∈ S) : Tendsto (fun k => f k u) atTop (𝓝 (P u)) := by
    let q (k : ℕ+) := coefficientRgCanonicalLogPartitionAGauge F hb hξ (T k) (hT k) (w u hu).val
    have hq : ∀ᶠ k in atTop, |q k - V k * P u| ≤ B :=
      (hscale.eventually_ge_atTop NP).mono fun k hk => herror (T k) (hT k) u hu hk
    have h := tendsto_bdd_div_atTop_nhds_zero (hq.mono fun _ hk => (abs_le.mp hk).1)
      (hq.mono fun _ hk => (abs_le.mp hk).2) (packetFiveVolume_tendsto hH hshape hscale)
    have he := h.const_add (P u)
    rw [add_zero] at he
    apply he.congr
    intro k
    change P u + (q k - V k * P u) / V k = f k u
    conv_rhs => rw [← hw u hu]
    rw [show f k (coefficientRgLogLiquidCoordinates (w u hu).val) = q k / V k from
      hmsosFiniteCanonicalPressure_eq_actual F hb hξ (T k) (hT k) (w u hu).val (hne k)]
    rw [sub_div, mul_comm (V k) (P u), mul_div_cancel_right₀ _ (packetFiveVolume_pos (T k)).ne']
    ring
  let Dk (k : ℕ+) := hmsosFiniteCanonicalPressureDeriv (A k)
  let D (u : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
    if hu : u ∈ S then lozengeOrientationDensity (ν (w u hu)) 1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      lozengeOrientationDensity (ν (w u hu)) 0 • ContinuousLinearMap.snd ℝ ℝ ℝ else 0
  have hD₁ (u : ℝ × ℝ) (hu : u ∈ S) : D u (1, 0) = lozengeOrientationDensity (ν (w u hu)) 1 := by
    simp [D, hu]
  have hD₂ (u : ℝ × ℝ) (hu : u ∈ S) : D u (0, 1) = lozengeOrientationDensity (ν (w u hu)) 0 := by
    simp [D, hu]
  have hpos (k : ℕ+) (M : RGTorusPerfectEdgeMatching (T k)) : 0 < rgTorusPatternCompletion (A k) M.1 :=
    F.torusWeight_positive β hb ξ hξ (T k) (hT k) M
  have hr (i : Fin 3) (hi : i = 1 ∨ i = 0) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, ∀ u (hu : u ∈ S),
        dist (Dk k u (if i = 1 then (1, 0) else (0, 1))) (lozengeOrientationDensity (ν (w u hu)) i)
          < ε := by
    filter_upwards [Metric.tendstoUniformly_iff.mp (hlim i hi) ε hε] with k hk
    intro u hu
    have he := hmsosFiniteCanonicalPressureDeriv_eq_cylinder F hb hξ (T k) (hT k)
      (w u hu).val (hne k) (packetFiveVolume_pos (T k)) hi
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
    apply (packetFivePressureDeriv_dist_le _ _).trans_lt
    rw [hD₁ u hu, hD₂ u hu]
    linarith
  have hD : ContinuousOn D S := huniform.continuousOn <| (Eventually.of_forall fun k =>
    (hmsosFiniteCanonicalPressureDeriv_continuous (A k) (hpos k) (hne k)).continuousOn).frequently
  have hP (u : ℝ × ℝ) (hu : u ∈ S) : HasFDerivAt P (D u) u := by
    apply hasFDerivAt_of_tendstoUniformlyOn hopen huniform (f := f) _ hf hu
    exact fun k v _ => hmsosFiniteCanonicalPressure_hasFDerivAt (A k) (hpos k) (hne k) v
  have hreg : ContDiffOn ℝ 1 P S := by
    have hwithin : EqOn (fderivWithin ℝ P S) D S := fun u hu =>
      (hP u hu).hasFDerivWithinAt.fderivWithin (hopen.uniqueDiffOn u hu)
    exact (contDiffOn_succ_iff_fderivWithin (n := 0) hopen.uniqueDiffOn).mpr
      ⟨fun u hu => (hP u hu).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.mpr (hD.congr hwithin)⟩
  have hconv : ConvexOn ℝ U P := by
    refine ⟨hU, ?_⟩
    intro u hu v hv a b ha hb hab
    apply le_of_tendsto_of_tendsto' (hf _ (hsub (hU hu hv ha hb hab)))
      (((hf u (hsub hu)).const_mul a).add ((hf v (hsub hv)).const_mul b))
    intro k
    exact (hmsosFiniteCanonicalPressure_convex (A k) (hpos k) (hne k) (packetFiveVolume_pos (T k))).2
      (mem_univ u) (mem_univ v) ha hb hab
  refine ⟨{
    weights := fun u hu => (w u (hsub hu)).val
    weights_coordinates := fun u hu => hw u (hsub hu)
    law := fun u hu => ν (w u (hsub hu))
    pressure := P
    pressure_convex := hconv
    pressure_contDiff := hreg.mono hsub
    partitionLog := fun L hL u hu => coefficientRgCanonicalLogPartitionAGauge F hb hξ L hL (w u (hsub hu)).val
    pressure_error_constant := B
    pressure_error_constant_nonneg := hB
    pressure_asymptotic := fun L hL u hu hN => herror L hL u (hsub hu) hN
    partitionLog_eq_actual := fun _ _ _ _ => rfl
    gradient_density := ?_
    canonical_limit := fun u hu => hcanon (w u (hsub hu))
  }, fun u hu => (w u (hsub hu)).property, le_rfl⟩
  intro u hu
  rw [(hP u (hsub hu)).fderiv]
  exact ⟨hD₁ u (hsub hu), hD₂ u (hsub hu)⟩

end TiltedIsing.Impl.RG
