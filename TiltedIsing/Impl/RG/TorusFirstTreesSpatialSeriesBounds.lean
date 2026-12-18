-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesChartSeries
public import TiltedIsing.Impl.RG.TorusFirstTreesMarkedProfile
import TiltedIsing.Impl.RG.TorusFirstTreesCenteredAssembly
import Mathlib.Tactic

/-! # Uniform bounds on the actual spatial cumulants on the torus -/

public section
open Classical Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

open Lozenge Dimers Grassmann

private theorem natCard_quotientHexVertex (T : RGTorusShape) :
    Nat.card (QuotientHexVertex (rgPeriodLattice T.basis)) =
      2 * Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) := by
  change Nat.card ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool) = _
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

private theorem div_le_two_mul_of_half_le {den : ℝ≥0∞}
    (h : ENNReal.ofReal (1/2) ≤ den) (a : ℝ≥0∞) : a / den ≤ 2*a := by
  refine (ENNReal.div_le_div_left h a).trans_eq ?_
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 1/2)]
  norm_num [mul_comm]

/-- Actual thin and fat node activities on the same cutoff and at the same
source radius used for the connected bounds (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
@[expose] def TorusFirstTreesSpatialChartRates
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (q c ρ Cg u Kt Kf : ℝ) (c₀ : ℝ := D.c₀) : Prop :=
  let w := cut.cutoff.weights
  let Γm := torusFirstStepModePeriodLattice T
  let τ := (torusFirstStepOrientationCharacter y)⁻¹
  ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
  ∃ W B, TorusFirstStepCorrectGramRepresentation cut.cutoff Γm τ Cg u W B ∧
  ∃ fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
    (∀ P, ((fatChart P).patchMatrix w y).det ≠ 0) ∧
    let src (P : RGTorusPattern T) := rgTorusPatternSourceMultiplier P (fun _ => (ρ : ℂ))
    let thin P := ENNReal.ofReal ((TorusFirstTreesInputChart.ordinary P).activity
      cut y q (c * Real.exp q) (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P * src P) W B)
    let fat P := ENNReal.ofReal ((fatChart P).activity
      cut y q (c * Real.exp q) (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P * src P) W B)
    let v := ENNReal.ofReal (freeDimerPressure w / 16)
    ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' P, if root ∈ rgTorusPatternSupport P then
        thin P * TiltedIsing.Impl.rootedTreeExpWeight v (rgTorusPatternSupport P) else 0) ≤
        ENNReal.ofReal (Kt * Real.exp (-c₀ * Real.rpow β (2/5))) ∧
      (∑' P, if root ∈ rgTorusPatternSupport P then
        fat P * TiltedIsing.Impl.rootedTreeExpWeight v (rgTorusPatternSupport P) else 0) ≤
        ENNReal.ofReal (Kf * Real.exp (-(3*freeDimerPressure w/32)*D.fatSize β))

/-- The actual connected coefficient series admits a fixed spatial exponent
and source radius. Thin and fat charts contribute their separate exponentially
small rates. The constant coefficient uses one quotient cell charge and one
charge per source edge (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_actualSpatialSeriesBounds_indexed_radius_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) (dcap : ℝ) (hdcap : 0 < dcap) :
    ∃ (cut : TorusFirstStepCutoff) (a η ρ₀ K b q Cg u Kt Kf : ℝ) (M : ℝ≥0∞),
      cut.cutoff.weights = w ∧ cut.profile = firstParametersProfile ∧ 0 < a ∧ 0 < η ∧ 0 < ρ₀ ∧ 0 < K ∧ 0 < b ∧
      0 < q ∧ 0 < Cg ∧ 0 < u ∧ 0 < Kt ∧ 0 < Kf ∧ 0 < M ∧ M ≠ ⊤ ∧
      6 * cut.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧ cut.cutoff.d.1 ≤ dcap ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
        TorusFirstTreesSpatialChartRates D β hβ ξ hξ hT cut y q c ρ Cg u Kt Kf family.c₀ ∧
        ∀ (F : Finset (RGTorusEdgeOrbit T)) (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
        let base := torusFirstTreesInputBaseScalar (F := F) D β ξ hT cut.cutoff.weights y
        let δ := ENNReal.ofReal (K * Real.exp (-b * Real.rpow β (2/5)))
        let N := Nat.card (HexCoord ⧸ rgPeriodLattice T.basis)
        (∀ root, torusFirstTreesActualMarkedTaylorMass cut y c a ρ out base root ≤
          M * (δ + ENNReal.ofReal ρ) ∧
          torusFirstTreesActualMarkedTaylorMass cut y c a ρ out base root ≠ ⊤) ∧
        (torusFirstTreesActualConstantTaylorMass cut y c ρ out base ≤
          M * (δ * N + ENNReal.ofReal ρ * F.card)) ∧
        ∀ root, torusFirstTreesFullFootprintRootedMass cut y c (2*a) η ρ out base root ≤
          M * (δ + ENNReal.ofReal ρ) := by
  obtain ⟨cut, a₀, ρ₁, u, Cg, L, Kt, Kf, hw, hprofile, ha₀, _, hρ₁, hL, hu, hCg, hKt, hKf, hsep, hcap, hcharts⟩ :=
    torusFirstTrees_chartRootedBudgets_indexed_radius_of_externalInputs family hparity hexistence w c hc
      dcap hdcap
  obtain ⟨af, haf, hfast⟩ := firstIntegrationFastKernel_weightedSummable cut.cutoff cut.insideFourierBoundary
  let p := freeDimerPressure w
  have hp : 0 < p := (fatPatternPositivePressure w).2
  let v := p/32
  have hv : 0 < v := by dsimp [v]; positivity
  let s := min (a₀/4) (min (af/2) (p/384))
  have hs : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let ε := a₀/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hq : 2*s + ε ≤ a₀ := by
    have := min_le_left (a₀/4) (min (af/2) (p/384))
    dsimp [s, ε]
    linarith
  have hsf : 2*s ≤ af := by
    have : s ≤ af/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  let η := p / 64
  have hη : 0 < η := by dsimp [η]; positivity
  have hsv : v + 6*s + η ≤ p/16 := by
    have : s ≤ p/384 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [v, η]
    linarith
  obtain ⟨H, hH, hprof⟩ := torusFirstTrees_pinProfile_uniform_row ε hε
  have hsfast : Summable (fun x : HexCoord => firstIntegrationSpatialWeight (2*s) x *
      ‖firstIntegrationFastKernel cut.cutoff x‖) := by
    apply hfast.of_nonneg_of_le
    · intro x
      exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    · intro x
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold firstIntegrationSpatialWeight
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hsf (Real.sqrt_nonneg _)
  let g := firstStepPlanarWeightedNorm (2*s) (firstIntegrationFastKernel cut.cutoff)
  have hg : 0 ≤ g := tsum_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let G := 24 * Real.exp (2*s * Real.sqrt 2) * g + 1
  have hG : 0 < G := by dsimp [G]; positivity
  let e := 2 * (Real.exp (2*η) * (L^2 * Real.exp (12*s))) * Real.exp (2*v)
  have he : 0 < e := by
    have : 0 < L := zero_lt_one.trans_le hL
    dsimp [e]
    positivity
  let ρ₀ := min (min ρ₁ 1) (v / (48*G*e))
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min hρ₁ zero_lt_one) (by positivity)
  let K := Kt + Kf
  have hK : 0 < K := add_pos hKt hKf
  let b := min family.c₀ ((3*p/32)*family.c₀)
  have hb : 0 < b := lt_min family.c₀_pos (mul_pos (by positivity : 0 < 3*p/32) family.c₀_pos)
  let A := 2 * (1+2*H) * (1+3*ENNReal.ofReal e)
  let M := A + 4 + 4*ENNReal.ofReal e
  have hA : A ≠ ⊤ := by
    dsimp [A]
    finiteness
  have hM : M ≠ ⊤ := by
    dsimp [M]
    finiteness
  have hMpos : 0 < M := by
    exact (by norm_num : (0:ℝ≥0∞) < 4).trans_le
      (le_add_right (self_le_add_left (a := (4:ℝ≥0∞)) A))
  have hdecay : Tendsto (fun β : ℝ => K * Real.exp (-b * Real.rpow β (2/5))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/5)).const_mul_atTop hb)).const_mul K
    change Tendsto (fun β => K * Real.exp (-(b * Real.rpow β (2/5)))) atTop (𝓝 (K*0)) at h
    simpa only [mul_zero, neg_mul] using h
  have htiny := (tendsto_order.mp hdecay).2 _ (show 0 < v/(16*G) by positivity)
  refine ⟨cut, s/2, η, ρ₀, K, b, 2*s+ε, Cg, u, Kt, Kf, M, hw, hprofile, by positivity, hη, hρ₀, hK, hb,
    by positivity, hCg, hu, hKt, hKf, hMpos, hM, hsep, hcap, ?_⟩
  filter_upwards [hcharts, htiny, eventually_ge_atTop (1:ℝ)] with β hcharts htiny hβ₁
  intro D hβ
  obtain ⟨N₀, hN₀⟩ := hcharts hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ T hT hN y hy0 hy1 hy2 ρ hρ hρmax
  let Γ := rgPeriodLattice T.basis
  let V := QuotientHexVertex Γ
  letI : Finite V := T.quotient_finite
  letI : Fintype V := Fintype.ofFinite _
  let δr := K * Real.exp (-b * Real.rpow β (2/5))
  have hδr : 0 ≤ δr := by dsimp [δr]; positivity
  have hρA : ρ ≤ ρ₁ := hρmax.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρone : ρ ≤ 1 := hρmax.trans ((min_le_left _ _).trans (min_le_right _ _))
  let sat (_ : RGTorusEdgeOrbit T) := (ρ : ℂ)
  obtain ⟨C, hC⟩ := hN₀ ξ hξ
  obtain ⟨W, B, hgram, fatChart, hdet, hbudget⟩ := hC T hT hN y hy0 hy1 hy2 sat
    (fun _ => by simpa [sat, Complex.norm_real, abs_of_nonneg hρ] using hρA)
  obtain ⟨ho, hrates⟩ := hbudget (2*s + ε) (by positivity) hq
  refine ⟨⟨C, W, B, hgram, fatChart, ?_, ?_⟩, ?_⟩
  · simpa only [hw] using hdet
  · dsimp only
    intro x
    simpa only [hw] using hrates x
  intro F d out base δ N
  let f := Real.exp (2*η) * (L^2 * Real.exp (12*s))
  have hf : 0 ≤ f := by dsimp [f]; positivity
  let E := (ENNReal.ofReal (Real.exp (2*η)) * ENNReal.ofReal (L^2 * Real.exp (12*s))) *
    ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v))
  have hE : E = ENNReal.ofReal (e*ρ) := by
    dsimp only [E]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    change ENNReal.ofReal f * ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v)) = _
    rw [← ENNReal.ofReal_mul hf, ← ENNReal.ofReal_mul (by positivity : 0 ≤ f * (2*ρ))]
    congr 1
    dsimp [e, f]
    ring
  let den := 1 - 4 * (ENNReal.ofReal G * (δ + 3*E) / ENNReal.ofReal v)
  have hsub : 4 * (G * (δr + 3*(e*ρ)) / v) ≤ 1/2 := by
    have hd : δr * (16*G) ≤ v := (le_div_iff₀ (by positivity)).mp htiny.le
    have hr : ρ * (48*G*e) ≤ v :=
      (le_div_iff₀ (by positivity)).mp (hρmax.trans (min_le_right _ _))
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hv).2
    calc
      _ = (δr * (16*G) + ρ * (48*G*e))/4 := by ring
      _ ≤ _ := by linarith
  have hden : ENNReal.ofReal (1/2) ≤ den := by
    have hid : ENNReal.ofReal (4 * (G * (δr + 3*(e*ρ)) / v)) =
        4 * (ENNReal.ofReal G * (δ + 3*E) / ENNReal.ofReal v) := by
      rw [hE, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
        ENNReal.ofReal_div_of_pos hv, ENNReal.ofReal_mul hG.le,
        ENNReal.ofReal_add hδr (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
      norm_num [δ, δr]
    dsimp only [den]
    rw [← hid, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hrootfinite : (δ+3*E)/den ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (div_le_two_mul_of_half_le hden _) (lt_top_iff_ne_top.mpr ?_)
    rw [hE]
    dsimp only [δ]
    finiteness
  have hrow (x : V) : (∑' z, 2 * torusFirstTreesStencilEdge Γ (2*s)
      (torusFirstStepActualFastPhysicalValue cut.cutoff y) x z) ≤ ENNReal.ofReal G := by
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left
      (torusFirstTrees_actualStencilEdge_row_le cut y (2*s) (by positivity) hsfast x) bot_le).trans ?_
    calc
      _ = (2*12 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2*s * Real.sqrt 2)) *
          ENNReal.ofReal g := by
        let m := ENNReal.ofReal (Real.exp (2*s * Real.sqrt 2))
        let n := ENNReal.ofReal g
        change 2 * (12 * m * n) = (2*12) * m * n
        rw [← mul_assoc (2 : ℝ≥0∞) (12*m) n, ← mul_assoc (2 : ℝ≥0∞) 12 m]
      _ ≤ _ := by
        rw [show (2*12 : ℝ≥0∞) = 24 by norm_num, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 24), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by dsimp [G]; linarith)
  have hprofile (x : V) : (∑' z : V, ENNReal.ofReal
      (Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ z.1 x.1))) ≤ H := by
    simpa only [torusFirstTrees_quotientEdgeCost_comm Γ _ x.1] using hprof T x
  have hseries := torusFirstTrees_chartSeries_le_of_rootedRates (F := F) D β hβ ξ hξ hT C cut fatChart
    y hy0 hy1 hy2 s η ε c ρ L v hs.le hη.le hε.le hc hρ hρone hL hv out Cg u (ENNReal.ofReal G) δ H hH
    hrow hprofile hrootfinite (by simpa only [hw] using hdet) W B hgram ho
  have hcombined := hseries (by
    intro x
    obtain ⟨ht, hf⟩ := hrates x
    rw [← hw] at ht hf
    have hsum := add_le_add ht hf
    have hdec := (torusFirstTrees_thinFatRate_le_of_lower D family.c₀ family.c₀_pos
      (family.c₀_bound β hβ) w Kt Kf hKt.le hKf.le hβ hβ₁).2
    refine le_trans ?_ (le_trans hsum ?_)
    · rw [← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro P
      split_ifs with hx
      · rw [add_mul]
        have hexp : TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v+6*s+η))
            (rgTorusPatternSupport P) ≤
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p/16)) (rgTorusPatternSupport P) := by
          rw [firstTreeExpWeight_ofReal _ (by positivity), firstTreeExpWeight_ofReal _ (by positivity)]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hsv (Nat.cast_nonneg _)))
        exact add_le_add (mul_le_mul_of_nonneg_left (by simpa only [hw] using hexp) bot_le)
          (mul_le_mul_of_nonneg_left (by simpa only [hw] using hexp) bot_le)
      · simp
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [hw] using hdec))
  have hE' : E = ENNReal.ofReal e * ENNReal.ofReal ρ := hE.trans (ENNReal.ofReal_mul he.le)
  have hsmall : δ + 3*E ≤ (1+3*ENNReal.ofReal e) * (δ+ENNReal.ofReal ρ) := by
    rw [hE', mul_add, add_mul, add_mul, one_mul, one_mul, ← mul_assoc (3 : ℝ≥0∞)]
    exact add_le_add le_self_add le_add_self
  have hrootBound : (δ + 3*E)/den * (1+2*H) ≤ M * (δ + ENNReal.ofReal ρ) := by
    refine le_trans (mul_le_mul_of_nonneg_right (div_le_two_mul_of_half_le hden _) bot_le) ?_
    calc
      _ ≤ (2 * ((1+3*ENNReal.ofReal e) * (δ+ENNReal.ofReal ρ))) * (1+2*H) := by gcongr
      _ = A * (δ+ENNReal.ofReal ρ) := by dsimp [A]; ac_rfl
      _ ≤ M * (δ+ENNReal.ofReal ρ) := by gcongr; exact (le_self_add.trans le_self_add)
  refine ⟨?_, ?_, ?_⟩
  · intro root
    obtain ⟨hr, hfinite⟩ := hcombined.1 root
    exact ⟨hr.trans hrootBound, hfinite⟩
  · have hcard : Fintype.card V = 2 * N := (Nat.card_eq_fintype_card (α := V)).symm.trans
      (natCard_quotientHexVertex T)
    refine hcombined.2.1.trans ((div_le_two_mul_of_half_le hden _).trans ?_)
    change 2 * ((Fintype.card V : ℝ≥0∞) * δ + (F.card : ℝ≥0∞) * (2*E)) ≤ _
    rw [hcard, hE']
    push_cast
    have h4 : (4:ℝ≥0∞) ≤ M := le_add_right le_add_self
    have h4e : 4 * ENNReal.ofReal e ≤ M := le_add_self
    calc
      _ = 4 * (δ*N) + (4*ENNReal.ofReal e) * (ENNReal.ofReal ρ * F.card) := by ring
      _ ≤ _ := by rw [mul_add]; gcongr
  · intro root
    rw [show 2*(s/2) = s by ring]
    exact (hcombined.2.2 root).trans ((mul_le_mul_of_nonneg_left le_add_self bot_le).trans hrootBound)

/-- The spatial series bounds with the cutoff radius left free (the
radius-capped form with cap `1`, its cap conjunct dropped). -/
theorem torusFirstTrees_actualSpatialSeriesBounds_indexed_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (cut : TorusFirstStepCutoff) (a η ρ₀ K b q Cg u Kt Kf : ℝ) (M : ℝ≥0∞),
      cut.cutoff.weights = w ∧ cut.profile = firstParametersProfile ∧ 0 < a ∧ 0 < η ∧ 0 < ρ₀ ∧ 0 < K ∧ 0 < b ∧
      0 < q ∧ 0 < Cg ∧ 0 < u ∧ 0 < Kt ∧ 0 < Kf ∧ 0 < M ∧ M ≠ ⊤ ∧
      6 * cut.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
        TorusFirstTreesSpatialChartRates D β hβ ξ hξ hT cut y q c ρ Cg u Kt Kf family.c₀ ∧
        ∀ (F : Finset (RGTorusEdgeOrbit T)) (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
        let base := torusFirstTreesInputBaseScalar (F := F) D β ξ hT cut.cutoff.weights y
        let δ := ENNReal.ofReal (K * Real.exp (-b * Real.rpow β (2/5)))
        let N := Nat.card (HexCoord ⧸ rgPeriodLattice T.basis)
        (∀ root, torusFirstTreesActualMarkedTaylorMass cut y c a ρ out base root ≤
          M * (δ + ENNReal.ofReal ρ) ∧
          torusFirstTreesActualMarkedTaylorMass cut y c a ρ out base root ≠ ⊤) ∧
        (torusFirstTreesActualConstantTaylorMass cut y c ρ out base ≤
          M * (δ * N + ENNReal.ofReal ρ * F.card)) ∧
        ∀ root, torusFirstTreesFullFootprintRootedMass cut y c (2*a) η ρ out base root ≤
          M * (δ + ENNReal.ofReal ρ) := by
  obtain ⟨cut, a, η, ρ₀, K, b, q, Cg, u, Kt, Kf, M, hw, hprofile, ha, hη, hρ₀, hK, hb, hq, hCg, hu,
    hKt, hKf, hMpos, hM, hsep, _, hh⟩ :=
    torusFirstTrees_actualSpatialSeriesBounds_indexed_radius_of_externalInputs family hparity
      hexistence w c hc 1 one_pos
  exact ⟨cut, a, η, ρ₀, K, b, q, Cg, u, Kt, Kf, M, hw, hprofile, ha, hη, hρ₀, hK, hb, hq, hCg, hu,
    hKt, hKf, hMpos, hM, hsep, hh⟩

/-- Specialize to a constant admissible family. -/
theorem torusFirstTrees_actualSpatialSeriesBounds_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (cut : TorusFirstStepCutoff) (a η ρ₀ K b q Cg u Kt Kf : ℝ) (M : ℝ≥0∞),
      cut.cutoff.weights = w ∧ cut.profile = firstParametersProfile ∧ 0 < a ∧ 0 < η ∧ 0 < ρ₀ ∧ 0 < K ∧ 0 < b ∧
      0 < q ∧ 0 < Cg ∧ 0 < u ∧ 0 < Kt ∧ 0 < Kf ∧ 0 < M ∧ M ≠ ⊤ ∧
      6 * cut.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
        TorusFirstTreesSpatialChartRates D β hβ ξ hξ hT cut y q c ρ Cg u Kt Kf ∧
        ∀ (F : Finset (RGTorusEdgeOrbit T)) (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
        let base := torusFirstTreesInputBaseScalar (F := F) D β ξ hT cut.cutoff.weights y
        let δ := ENNReal.ofReal (K * Real.exp (-b * Real.rpow β (2/5)))
        let N := Nat.card (HexCoord ⧸ rgPeriodLattice T.basis)
        (∀ root, torusFirstTreesActualMarkedTaylorMass cut y c a ρ out base root ≤
          M * (δ + ENNReal.ofReal ρ) ∧
          torusFirstTreesActualMarkedTaylorMass cut y c a ρ out base root ≠ ⊤) ∧
        (torusFirstTreesActualConstantTaylorMass cut y c ρ out base ≤
          M * (δ * N + ENNReal.ofReal ρ * F.card)) ∧
        ∀ root, torusFirstTreesFullFootprintRootedMass cut y c (2*a) η ρ out base root ≤
          M * (δ + ENNReal.ofReal ρ) :=
  torusFirstTrees_actualSpatialSeriesBounds_indexed_of_externalInputs (TemperatureIndexedFamily.constant D)
    hparity hexistence w c hc

end TiltedIsing.Impl.RG
