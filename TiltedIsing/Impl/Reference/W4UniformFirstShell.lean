-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # Chart-uniform first successor neutrality and shell-zero caps

Uniform-in-chart versions of `selectedOrdinaryUVFirstSuccessor_rowsNeutral` (F2),
`selectedOrdinarySeed_normAt_le` and `packet7W4_ordinaryBulkZero_normAt_le`: the coupling radius and
the spatial exponent are chosen before the chart index `i : W.weights × DressedSourceParameter s b`
of the member.  The uniformity sources are the compact width interval of the selected charts, the
discriminant floor `s ^ 2`, the common scale `s / 2` and the position bound `4 support`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set Metric TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped BigOperators ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- The rows of the first plane successor of the physical seed are flavour neutral or zero (F2),
on one coupling disc common to all charts of the member. -/
theorem selectedOrdinaryUVFirstSuccessor_rowsNeutral_uniform
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d → ∀ l,
      PlaneFlavourNeutral (packet7C3SelectedChart P i)
        ((nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels 1).2.colors 0 l) ∨
      selectedOrdinaryUVFirstSuccessor P i g 0 l = 0 := by
  classical
  obtain ⟨d₀, C, κ₀, hd₀, hC, hκ₀, H⟩ := selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits P 1 le_rfl
  obtain ⟨κ₁, hκ₁, Hint⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  obtain ⟨r, hr, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  refine ⟨min d₀ r, lt_min hd₀ hr, fun i g hg => ?_⟩
  have hgd : ‖g‖ < d₀ := hg.trans_le (min_le_left _ _)
  have hgr : g ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hg.trans_le (min_le_right _ _)
  have hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 2 := by
    rw [nativeStepRatio_zero_eq]
    exact (hratio i g hgr).trans (by norm_num)
  obtain ⟨U, V, hpin, _, _, hmassP, _⟩ :=
    H i g hgd (min κ₀ κ₁) (lt_min hκ₀ hκ₁) (min_le_left _ _)
  have hV0 : V 0 = selectedOrdinaryUVSeedWords P i g 0 := by
    exact hpin.1
  have hκ : 0 < min κ₀ κ₁ := lt_min hκ₀ hκ₁
  have hfin : ∀ m (l : nativePositionOrdinaryTrackSeedLabels.1 m),
      IsFiniteMeasure (selectedOrdinaryUVSeedWords P i g m l).variation :=
    fun _ _ => complexMeasure_isFiniteMeasure_variation _
  have hU := selectedOrdinaryUVSeedWords_planeRowsNeutral P i g
  have hmass : nativePositionPlaneIrrelevantMass nativePositionOrdinaryTrackSeedLabels.2
      (min κ₀ κ₁) 1 1 0 (selectedOrdinaryUVSeedWords P i g) +
      nativePositionPlaneRelevantMass nativePositionOrdinaryTrackSeedLabels.2
        (min κ₀ κ₁) 1 1 0 (selectedOrdinaryUVSeedWords P i g) < ⊤ := by
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    have h : nativeJetPlaneFamilyMass (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
        (min κ₀ κ₁) 1 1 1 (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
        (selectedOrdinaryUVSeedWords P i g 0) < ⊤ := by
      rw [← hV0]
      exact hmassP.trans_lt ENNReal.ofReal_lt_top
    exact h
  have hwin : ∀ n (l : nativePositionOrdinaryTrackSeedLabels.1 n),
      (∫⁻ y, referencePlanar_steinerWeight (min κ₀ κ₁) (((2 : ℝ)^0)⁻¹ • y)
        ∂(selectedOrdinaryUVSeedWords P i g n l).variation) < ⊤ := by
    intro n
    refine Fin.cases ?_ (fun k e => PEmpty.elim e) n
    intro l
    have := nativePositionPlane_integral_lt_top_of_mass nativePositionOrdinaryTrackSeedLabels.2
      (min κ₀ κ₁) 1 1 one_pos one_pos 0 (selectedOrdinaryUVSeedWords P i g) hmass l
    simpa using this
  have hres := planeRowsNeutral_shellRowsP nativePositionOrdinaryTrackSeedLabels.2
    (packet7C3SelectedChart P i) g 1 0 hz (selectedOrdinaryUVSeedWords P i g) (hfin := hfin) hU
    (fun m r p K _ _ => by
      have : ∀ k, IsFiniteMeasure
          ((fun k => selectedOrdinaryUVSeedWords P i g _ (p k)) k).variation :=
        fun _ => complexMeasure_isFiniteMeasure_variation _
      exact Hint i g 0 hz (min κ₀ κ₁) hκ.le (min_le_right _ _) K 0 _
        (fun _ _ => by exact Nat.zero_le 2)
        (fun k => ⟨.inl ⟨0, nativePositionOrdinaryTrackSeedLabels.2.positive _ (p k)⟩⟩) _ _
        (fun k => hwin _ (p k)))
  intro l
  exact hres 0 l

/-- The sampled Taylor-trimmed seed of the physical selected endpoint is bounded linearly in the
coupling at any prescribed degree weight `ρ`, in a spatial weight `η` and on a coupling radius `R`
fixed by `ρ` and the member, before the chart. -/
theorem selectedOrdinarySeed_normAt_le_uniform
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η R C : ℝ, 0 < η ∧ 0 < R ∧ 0 < C ∧
      ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
      ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 2 →
        (packet7C3SampledOrdinarySeed (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g) ζ).IsIrrelevant ∧
        (packet7C3SampledOrdinarySeed (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g) ζ).normAt η ρ
            (infraredScale (packet7C3SelectedChart P i).shell 0) ≤
          ENNReal.ofReal (C * ‖g‖) := by
  classical
  obtain ⟨κ, hκ, hPin, hMass⟩ := selectedOrdinaryUVOrders_weightedMass P
  let σ : ℝ := s.val / 2
  have hσ : 0 < σ := half_pos s.property
  let T : ℝ := max 1 (4 * support)
  have hT : 1 ≤ T := le_max_left _ _
  obtain ⟨A, hA, hSample⟩ := packet7C3SampledOrdinarySeed_norm_le_withSpatialReserve σ T hσ hT
  obtain ⟨η, Cs, hη, hCs, Htrim⟩ := hSample κ hκ
  let lo := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg P.hb.le s.property.le)))
  let c := Real.sqrt σ / lo
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hσ) hlo
  let a₀ := A ρ
  have ha₀ : 0 < a₀ := hA ρ hρ
  have ha : 0 < a₀ * c := mul_pos ha₀ hc
  obtain ⟨γ, hγ, Bm, hBm, hMassγ⟩ := hMass (a₀ * c) ha
  let d := s.val ^ 2
  have hd : 0 < d := pow_pos s.property 2
  refine ⟨η, γ * d, Cs * ((1 / 2) ^ 2 * (Bm / γ / d)), hη, mul_pos hγ hd,
    by positivity, ?_⟩
  intro i g hg ζ hζ
  rw [packet7W4_selectedChart_infraredScale_zero P i]
  let G := packet7C3SelectedChart P i
  let s₀ := packet7InitialRadius G / 2
  have hs₀mem : s₀ ∈ Icc lo (1 / 2) := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hs₀ : 0 < s₀ := hlo.trans_le hs₀mem.1
  let u := g / ((packet7C3Parameters G).discriminant : ℂ)
  have hdisc : d ≤ (packet7C3Parameters G).discriminant := by
    exact packet7W4_selectedChart_discriminant_ge P i
  have hΔ : 0 < (packet7C3Parameters G).discriminant := hd.trans_le hdisc
  have hu : ‖u‖ ≤ ‖g‖ / d := by
    dsimp only [u]
    rw [norm_div, Complex.norm_of_nonneg hΔ.le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd hdisc
  have huγ : ‖u‖ ≤ γ := hu.trans ((div_le_iff₀ hd).mpr hg)
  let Wf (f : ℕ) (α : Fin f → Bool × Bool) (r : ℕ) :
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    if hf : 2 ≤ f then selectedOrdinaryUVOrders P i f hf α r else 0
  have hOrd := hMassγ i u huγ
  have hZero (f : ℕ) (hf : f < 2) (α : Fin f → Bool × Bool) (r : ℕ) : Wf f α r = 0 :=
    dite_eq_right (not_le.mpr hf)
  have hPin' (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) (r : ℕ) :
      ∀ᵐ x ∂(Wf f α r).variation, x (.inl ⟨0, by omega⟩) = 0 := by
    simpa only [Wf, dite_eq_left_iff, hf, dite_true] using hPin i f hf α r
  obtain ⟨hFinite, hZ, hF, hP, hBudget⟩ := packet7C3OrdinarySeed_of_orderMass Wf hZero hPin'
    κ (a₀ * c) hκ.le ha u _ ENNReal.ofReal_ne_top hOrd
  let ν f α := referenceUV_sumCoefficients (fun r : ℕ => u ^ (r + 1) • Wf f α (r + 1))
    (hFinite f α)
  let N f α := (packet7C3SeedPhysicalFactor G f : ℂ) • ν f α
  have hEnd : selectedOrdinaryUVEndpoint P i g = N := by
    funext f α
    by_cases hf : 2 ≤ f
    · simp only [selectedOrdinaryUVEndpoint, hf, dite_true, N, ν, Wf]
      rw [dite_eq_left_of_eq_true (eq_true (by simpa only [Wf, hf, dite_true] using hFinite f α))]
    · have hν0 : ν f α = 0 := hZ f (not_le.mp hf) α
      simp only [selectedOrdinaryUVEndpoint, hf, dite_false, N, hν0, smul_zero]
  have hFactor (f : ℕ) : 0 ≤ packet7C3SeedPhysicalFactor G f := by
    simp only [packet7C3SeedPhysicalFactor]
    positivity
  have hσG : infraredScale G.shell 0 = s.val / 2 := packet7W4_selectedChart_infraredScale_zero P i
  have hFactorBound (f : ℕ) : packet7C3SeedPhysicalFactor G f ≤ (1 / 2) ^ 2 * c ^ f := by
    simp only [packet7C3SeedPhysicalFactor, hσG]
    exact mul_le_mul (pow_le_pow_left₀ hs₀.le hs₀mem.2 _)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left
        (Real.sqrt_nonneg _) hlo hs₀mem.1) _) (by positivity) (sq_nonneg _)
  have hNFin (f : ℕ) (α : Fin f → Bool × Bool) : IsFiniteMeasure (N f α).variation := by
    have := hF f α
    dsimp only [N]
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hNPin (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) :
      ∀ᵐ x ∂(N f α).variation, x (.inl ⟨0, by omega⟩) = 0 := by
    dsimp only [N]
    rw [VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure (hP f hf α) _
  have hNBudget :
      (∑' f, ENNReal.ofReal (a₀ ^ f) *
        ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(N f α).variation) ≤
        ENNReal.ofReal ((1 / 2) ^ 2) * ENNReal.ofReal (Bm / γ * ‖u‖) := by
    refine (ENNReal.tsum_le_tsum fun f => ?_).trans
      (by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl hBudget)
    have hRow (α : Fin f → Bool × Bool) :
        (∫⁻ x, referencePlanar_steinerWeight κ x ∂(N f α).variation) =
        ENNReal.ofReal (packet7C3SeedPhysicalFactor G f) *
          ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation := by
      simp only [N, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
        smul_eq_mul, ← enorm_eq_nnnorm, ← ofReal_norm, Complex.norm_of_nonneg (hFactor f)]
    simp only [hRow, ← Finset.mul_sum]
    rw [← mul_assoc, ← mul_assoc]
    apply mul_le_mul' _ le_rfl
    rw [← ENNReal.ofReal_mul (pow_nonneg ha₀.le _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ a₀ ^ f * ((1 / 2) ^ 2 * c ^ f) :=
        mul_le_mul_of_nonneg_left (hFactorBound f) (pow_nonneg ha₀.le _)
      _ = _ := by simp only [mul_pow]; ring
  obtain ⟨hI, hNorm⟩ := Htrim ρ hρ G (packet7W4_selectedChart_infraredScale_zero P i)
    ((packet7W4_selectedChart_position_norm_le P i).trans (le_max_right _ _)) N
    (fun α => by
      have hν₀ : ν 0 α = 0 := hZ 0 (by omega) α
      simp only [N, hν₀, smul_zero]) hNFin hNPin ζ hζ
  rw [hEnd]
  refine ⟨hI, hNorm.trans ((mul_le_mul' le_rfl hNBudget).trans ?_)⟩
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hCs.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Cs * ((1 / 2) ^ 2 * (Bm / γ * (‖g‖ / d))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity))
          (sq_nonneg _)) hCs.le
    _ = _ := by field_simp [hγ.ne', hd.ne']

/-- At shell zero the actual ordinary input `bulk` of the selected endpoint is bounded linearly in
the coupling, for every degree weight `ρ`, with the spatial exponent and the coupling disc chosen
before the chart. -/
theorem packet7W4_ordinaryBulkZero_normAt_le_uniform
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η r C : ℝ, 0 < η ∧ 0 < r ∧ 0 < C ∧
      ∀ i : W.weights × DressedSourceParameter s.val b,
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ η → ∀ g ∈ ball (0 : ℂ) r,
        (bulk (packet7C3SelectedChart P i) (fun z => selectedOrdinaryUVEndpoint P i z) g 0).normAt
          κ ρ (infraredScale (packet7C3SelectedChart P i).shell 0) ≤
        ENNReal.ofReal (C * ‖g‖) := by
  classical
  let K : Set ℝ := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  have hd : 0 < s.val ^ 2 := pow_pos s.property 2
  obtain ⟨η, R, Cs, hη, hR, hCs, hSeed⟩ := selectedOrdinarySeed_normAt_le_uniform P ρ hρ
  obtain ⟨r₁, hr₁, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  obtain ⟨Rq, Aq, hRq, hAq, hQuartic⟩ := packet7C3ComplexQuartic_zeroStop_on_compact
    K isCompact_Icc hpos (s.val ^ 2) hd
  let L := 6 * ρ ^ 2 + ρ ^ 4
  have hL : 0 ≤ L := by positivity
  refine ⟨η, min (min R r₁) Rq, L * Aq + Cs, hη, lt_min (lt_min hR hr₁) hRq,
    by positivity, ?_⟩
  intro i κ hκ hκη g hg
  let G := packet7C3SelectedChart P i
  let σ := infraredScale G.shell 0
  have hσ : 0 < σ := div_pos G.shell.dStar.property (by positivity)
  have hq := (hQuartic G (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    (packet7W4_selectedChart_discriminant_ge P i)).2.2
  have hgR : ‖g‖ ≤ R := (mem_ball_zero_iff.mp hg).le.trans
    ((min_le_left _ _).trans (min_le_left _ _))
  have hg1 : g ∈ ball (0 : ℂ) r₁ := ball_subset_ball
    ((min_le_left _ _).trans (min_le_right _ _)) hg
  have hgq : g ∈ ball (0 : ℂ) Rq := ball_subset_ball (min_le_right _ _) hg
  have hζ : ‖(1 + packet7C3SelectedNativeRatios G g 0) - 1‖ ≤ 1 / 2 := by
    rw [add_sub_cancel_left]
    exact (hratio i g hg1).trans (by norm_num)
  obtain ⟨_, hS⟩ := hSeed i g hgR _ hζ
  rw [bulk_zero_eq]
  refine (JetKernel.add_normAt_le _ _ κ ρ σ hσ.le).trans ?_
  have hLoc := JetKernel.localize_normAt_le_of_coefficients_le G.shell.p κ ρ σ hσ
    ⟨0, 0, packet7C3ComplexQuartic G 0 g⟩ ‖packet7C3ComplexQuartic G 0 g‖ (norm_nonneg _)
    (fun w => by simp) (fun w a => by simp) le_rfl
  have hSeed' := ((packet7C3SampledOrdinarySeed G (selectedOrdinaryUVEndpoint P i g)
    (1 + packet7C3SelectedNativeRatios G g 0)).normAt_le_of_spatialWeight_le hσ.le hκη).trans hS
  refine (add_le_add hLoc hSeed').trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hL (norm_nonneg _)) (mul_nonneg hCs.le (norm_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ L * (Aq * ‖g‖) + Cs * ‖g‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (hq g hgq) hL) le_rfl
    _ = _ := by ring

end TiltedIsing.Impl.Reference.Packet7R1
