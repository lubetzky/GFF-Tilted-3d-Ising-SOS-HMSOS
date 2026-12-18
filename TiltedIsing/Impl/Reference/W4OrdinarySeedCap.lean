-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVEndpoint
public import TiltedIsing.Impl.Reference.C3SeedCommonWeightedMass
public import TiltedIsing.Impl.Reference.C3QuarticCompactSampledSeed
public import TiltedIsing.Impl.Reference.C3QuarticEvaluatedSeed
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
public import TiltedIsing.Impl.Reference.W1Interface
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Tactic

/-! # The sampled ordinary seed cap of the physical selected endpoint -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- The ordinary coupling orders of the selected endpoint are pinned, and
their weighted Steiner masses are controlled at every degree weight, with
the Steiner exponent fixed before the weight. The orders are the supplied
family of the pinned UV limits, so the common-family uniqueness applies. -/
theorem selectedOrdinaryUVOrders_weightedMass
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, (∀ (i : W.weights × DressedSourceParameter s.val b) (f : ℕ) (hf : 2 ≤ f)
        (α : Fin f → Bool × Bool) (r : ℕ),
        ∀ᵐ x ∂(selectedOrdinaryUVOrders P i f hf α r).variation,
          x (.inl ⟨0, by omega⟩) = 0) ∧
      ∀ a : ℝ, 0 < a → ∃ γ > 0, ∃ C > 0,
      ∀ (i : W.weights × DressedSourceParameter s.val b) (u : ℂ), ‖u‖ ≤ γ →
        (∑' f : ℕ, ENNReal.ofReal (a ^ f) * ∑' r : ℕ, ‖u ^ (r + 1)‖ₑ *
          ∑ α : Fin f → Bool × Bool, ∫⁻ x, referencePlanar_steinerWeight κ x
            ∂((if hf : 2 ≤ f then selectedOrdinaryUVOrders P i f hf α (r + 1)
              else (0 : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ))).variation) ≤
          ENNReal.ofReal (C / γ * ‖u‖) := by
  classical
  let K : Set ℝ := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  obtain ⟨κ, hκ, H⟩ := packet7C3Seed_sameFamily_weightedMass_of_geometricLimits
    K isCompact_Icc hpos
  have h0 := selectedNativeUV_positivePlaneMass P 1 one_pos
  let hq := (selectedNativeUV_positivePlaneMass P 1 one_pos).choose_spec.2
  let hd := hq.choose_spec.2
  let hC := hd.choose_spec.2
  let V := hC.choose_spec.2.choose
  have hspec := hC.choose_spec.2.choose_spec
  have hEq (i : W.weights × DressedSourceParameter s.val b) (f : ℕ) (hf : 2 ≤ f)
      (α : Fin f → Bool × Bool) (r : ℕ) :
      selectedOrdinaryUVOrders P i f hf α r =
        V f 0 hf Fin.elim0 α ⟨packet7InitialRadius (packet7C3SelectedChart P i) / 2,
          (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩ r := rfl
  refine ⟨κ, hκ, ?_, fun a ha => ?_⟩
  · intro i f hf α r
    obtain ⟨_, _, _, _, _, _, _, hpin⟩ := hspec.1 f 0 hf Fin.elim0 α
    rw [hEq]
    exact hpin _ r
  · obtain ⟨γ, hγ, C, hC', hW⟩ := H a ha
    refine ⟨γ, hγ, C, hC', fun i u hu => ?_⟩
    have hrow (f : ℕ) (α : Fin f → Bool × Bool) (r : ℕ) :
        (if hf : 2 ≤ f then selectedOrdinaryUVOrders P i f hf α r
          else (0 : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)) =
        (if hf : 2 ≤ f then V f 0 hf Fin.elim0 α
          ⟨packet7InitialRadius (packet7C3SelectedChart P i) / 2,
            (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩ r else 0) := by
      by_cases hf : 2 ≤ f
      · simp only [hf, dite_true, hEq]
      · simp only [hf, dite_false]
    simp only [hrow]
    refine hW (fun f hf α w r => V f 0 hf Fin.elim0 α w r) (fun f hf α => ?_) _ u hu
    obtain ⟨U, B, δ, hB, hδ, h1, h2, _⟩ := hspec.1 f 0 hf Fin.elim0 α
    exact ⟨U, B, δ, hB, hδ, h1, h2⟩

/-- The sampled Taylor-trimmed seed of the physical selected endpoint is
bounded linearly in the coupling, at any prescribed degree weight `ρ`, in a
spatial weight `η` fixed by `ρ` and the chart. -/
theorem selectedOrdinarySeed_normAt_le
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η R C : ℝ, 0 < η ∧ 0 < R ∧ 0 < C ∧
      ∀ g : ℂ, ‖g‖ ≤ R → ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 2 →
        (packet7C3SampledOrdinarySeed (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g) ζ).IsIrrelevant ∧
        (packet7C3SampledOrdinarySeed (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g) ζ).normAt η ρ
            (infraredScale (packet7C3SelectedChart P i).shell 0) ≤
          ENNReal.ofReal (C * ‖g‖) := by
  classical
  obtain ⟨κ, hκ, hPin, hMass⟩ := selectedOrdinaryUVOrders_weightedMass P
  let G := packet7C3SelectedChart P i
  let σ := infraredScale G.shell 0
  have hσ : 0 < σ := div_pos G.shell.dStar.property (by positivity)
  let T := max 1 ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖
  have hT : 1 ≤ T := le_max_left _ _
  obtain ⟨A, hA, hSample⟩ := packet7C3SampledOrdinarySeed_norm_le_withSpatialReserve σ T hσ hT
  obtain ⟨η, Cs, hη, hCs, Htrim⟩ := hSample κ hκ
  let lo := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).1
  let s₀ := packet7InitialRadius G / 2
  have hs₀mem : s₀ ∈ Icc lo (1 / 2) := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hs₀ : 0 < s₀ := hlo.trans_le hs₀mem.1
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
  intro g hg ζ hζ
  let u := g / ((packet7C3Parameters G).discriminant : ℂ)
  have hdisc : d ≤ (packet7C3Parameters G).discriminant := by
    rw [← (packet7C3Parameters G).sqrtDisc_sq]
    exact pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2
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
  have hFactorBound (f : ℕ) : packet7C3SeedPhysicalFactor G f ≤ (1 / 2) ^ 2 * c ^ f := by
    simp only [packet7C3SeedPhysicalFactor]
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
  obtain ⟨hI, hNorm⟩ := Htrim ρ hρ G rfl (le_max_right _ _) N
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

/-- The sampled Taylor-trimmed ordinary seed is irrelevant. -/
theorem packet7C3SampledOrdinarySeed_isIrrelevant
    (G : AdaptedInfraredCutoffData) (ν : OrdinaryEndpoint) (ζ : ℂ) :
    (packet7C3SampledOrdinarySeed G ν ζ).IsIrrelevant := by
  unfold packet7C3SampledOrdinarySeed
  dsimp only
  exact @JetKernel.trim_isIrrelevant coefficientRgReferenceSampler _ _ _ _

/-- At shell zero, the actual W1 bulk input is the prescribed local
quartic endpoint plus the sampled seed; the initial trim fixes the already
irrelevant seed. -/
theorem bulk_zero_eq (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ) :
    bulk G ν g 0 =
      (JetKernel.localize G.shell.p (infraredScale G.shell 0)
        ⟨0, 0, packet7C3ComplexQuartic G 0 g⟩).add
        (packet7C3SampledOrdinarySeed G (ν g)
          (1 + packet7C3SelectedNativeRatios G g 0)) := by
  have hirr := packet7C3SampledOrdinarySeed_isIrrelevant G (ν g)
    (1 + packet7C3SelectedNativeRatios G g 0)
  unfold bulk
  simp only [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow]
  rw [@JetKernel.IsIrrelevant.trim_eq (jetF54SamplingKernel G) _ _ hirr]
  rfl

/-- The shell constants are monotone in the spatial exponent. -/
theorem sourceRGShellBounds_kappa_mono
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ κ' c₁ cΓ : ℝ} {f : Fin 2 → ℝ × ℝ → ℂ}
    (h : SourceRGShellBounds D j κ c₁ cΓ f) (hκ' : 0 ≤ κ') (hle : κ' ≤ κ) :
    SourceRGShellBounds D j κ' c₁ cΓ f := by
  obtain ⟨⟨hsupp, ⟨G⟩⟩, hsm⟩ := h
  exact ⟨⟨hsupp, coefficientRgReferenceTreeControl_of_smallerWeight G hκ' hle⟩, hsm⟩

end TiltedIsing.Impl.Reference.Packet7R1
