-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedFlavorNeutral
import all TiltedIsing.Impl.Reference.C3SeedFlavorNeutral
import TiltedIsing.Impl.Reference.C3SeedPretrimPhysical
import TiltedIsing.Impl.Reference.C3SeedCommonWeightedMass
import TiltedIsing.Impl.Reference.C3SeedCommonVolume
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Exact momentum support of the selected trimmed restart -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Exact physical momentum support holds on the plateau for the
selected C.3 seed after its actual kinetic normalization and trim.
The pretrim budget and support use the same iterated UV and volume
limits as the restart norm (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Selected_sampledOrdinarySeed_exactMomentumSupport
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S d D : ℝ, 0 < S ∧ 0 < d ∧ ∃ hD : 0 < D,
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let K := Icc (s.val / 2 / Real.sqrt D) (s.val / 2 / Real.sqrt d)
      let hpos : K ⊆ Ioi 0 := fun _ h =>
        (div_pos (half_pos s.property) (Real.sqrt_pos.mpr hD)).trans_le h.1
      ∃ η R C : ℝ, 0 < η ∧ 0 < R ∧ 0 < C ∧
        ∃ (V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ f (hf : 2 ≤ f) α,
          let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
          ∃ (U : K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (A δ : ℝ≥0∞), A ≠ ⊤ ∧ 0 < δ ∧
            (∀ (w : K) (L : {L : ℝ // 1 ≤ L}) top M,
              let hL := zero_lt_one.trans_le L.property
              letI _positiveL : Fact (0 < L.val) := ⟨hL⟩
              (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
                (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 α j)) ≤
                  A * (3/4 : ℝ≥0∞)^M) ∧
            (∀ r ε, 0 < ε → ∀ᶠ L in (atTop : Filter {L : ℝ // 1 ≤ L}), ∀ w : K,
              VectorMeasure.etvDist (U w L r) (V f hf α w r) ≤ ε)) ∧
        ∀ i, let G := packet7C3SelectedChart P i
          ∃ hs : packet7InitialRadius G / 2 ∈ K,
          ∀ g : ℂ, ‖g‖ ≤ R →
            let Q := packet7C3Parameters G
            let c := packet7InitialRadius G
            let w : K := ⟨c/2,hs⟩
            let u := g / (Q.discriminant : ℂ)
            let B f α r := if hf : 2 ≤ f then V f hf α w r else 0
            let z := Q.scalarRatio (GMT20Parameters.limitLocalValues c
              (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g))
            ∃ (hfinite : ∀ f α, (∑' r : ℕ, (u^(r+1) • B f α (r+1)).variation univ) ≠ ⊤),
              let ν f α := (packet7C3SeedPhysicalFactor G f : ℂ) •
                referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • B f α (r+1)) (hfinite f α)
              let A := packet7C3SampledOrdinarySeed G ν (1+z)
              let N := packet7C3OrdinaryPhysicalCoefficients G ν
              ((o4PretrimEndpoint G N).normalize (1+z)).FiniteAt η ρ (infraredScale G.shell 0) ∧
              (∀ n α, IsFiniteMeasure (referencePlanar_endpointMarks N n α).variation ∧
                ∀ᵐ x ∂(referencePlanar_endpointMarks N n α).variation, x 0 = 0) ∧
              A.ExactMomentumSupport (jetEnlargedSamplingRadius G 0) ∧
              A.IsIrrelevant ∧ A.normAt η ρ (s.val/2) ≤ ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨S₀,d,D,hS₀,hd,hD,H⟩ :=
    packet7C3Selected_sampledOrdinarySeed_withFlavorNeutral support ρ hsupport hρ
  obtain ⟨S₁,T,d₁,D₁,hS₁,_,hd₁,_,hGeom⟩ :=
    packet7C3Selected_restartGeometryAndPosition support hsupport
  refine ⟨min S₀ S₁,d,D,lt_min hS₀ hS₁,hd,hD,?_⟩
  intro W s b P hs K hpos
  let σ := s.val/2
  have hσ : 0 < σ := half_pos s.property
  let lo := s.val / 2 / Real.sqrt D
  have hlo : 0 < lo := div_pos hσ (Real.sqrt_pos.mpr hD)
  let c₀ := Real.sqrt σ / lo
  have hc₀ : 0 < c₀ := div_pos (Real.sqrt_pos.mpr hσ) hlo
  obtain ⟨η₀,R₀,C,hη₀,hR₀,hC,V,hV,hSeed⟩ := H W s b P (hs.trans (min_le_left _ _))
  obtain ⟨κ,hκ,hWeighted⟩ :=
    packet7C3Seed_sameFamily_weightedMass_of_geometricLimits K isCompact_Icc hpos
  obtain ⟨η,a,hη,ha,hFinite⟩ := packet7C3NormalizedPretrim_finiteAt_of_planeMass σ T κ ρ hσ hκ hρ
  obtain ⟨γ,hγ,C₁,_,hWeight⟩ := hWeighted (a*c₀) (mul_pos ha hc₀)
  obtain ⟨_,_,hCommon⟩ := packet7C3Seed_sameFamily_evaluatedVolume_of_geometricCutoff
    K isCompact_Icc hpos
  obtain ⟨r,hr,hKinetic⟩ :=
    packet7C3WardUVRestart_kinetic_analyticOnNhd_on_compact K isCompact_Icc hpos d₁ hd₁
  let R := min R₀ (min (γ*d₁) (r/2))
  have hR : 0 < R := lt_min hR₀ (lt_min (mul_pos hγ hd₁) (half_pos hr))
  refine ⟨min η₀ η,R,C,lt_min hη₀ hη,hR,hC,V,hV,?_⟩
  intro i G
  obtain ⟨hNorm,hDet,_,_⟩ := hGeom W s b P (hs.trans (min_le_right _ _)) i
  obtain ⟨hWidth,hSeedAt⟩ := hSeed i
  refine ⟨hWidth,?_⟩
  intro g hg Q c w u B z
  obtain ⟨hfinite,_,hSupport,hIrr,hNormSeed⟩ := hSeedAt g (hg.trans (min_le_left _ _))
  refine ⟨hfinite,?_⟩
  intro ν A
  have hscale : infraredScale G.shell 0 = σ := by
    have h : G.shell.dStar = movingNativeScale s := congrArg movingNativeScale
      (show (P.O i.1 i.2).shell.dStar = s from (P.chart i.1 i.2).1)
    rw [infraredScale, h]
    simp only [pow_zero, div_one, movingNativeScale, σ]
  have hz : ‖z‖ ≤ 1/2 := (hKinetic G hWidth hDet).2 g
    (mem_ball_zero_iff.mpr ((hg.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self hr)))
  have hζ : ‖(1+z)⁻¹‖ ≤ 2 := by
    have hOne := norm_add_le (1+z) (-z)
    rw [add_neg_cancel_right, norm_one, norm_neg] at hOne
    have hLower : 0 < ‖1+z‖ := by linarith
    rw [norm_inv, inv_le_iff_one_le_mul₀ hLower]
    linarith
  have hu : ‖u‖ ≤ γ := by
    have hΔ : 0 < Q.discriminant := hd₁.trans_le hDet
    change ‖g / (Q.discriminant : ℂ)‖ ≤ γ
    rw [norm_div, Complex.norm_of_nonneg hΔ.le]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hd₁ hDet).trans
      ((div_le_iff₀ hd₁).mpr (hg.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hVzero (f : ℕ) (hf : f < 2) (α : Fin f → Bool × Bool) (k : ℕ) : B f α k = 0 :=
    dite_eq_right (not_le.mpr hf)
  have hVpin (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) (k : ℕ) :
      ∀ᵐ x ∂(B f α (k+1)).variation, x (.inl ⟨0, by omega⟩) = 0 := by
    obtain ⟨U,M,δ,hM,hδ,hCut,hVolume⟩ := hV f hf α
    simpa only [B,dite_eq_left hf] using
      (hCommon f hf α U (V f hf α) M δ hM hδ hCut hVolume w).2.1 k
  let μ f α := referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • B f α (r+1)) (hfinite f α)
  have hμ (f : ℕ) (α : Fin f → Bool × Bool) : ν f α = (packet7C3SeedPhysicalFactor G f : ℂ) • μ f α := rfl
  let B' (f : ℕ) (α : Fin f → Bool × Bool) (k : ℕ) :=
    if k = 0 then 0 else B f α k
  have hPos (f : ℕ) (α : Fin f → Bool × Bool) (k : ℕ) :
      B' f α (k+1) = B f α (k+1) := ite_eq_right (by omega)
  have hMass := hWeight V hV w u hu
  change (∑' f, ENNReal.ofReal ((a*c₀)^f) * ∑' k : ℕ, ‖u^(k+1)‖ₑ *
    ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(B f α (k+1)).variation) ≤
      ENNReal.ofReal (C₁/γ * ‖u‖) at hMass
  obtain ⟨hFinite',hZero,hFin,hPin,hBudget⟩ := packet7C3OrdinarySeed_of_orderMass B'
    (fun f hf α k => by simp [B',hVzero f hf α k])
    (fun f hf α k => by
      cases k with
      | zero => simp [B']
      | succ k => simpa only [hPos] using hVpin f hf α k)
    κ (a*c₀) hκ.le (mul_pos ha hc₀) u _ ENNReal.ofReal_ne_top
    (by simpa only [hPos] using hMass)
  have hEval (f : ℕ) (α : Fin f → Bool × Bool) :
      referenceUV_sumCoefficients (fun k : ℕ => u^(k+1) • B' f α (k+1)) (hFinite' f α) =
        μ f α := by
    ext E _
    simp only [μ, referenceUV_sumCoefficients, hPos]
  simp only [hEval] at hZero hFin hPin hBudget
  have hNFin (f : ℕ) (α : Fin f → Bool × Bool) : IsFiniteMeasure (ν f α).variation := by
    rw [hμ, VectorMeasure.variation_smul]
    let finiteμ : IsFiniteMeasure (μ f α).variation := hFin f α
    infer_instance
  have hNPin (n : ℕ) (α : Fin (n+2) → Bool × Bool) :
      ∀ᵐ x ∂(ν (n+2) α).variation, x (.inl 0) = 0 := by
    rw [hμ, VectorMeasure.variation_smul]
    have hRoot : (⟨0, by omega⟩ : Fin (n+2)) = 0 := Fin.ext rfl
    exact Measure.ae_smul_measure (by simpa only [hRoot] using hPin (n+2) (by omega) α) _
  have hFactor (f : ℕ) : 0 ≤ packet7C3SeedPhysicalFactor G f := by
    unfold packet7C3SeedPhysicalFactor
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (packet7C3PositionScale_pos G).le) _)
  have hFactorBound (f : ℕ) :
      packet7C3SeedPhysicalFactor G f ≤ (s.val / 2 / Real.sqrt d)^2*c₀^f := by
    have hw : c/2 ∈ K := hWidth
    have hs₀ : 0 < c/2 := packet7C3PositionScale_pos G
    simp only [packet7C3SeedPhysicalFactor,hscale]
    exact mul_le_mul (pow_le_pow_left₀ hs₀.le hw.2 _)
      (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hs₀.le) (div_le_div_of_nonneg_left
        (Real.sqrt_nonneg _) hlo hw.1) _) (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hs₀.le) _)
      (sq_nonneg _)
  let hi := s.val / 2 / Real.sqrt d
  have hνMass : (∑' f, ENNReal.ofReal (a^f) *
      ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) < ⊤ := by
    have hRow (f : ℕ) (α : Fin f → Bool × Bool) :
        (∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) =
          ENNReal.ofReal (packet7C3SeedPhysicalFactor G f) *
            ∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ f α).variation := by
      simp only [hμ, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
        smul_eq_mul, ← enorm_eq_nnnorm, ← ofReal_norm, Complex.norm_of_nonneg (hFactor f)]
    have hBound : (∑' f, ENNReal.ofReal (a^f) *
        ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) ≤
        ENNReal.ofReal (hi^2) * (∑' f, ENNReal.ofReal ((a*c₀)^f) *
          ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ f α).variation) := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun f => ?_
      simp only [hRow, ← Finset.mul_sum, ← mul_assoc]
      apply mul_le_mul' _ le_rfl
      rw [← ENNReal.ofReal_mul (pow_nonneg ha.le _), ← ENNReal.ofReal_mul (sq_nonneg hi)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ a^f * (hi^2*c₀^f) := mul_le_mul_of_nonneg_left (hFactorBound f) (pow_nonneg ha.le _)
        _ = _ := by simp only [mul_pow]; ring
    exact (hBound.trans (mul_le_mul' le_rfl hBudget)).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  let N := packet7C3OrdinaryPhysicalCoefficients G ν
  let K₀ := (o4PretrimEndpoint G N).normalize (1+z)
  have hK₀ : K₀.FiniteAt η ρ σ := hFinite G hscale hNorm ν (1+z)
    (fun α => by rw [hμ, show μ 0 α = 0 from hZero 0 (by omega) α, smul_zero])
    hNFin hNPin hζ hνMass
  have hKFin : K₀.FiniteAt (min η₀ η) ρ (infraredScale G.shell 0) := by
    rw [hscale]
    exact (K₀.normAt_le_of_spatialWeight_le hσ.le (min_le_right _ _)).trans_lt hK₀
  have hAFin : A.FiniteAt (min η₀ η) ρ (infraredScale G.shell 0) := by
    rw [hscale]
    exact ((A.normAt_le_of_spatialWeight_le hσ.le (min_le_left _ _)).trans hNormSeed).trans_lt
      ENNReal.ofReal_lt_top
  refine ⟨hKFin,physicalEndpoint_finitePinned G ν hNFin hNPin,?_,hIrr,
    (A.normAt_le_of_spatialWeight_le hσ.le (min_le_left _ _)).trans hNormSeed⟩
  have hTrim := packet7C3SampledOrdinarySeed_eq_trim_pretrimEndpoint G ν (1+z)
  dsimp only at hTrim
  change A = @JetKernel.trim (jetF54SamplingKernel G) _ K₀ G.shell 0 at hTrim
  rw [hTrim] at hAFin ⊢
  exact (hSupport.normalize (1+z)).sampledTrim_of_finiteAt G 0 (lt_min hη₀ hη) hρ hKFin hAFin

end TiltedIsing.Impl.Reference
