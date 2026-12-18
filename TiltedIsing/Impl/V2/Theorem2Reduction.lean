-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.PatternGasHeightLaw
public import TiltedIsing.Frozen.V2.Defs.TypicalBounds
public import TiltedIsing.Impl.V2.CoefficientRgProjection
import Mathlib.MeasureTheory.Function.L2Space

public section

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Transfer

namespace TiltedIsing.V2

/-- The admissible family built from the bounds of Theorem 2, with the plane extension and
torus coefficients prescribed in the proof of Theorem 2 [`thm:rg-typical`]. -/
@[expose] def RgTypicalFamilyAdmissionStatement : Prop :=
  ∀ (θ₁ θ₂ c₀ : ℝ), 0 < θ₁ → 0 < θ₂ → 0 < c₀ →
    ∀ (ε R : ℝ → ℝ), Tendsto ε atTop (𝓝 0) → Tendsto R atTop atTop →
    ∀ (c : ℝ → PlanePattern → ℝ) (hc : TypicalBounds c₀ ε R c),
    ∃ F : Family, Admissible F ∧ (θ₁, θ₂) ∈ F.K ∧
      ∀ β (hb : β ∈ (F.D.slice β).betaRange),
        let hpos := (F.D.slice β).beta_positive β hb
        (∀ Q, (F.D.slice β).planarCoefficient β (θ₁, θ₂) Q = planeCoefficient (c β) Q) ∧
        (∀ T (hT : T ∈ (F.D.slice β).tori) P,
          (F.D.slice β).torusCoefficient β (θ₁, θ₂) T hT P =
            torusCoefficient ⟨c β, (hc β hpos).1, (hc β hpos).2.1⟩ T P) ∧
        ∀ n Θ₁ Θ₂ (hdiag : (n, Θ₁, Θ₂) ∈ (F.D.slice β).diagonalTori),
          coefficientRgSelectedDiagonalTorus (F.D.slice β) n Θ₁ Θ₂ hdiag =
            hmsosRgTorusShape n Θ₁ Θ₂

/-- With the prescribed coefficients on the selected torus, the exact-sector rooted height
measure agrees with the pattern gas of §1 [`sec:intro`]; the proof of Theorem 2 [`thm:rg-typical`]. -/
@[expose] def RgTypicalLawBridgeStatement : Prop :=
  ∀ (D : RGAdmissible (ℝ × ℝ)) (β : ℝ) (hb : β ∈ D.betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange) (c : GasCoeff)
    (n Θ₁ Θ₂ : ℕ+) (hdiag : (n, Θ₁, Θ₂) ∈ D.diagonalTori),
    let T := coefficientRgSelectedDiagonalTorus D n Θ₁ Θ₂ hdiag
    let hT := coefficientRgSelectedDiagonalTorus_mem D n Θ₁ Θ₂ hdiag
    T = hmsosRgTorusShape n Θ₁ Θ₂ →
    (∀ P, D.torusCoefficient β ξ T hT P = torusCoefficient c T P) →
    ∀ (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n Θ₁ Θ₂),
      coefficientRgSelectedDiagonalSectorHeightMeasure D hb hξ n Θ₁ Θ₂ hdiag hk =
        patternGasHeightLaw c n Θ₁ Θ₂

/-- Theorem 2 reduced to the strengthened coefficient RG theorem, the admissible family
construction, and the finite-sector height law identity. -/
theorem rg_typical_of_v2Inputs (g : CoefficientRgTheoremV2)
    (hAdmission : RgTypicalFamilyAdmissionStatement) (hLaw : RgTypicalLawBridgeStatement)
    (θ₁ θ₂ c₀ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hc₀ : 0 < c₀)
    (ε R : ℝ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (c : ℝ → PlanePattern → ℝ) (hc : TypicalBounds c₀ ε R c) :
    ∀ᶠ β : ℝ in atTop, ∃ hb : 0 < β, ∃ ν : StationaryErgodicLozengeLaw,
      HmsosMixingLozengeLaw ν ∧
      (∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
        ConvergesLocally (fun n ↦ patternGasHeightLaw ⟨c β, (hc β hb).1, (hc β hb).2.1⟩
            n (Θ n).1 (Θ n).2)
          (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))) ∧
      (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ))
        (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))) ∧
      ∃ s : ℝ, 0 < s ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        HasGFFScalingLimit (hmsosDiagonalHeightLaw ν) s L ∧
        LocalGffLimit (hmsosDiagonalHeightLaw ν) s L := by
  obtain ⟨F, hF, hSlope, hCoeff⟩ := hAdmission θ₁ θ₂ c₀ hθ₁ hθ₂ hc₀ ε R hε hR c hc
  obtain ⟨U, hU, hDiag⟩ := hF.2.2.2
  have hUθ : U ∈ 𝓝 (θ₁, θ₂) := mem_nhdsSet_iff_forall.mp hU _ hSlope
  filter_upwards [(g F hF).1, hDiag] with β hSector hDiagβ
  obtain ⟨hb, ν, hLocal, hMixing, _, s, hs, L, hVariance, hGff, hLocalGff⟩ :=
    hSector θ₁ θ₂ hSlope
  let D := F.D.slice β
  have hpos : 0 < β := D.beta_positive β hb
  let coeff : GasCoeff := ⟨c β, (hc β hpos).1, (hc β hpos).2.1⟩
  refine ⟨hpos, ν, hMixing, ?_, ?_, s, hs, L, hGff, hLocalGff⟩
  · intro Θ hΘ
    obtain ⟨N, hN⟩ := hDiagβ
    have hSize : ∀ᶠ n : ℕ+ in atTop, N ≤ (n : ℕ) :=
      tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop N)
    have hRatios := (hΘ.1.prodMk_nhds hΘ.2).eventually hUθ
    have hMem : ∀ᶠ n : ℕ+ in atTop, (n, (Θ n).1, (Θ n).2) ∈ D.diagonalTori :=
      (hSize.and hRatios).mono fun n hn ↦ hN n (Θ n).1 (Θ n).2 hn.1 hn.2
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hMem
    let side (n : ℕ+) := max n n₀
    have hSide : side =ᶠ[atTop] id :=
      (eventually_ge_atTop n₀).mono fun n hn ↦ max_eq_left hn
    have hSideTop : Tendsto side atTop atTop := tendsto_id.congr' hSide.symm
    have hAll n : (side n, (Θ (side n)).1, (Θ (side n)).2) ∈ D.diagonalTori :=
      hn₀ (side n) (le_max_right n n₀)
    obtain ⟨hk, hLim⟩ := hLocal side (fun n ↦ (Θ (side n)).1) (fun n ↦ (Θ (side n)).2)
      hAll (tendsto_PNat_val_atTop_atTop.comp hSideTop)
      ⟨hΘ.1.comp hSideTop, hΘ.2.comp hSideTop⟩
    have hLawEq n :=
      hLaw D β hb (θ₁, θ₂) (coefficientRgSlopeMemSlice F.range hSlope β)
        coeff (side n) (Θ (side n)).1 (Θ (side n)).2 (hAll n)
        ((hCoeff β hb).2.2 _ _ _ (hAll n))
        (fun P ↦ (hCoeff β hb).2.1 _ _ P) (hk n)
    intro A η
    apply (hLim A η).congr'
    filter_upwards [hSide] with n hn
    rw [hLawEq n, show side n = n from hn]
  · intro x
    let μ := hmsosDiagonalHeightLaw ν
    let mean := ∫ h, (h x : ℝ) ∂(μ : Measure (ℤ × ℤ → ℤ))
    have hEval : Measurable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) :=
      (measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp (measurable_pi_apply x)
    obtain ⟨C, _, hC⟩ := hVariance
    have hSquare : Integrable (fun h : ℤ × ℤ → ℤ ↦ ((h x : ℝ) - mean) ^ 2)
        (μ : Measure (ℤ × ℤ → ℤ)) := (hC x).1
    have hCentered := (memLp_two_iff_integrable_sq
      (hEval.sub measurable_const).aestronglyMeasurable).2 hSquare
    simpa [mean] using (hCentered.integrable (by norm_num)).add
      (integrable_const (μ := (μ : Measure (ℤ × ℤ → ℤ))) mean)

/-- The zero coefficients admit zero thin and fat envelopes at every temperature. -/
theorem typicalBounds_zero (c₀ : ℝ) (ε R : ℝ → ℝ) :
    TypicalBounds c₀ ε R (fun _ _ ↦ 0) := by
  intro β _
  refine ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_, ?_⟩
  · intro P
    exact ⟨by simp, (Real.exp_pos _).le, (Real.exp_pos _).le⟩
  · intro P hP
    exact (lt_irrefl (0 : ℝ) hP).elim
  · intro v m
    have hEmpty : rgPlanarRootedPatterns v m
        (fun Q ↦ ∃ _ : HmsosRgPlanarExtendable Q, (0 : ℝ) < 0) = ∅ := by
      ext Q
      simp [rgPlanarRootedPatterns]
    simpa only [hEmpty, Set.finite_empty, Set.ncard_empty, Nat.cast_zero, true_and] using
      (Real.exp_pos (ε β * m)).le

example (hAdmission : RgTypicalFamilyAdmissionStatement) :
    ∃ F : Family, Admissible F ∧ ((1, 1) : ℝ × ℝ) ∈ F.K := by
  obtain ⟨F, hF, hSlope, _⟩ := hAdmission 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ 0) id tendsto_const_nhds tendsto_id
    (fun _ _ ↦ 0) (typicalBounds_zero 1 (fun _ ↦ 0) id)
  exact ⟨F, hF, hSlope⟩

end TiltedIsing.V2

end
