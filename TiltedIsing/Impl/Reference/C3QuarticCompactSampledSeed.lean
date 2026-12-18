-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticEvaluatedSeed
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneSpatialReserve
public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import Mathlib.Tactic

/-! # The sampled ordinary seed of the compact C.3 plane endpoint -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The same pinned coefficient family gives the iterated UV and volume
limits and a Taylor-trimmed lattice seed of norm linear in the physical
coupling. The compact width set, initial scale, position-map bound and
determinant floor are fixed before the chart (§5.7.1 [`sec:sharp-source-flow`]). The
spatial weight is also fixed before the sampled degree weight. -/
theorem packet7C3SampledOrdinarySeed_withSpatialReserve_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (σ T d : ℝ) (hσ : 0 < σ) (hT : 1 ≤ T) (hd : 0 < d) :
    ∃ η > 0, ∀ ρ : ℝ, 0 < ρ → ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∃ (V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) →
        K → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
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
              VectorMeasure.etvDist (U w L r) (V f hf α w r) ≤ ε) ∧
            ∀ w r, ∀ᵐ x ∂(V f hf α w r).variation, x j = 0) ∧
        ∀ (G : AdaptedInfraredCutoffData), infraredScale G.shell 0 = σ →
          ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ T →
          d ≤ (packet7C3Parameters G).discriminant →
          ∀ hs : packet7InitialRadius G / 2 ∈ K,
          ∀ (g ζ : ℂ), ‖g‖ ≤ R → ‖ζ - 1‖ ≤ 1/2 →
          let w : K := ⟨packet7InitialRadius G / 2, hs⟩
          let u := g / ((packet7C3Parameters G).discriminant : ℂ)
          let W f α r := if hf : 2 ≤ f then V f hf α w r else 0
          ∃ (hfinite : ∀ f α, (∑' r : ℕ, (u^(r+1) • W f α (r+1)).variation univ) ≠ ⊤),
            let ν f α := (packet7C3SeedPhysicalFactor G f : ℂ) •
              referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • W f α (r+1)) (hfinite f α)
            let A := packet7C3SampledOrdinarySeed G ν ζ
            A.IsIrrelevant ∧ A.normAt η ρ σ ≤ ENNReal.ofReal (C * ‖g‖) := by
  classical
  have hInterval : ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ K ⊆ Icc lo hi := by
    by_cases h : K.Nonempty
    · obtain ⟨lo,hlo,hMin⟩ := hK.exists_isMinOn h continuous_id.continuousOn
      obtain ⟨hi,hhi,hMax⟩ := hK.exists_isMaxOn h continuous_id.continuousOn
      exact ⟨lo,hi,hpos hlo,hMin hhi,fun w hw => ⟨hMin hw,hMax hw⟩⟩
    · exact ⟨1,1,zero_lt_one,le_rfl,fun w hw => (h ⟨w,hw⟩).elim⟩
  obtain ⟨lo,hi,hlo,hlohi,hK'⟩ := hInterval
  have hhi : 0 < hi := hlo.trans_le hlohi
  obtain ⟨A, hA, hSample⟩ := packet7C3SampledOrdinarySeed_norm_le_withSpatialReserve σ T hσ hT
  let c := Real.sqrt σ / lo
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hσ) hlo
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨κ, hκ, hPlane⟩ := nativeUVC3_planeEndpoint_withSpatialReserve_on_compact K hK hpos top
  obtain ⟨η, C, hη, hC, Htrim⟩ := hSample κ hκ
  refine ⟨η, hη, ?_⟩
  intro ρ hρ
  let a₀ := A ρ
  have ha₀ : 0 < a₀ := hA ρ hρ
  let a := a₀ * c
  have ha : 0 < a := mul_pos ha₀ hc
  obtain ⟨b, _, γ, hγ, B, hB, V, hV, hMass⟩ := hPlane a ha
  refine ⟨γ*d,C*(hi^2*(B/(γ*d))),mul_pos hγ hd,by positivity,
    (fun f hf α w r => V f 0 hf Fin.elim0 α w r),fun f hf α => hV f 0 hf Fin.elim0 α,?_⟩
  intro G hscale hnorm hdet hs g ζ hg hζ w u W
  have hΔ : 0 < (packet7C3Parameters G).discriminant := hd.trans_le hdet
  have hu : ‖u‖ ≤ ‖g‖/d := by
    dsimp only [u]
    rw [norm_div, Complex.norm_of_nonneg hΔ.le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd hdet
  have huγ : ‖u‖ ≤ γ := hu.trans ((div_le_iff₀ hd).mpr hg)
  have hOrd :
      (∑' f, ENNReal.ofReal (a^f) * ∑' r : ℕ,
        ‖u^(r+1)‖ₑ * ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x
          ∂(W f α (r+1)).variation) ≤ ENNReal.ofReal (B/γ * ‖u‖) := by
    let S (f m r : ℕ) := if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight κ)
        (fun χ α => V f m hf χ α w r) else 0
    have hRow (f r : ℕ) :
        (∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(W f α r).variation) = S f 0 r := by
      by_cases hf : 2 ≤ f
      · have hχ : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
          ext χ
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subsingleton.elim χ Fin.elim0
        simp only [W,S,dite_eq_left hf,nativeUVFamilyMass,hχ,Finset.sum_singleton]
      · simp [W,S,hf]
    refine (ENNReal.tsum_le_tsum fun f => ?_).trans ((hMass w).2 u huγ)
    have hTerm (r : ℕ) :
        ‖u^(r+1)‖ₑ = ENNReal.ofReal (‖u‖^(r+1)) := by rw [← ofReal_norm, norm_pow]
    simp only [hRow,hTerm]
    simpa only [pow_zero,mul_one] using (ENNReal.le_tsum (f := fun m =>
      ENNReal.ofReal (a^f*b^m) * ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * S f m (r+1)) 0)
  have hZero (f : ℕ) (hf : f < 2) (α : Fin f → Bool × Bool) (r : ℕ) :
      W f α r = 0 := dite_eq_right (not_le.mpr hf)
  have hPin (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) (r : ℕ) :
      ∀ᵐ x ∂(W f α r).variation, x (.inl ⟨0, by omega⟩) = 0 := by
    obtain ⟨_,_,_,_,_,_,_,hpin⟩ := hV f 0 hf Fin.elim0 α
    simpa only [W,dite_eq_left hf] using hpin w r
  obtain ⟨hFinite,hZ,hF,hP,hBudget⟩ := packet7C3OrdinarySeed_of_orderMass W hZero hPin
    κ a hκ.le ha u _ ENNReal.ofReal_ne_top hOrd
  let ν f α := referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • W f α (r+1)) (hFinite f α)
  let N f α := (packet7C3SeedPhysicalFactor G f : ℂ) • ν f α
  let s := packet7InitialRadius G / 2
  have hs₀ : 0 < s := packet7C3PositionScale_pos G
  have hs' : s ∈ Icc lo hi := hK' hs
  have hFactor (f : ℕ) : 0 ≤ packet7C3SeedPhysicalFactor G f := by
    simp only [packet7C3SeedPhysicalFactor, hscale]
    positivity
  have hFactorBound (f : ℕ) : packet7C3SeedPhysicalFactor G f ≤ hi^2*c^f := by
    simp only [packet7C3SeedPhysicalFactor,hscale]
    exact mul_le_mul (pow_le_pow_left₀ hs₀.le hs'.2 _)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left
        (Real.sqrt_nonneg _) hlo hs'.1) _) (by positivity) (sq_nonneg hi)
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
      (∑' f, ENNReal.ofReal (a₀^f) *
        ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(N f α).variation) ≤
        ENNReal.ofReal (hi^2) * ENNReal.ofReal (B/γ * ‖u‖) := by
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
    rw [← ENNReal.ofReal_mul (pow_nonneg ha₀.le _), ← ENNReal.ofReal_mul (sq_nonneg hi)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ a₀^f * (hi^2*c^f) := mul_le_mul_of_nonneg_left (hFactorBound f) (pow_nonneg ha₀.le _)
      _ = _ := by simp only [a,mul_pow]; ring
  obtain ⟨hI,hNorm⟩ := Htrim ρ hρ G hscale hnorm N
    (fun α => by
      have hν₀ : ν 0 α = 0 := hZ 0 (by omega) α
      simp only [N, hν₀, smul_zero]) hNFin hNPin ζ hζ
  refine ⟨hFinite,hI,hNorm.trans ((mul_le_mul' le_rfl hNBudget).trans ?_)⟩
  rw [← ENNReal.ofReal_mul (sq_nonneg hi), ← ENNReal.ofReal_mul hC.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C * (hi^2 * (B/γ * (‖g‖/d))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (sq_nonneg hi)) hC.le
    _ = _ := by field_simp [hγ.ne', hd.ne']

/-- The same pinned coefficient family gives the iterated UV and volume
limits and a Taylor-trimmed lattice seed of norm linear in the physical
coupling. The compact width set, initial scale, position-map bound and
determinant floor are fixed before the chart (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3SampledOrdinarySeed_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (σ T d ρ : ℝ) (hσ : 0 < σ) (hT : 1 ≤ T) (hd : 0 < d) (hρ : 0 < ρ) :
    ∃ η R C : ℝ, 0 < η ∧ 0 < R ∧ 0 < C ∧
      ∃ (V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) →
        K → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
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
              VectorMeasure.etvDist (U w L r) (V f hf α w r) ≤ ε) ∧
            ∀ w r, ∀ᵐ x ∂(V f hf α w r).variation, x j = 0) ∧
        ∀ (G : AdaptedInfraredCutoffData), infraredScale G.shell 0 = σ →
          ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ T →
          d ≤ (packet7C3Parameters G).discriminant →
          ∀ hs : packet7InitialRadius G / 2 ∈ K,
          ∀ (g ζ : ℂ), ‖g‖ ≤ R → ‖ζ - 1‖ ≤ 1/2 →
          let w : K := ⟨packet7InitialRadius G / 2, hs⟩
          let u := g / ((packet7C3Parameters G).discriminant : ℂ)
          let W f α r := if hf : 2 ≤ f then V f hf α w r else 0
          ∃ (hfinite : ∀ f α, (∑' r : ℕ, (u^(r+1) • W f α (r+1)).variation univ) ≠ ⊤),
            let ν f α := (packet7C3SeedPhysicalFactor G f : ℂ) •
              referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • W f α (r+1)) (hfinite f α)
            let A := packet7C3SampledOrdinarySeed G ν ζ
            A.IsIrrelevant ∧ A.normAt η ρ σ ≤ ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨η, hη, H⟩ :=
    packet7C3SampledOrdinarySeed_withSpatialReserve_on_compact K hK hpos σ T d hσ hT hd
  obtain ⟨R, C, hR, hC, h⟩ := H ρ hρ
  exact ⟨η, R, C, hη, hR, hC, h⟩

end TiltedIsing.Impl.Reference
