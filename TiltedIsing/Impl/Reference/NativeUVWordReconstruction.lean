-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVWordFamily
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import Mathlib.Tactic

/-! # The signed marked UV interaction in the native shell at depth zero -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem nativeUVInteraction_limit_coord_zero
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (g : ℂ) (c L : ℝ) (w : ℤˣ) (H : Alg (irDim c L))
    (hUV : NativeUVInteractionLimit P χ v g c L w H)
    (S : Finset (Fin (4 * irDim c L))) (hS : ¬ (2 ≤ S.card ∧ Even S.card)) :
    (basis _).coord S H = 0 := by
  classical
  refine tendsto_nhds_unique (hUV.coefficients S) (tendsto_const_nhds.congr ?_)
  intro N
  by_cases h2 : 2 ≤ S.card
  · have hOdd : Odd S.card := Nat.not_even_iff_odd.mp (fun he => hS ⟨h2, he⟩)
    let Y := nativeUVInteractionInsertion P χ v g c L w N
    let b := gmt20NativeUVRadius N
    let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
      (partialWick (gmt20NativeUVCovariance P χ c L N))
    let X := substitute (gmt20NativeUVVertex P χ v g L N)
    let U := expTrunc X
    let J := substitute (gmt20NativeUVInsertion P χ L N w w)
    have hU : parityMap _ (U - 1) = U - 1 := by
      have hX : parityMap _ X = X := by
        unfold X substitute
        rw [parityMap_exteriorMap, parityMap_nativeUVVertex]
      rw [map_sub, map_one, parityMap_expTrunc hX]
    have hJ : parityMap _ J = J := by
      unfold J substitute
      rw [parityMap_exteriorMap]
      simp only [gmt20NativeUVInsertion, map_sum, map_smul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by
        split_ifs <;> simp [parityMap_phiMode]
    have hF (A : Alg (irDim b L)) : parityMap _ (F A) = F (parityMap _ A) := by
      simp only [F, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      unfold gmt20NativeRestrictModes
      rw [parityMap_exteriorMap, parityMap_partialWick]
    have hY : parityMap _ Y = Y := by
      apply parityMap_nativeLogInsertion (parityMap_nativeUVWeight P χ c v g L N)
      change parityMap _ (F ((U - 1) * J) - F (U - 1) * F J) = _
      have hp : parityMap _ (F ((U - 1) * J)) = F ((U - 1) * J) := by
        rw [hF, map_mul, hU, hJ]
      have hprod : parityMap _ (F (U - 1) * F J) = F (U - 1) * F J := by
        rw [map_mul, hF (U - 1), hU, hF J, hJ]
      rw [map_sub, hp, hprod]
    exact (coord_eq_zero_of_parity_of_odd hOdd hY).symm
  · exact (nativeUVInteraction_coord_eq_zero_of_card_lt_two P χ v g c L w N S
      (Nat.lt_of_not_ge h2)).symm

/-- At the selected chart width the actual interaction limit has a family
of marked incoming words of mass `O(‖g‖)`. One disc and one mass constant
work on all charts, and each bare word is identified by its signed UV cutoff limit. -/
theorem selectedNativeUVInteraction_signedWords_with_pinnedLimits_eventually
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ Metric.ball (0 : ℂ) d → ∀ w : ℤˣ, ∀ᶠ L : ℝ in atTop,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T := (c/2)*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      ∃ (H : Alg (irDim c L)) (μ : ∀ l : NativeUVMarkedIndex,
          VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ),
        NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g c L w H ∧
        nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1 (fun _ _ => []) μ
          ≤ ENNReal.ofReal (C*‖g‖) ∧
        let Y (l : NativeUVMarkedIndex) := nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l)
        (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
          (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u H)) ∧
          ∃ V : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin f → Bool × Bool) → ℕ →
              VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ,
            μ = nativeUVMarkedMeasure (g / ((packet7C3Parameters D).discriminant : ℂ))
              (((c/2 * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹) V ∧
            ∀ f hf β r (top : NativeUVC3TopDilation),
              Tendsto (fun M => VectorMeasure.etvDist (V f hf β r)
                (nativeUVC3TopCoefficient T (c/2) Fact.out (packet7C3_selectedTopCarrier D).1
                  top 0 M r (fun _ : Fin 1 => decide (w = 1)) β (.inr 0))) atTop (𝓝 0) := by
  let x := s.val / (4 * (1 + b * s.val))
  have hx : 0 < x := by unfold x; positivity [s.property, P.hb]
  let K := Set.Icc x (1/2)
  have hpos : K ⊆ Set.Ioi 0 := fun _ hz => hx.trans_le hz.1
  obtain ⟨η, d₀, C₀, hη, hd₀, hC₀, hMass⟩ :=
    nativeUV_markedPeriodMass_on_compact K isCompact_Icc hpos ρ hρ
  obtain ⟨γ, hγ, hRead⟩ :=
    nativeUVInteraction_coord_hasSum_of_pinnedLimits K isCompact_Icc hpos
  obtain ⟨ε, hε, hVac⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K isCompact_Icc hpos
  obtain ⟨r, hr, hLimit⟩ := selectedNativeUVInteractionLimit_eventually P
  let κ := η/2
  let d := min r (s.val^2 * min d₀ (min γ (ε/2)))
  let C := (x*s.val)⁻¹ * (C₀ / s.val^2)
  refine ⟨κ, d, C, half_pos hη, lt_min hr (mul_pos (pow_pos s.property _) (lt_min hd₀ (lt_min hγ (half_pos hε)))), by positivity [s.property], ?_⟩
  intro i g hg w
  let D := packet7C3SelectedChart P i
  let c := packet7InitialRadius D
  let p := packet7C3Parameters D
  let σ := c/2
  have hWidth : σ ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hΔ : s.val^2 ≤ p.discriminant :=
    p.sqrtDisc_sq ▸ pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2
  have hnorm : ‖(p.discriminant : ℂ)‖ = p.discriminant :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg p.discriminant_pos.le)
  let z := g / (p.discriminant : ℂ)
  have hz : ‖z‖ < min d₀ (min γ (ε/2)) := by
    change ‖g / (p.discriminant : ℂ)‖ < _
    rw [norm_div, hnorm]
    apply (div_lt_iff₀ p.discriminant_pos).mpr
    calc
      ‖g‖ < s.val^2 * min d₀ (min γ (ε/2)) :=
        (mem_ball_zero_iff.mp hg).trans_le (min_le_right _ _)
      _ ≤ p.discriminant * min d₀ (min γ (ε/2)) :=
        mul_le_mul_of_nonneg_right hΔ (lt_min hd₀ (lt_min hγ (half_pos hε))).le
      _ = _ := mul_comm _ _
  have hzg : ‖z‖ ≤ ‖g‖ / s.val^2 := by
    change ‖g / (p.discriminant : ℂ)‖ ≤ _
    rw [norm_div, hnorm]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity [s.property]) hΔ
  have hg' : g ∈ Metric.ball (0 : ℂ) r :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hg).trans_le (min_le_left _ _))
  obtain ⟨hσ, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  filter_upwards [hLimit i g hg' w, eventually_ge_atTop σ⁻¹, eventually_gt_atTop (0 : ℝ)] with
    L ⟨H,hH⟩ hLs hL
  intro D' c' T a _ _
  have hSide : 1 ≤ σ*L := by
    rw [inv_eq_one_div] at hLs
    simpa only [mul_comm] using (div_le_iff₀ hσ).mp hLs
  let ω := fun _ : Fin 1 => decide (w = 1)
  let q : ℂ := ((σ*p.sqrtDisc : ℝ) : ℂ)⁻¹
  have hVac' : ∀ᶠ M : ℕ in atTop, ∀ t ∈ Metric.closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight p packet7C3UVProfile c packet7Gaussian
        (t*g) L ((M : ℤ)+k+1)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    intro t ht
    rw [packet7C3WardUVVacuum_eq_transported D L hL k hσ hk top M hM (htop L hL M)]
    apply hVac ⟨σ,hWidth⟩ T (mul_pos hσ hL) hSide top M _
    change ‖(t*g) / (p.discriminant : ℂ)‖ ≤ ε
    rw [mul_div_assoc, norm_mul]
    have hzε := hz.trans_le ((min_le_right d₀ _).trans (min_le_right γ _))
    have ht' := mem_closedBall_zero_iff.mp ht
    nlinarith only [mul_le_mul ht' hzε.le (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 3/2), hε]
  obtain ⟨U, hLim, hBudget⟩ := hMass ⟨σ,hWidth⟩ T (mul_pos hσ hL) hSide
  let V f hf β r := U f hf ω β r
  have hEtv f hf β r : Tendsto (fun M : ℕ =>
      VectorMeasure.etvDist (V f hf β (r+1))
        (nativeUVC3TopCoefficient T σ (mul_pos hσ hL) hσ top 0 M (r+1) ω β (.inr 0)))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hLim f hf ω β (r+1) top) (fun _ => zero_le)
    intro M
    change (V f hf β (r+1) - nativeUVC3TopCoefficient T σ (mul_pos hσ hL) hσ
      top 0 M (r+1) ω β (.inr 0)).variation univ ≤ _
    rw [← lintegral_one (μ := (V f hf β (r+1) -
      nativeUVC3TopCoefficient T σ (mul_pos hσ hL) hσ top 0 M (r+1) ω β (.inr 0)).variation)]
    exact lintegral_mono fun _ => nativeUVWeight_one_le η hη.le _
  let finite f hf β r : IsFiniteMeasure (V f hf β (r+1)).variation := by
    obtain ⟨M, hM⟩ := ((hEtv f hf β r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    let nonemptyVertices : Nonempty (Fin ((r+1)+1)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds σ 0 hσ le_rfl
    let A := nativeUVC3TopCoefficient T σ (mul_pos hσ hL) hσ top 0 M (r+1) ω β (.inr 0)
    have hA : IsFiniteMeasure A.variation :=
      topCoefficient_finiteVariation T (mul_pos hσ hL) σ hσ
        (Hpot T (mul_pos hσ hL) hSide).continuous top 0 M ω β (.inr 0)
    exact finiteVariation_of_etvDist_lt_top _ A hM
  have hMass' := nativeUVMarkedMeasure_mass_le T κ ρ (half_pos hη).le z q V
  have hBudget' := hBudget z (hz.le.trans (min_le_left _ _))
  have hq : ‖q‖ₑ ≤ ENNReal.ofReal (x*s.val)⁻¹ := by
    have hq' : ‖q‖ = (σ*p.sqrtDisc)⁻¹ := by
      change ‖((σ*p.sqrtDisc : ℝ) : ℂ)⁻¹‖ = _
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hσ p.sqrtDisc_pos).le]
    rw [← ofReal_norm, hq']
    exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (mul_pos hσ p.sqrtDisc_pos)
      (mul_pos hx s.property)).mpr (mul_le_mul hWidth.1
        (packet7C3SelectedChart_sqrtDisc_ge P i) s.property.le hσ.le))
  have hBound : nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1
      (fun _ _ => []) (nativeUVMarkedMeasure z q V) ≤ ENNReal.ofReal (C*‖g‖) := by
    refine hMass'.trans ?_
    have he : 2*κ = η := by dsimp [κ]; ring
    rw [he]
    refine (mul_le_mul' hq (le_trans ?_ hBudget')).trans ?_
    · apply ENNReal.tsum_le_tsum
      intro r
      apply mul_le_mul' le_rfl
      apply ENNReal.tsum_le_tsum
      intro f
      split_ifs with hf
      · apply mul_le_mul' le_rfl
        exact Finset.single_le_sum (f := fun χ => ∑ β, ∫⁻ y,
          nativeUVWeight η (referenceUV_toSquareTorus T ∘ y) ∂(U f hf χ β (r+1)).variation)
          (fun _ _ => zero_le) (Finset.mem_univ ω)
      · rfl
    · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hx s.property).le)]
      apply ENNReal.ofReal_le_ofReal
      unfold C
      calc
        _ ≤ (x*s.val)⁻¹ * (C₀ * (‖g‖ / s.val^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzg hC₀.le)
            (inv_nonneg.mpr (mul_pos hx s.property).le)
        _ = _ := by ring
  let word (l : NativeUVMarkedIndex) := nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (nativeUVMarkedMeasure z q V l)
  have hBoth : (∀ u, Summable (fun l => ‖(basis _).coord u (word l)‖)) ∧
      (∀ u, HasSum (fun l => (basis _).coord u (word l)) ((basis _).coord u H)) := by
    refine nativeUVMarkedMeasure_hasSum_of_orders c L T κ ρ (half_pos hη).le hρ a z q V H
      (hBound.trans_lt ENNReal.ofReal_lt_top) ?_ ?_
    · intro u hu
      have h := hRead D hWidth L hL hσ hSide k hk top (htop L hL) g
        (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))) w H hH hVac' u hu.1
        (fun β r => V u.card hu β (r+1)) (fun β r => finite u.card hu β r)
        (fun β r => hEtv u.card hu β r)
      change HasSum (fun r : ℕ => (z^(r+1) * ((σ*p.sqrtDisc : ℝ) : ℂ)⁻¹) *
          ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T a u β (fun _ : Fin 1 => fun _ => 1) y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (V u.card hu β (r+1))])
        ((basis _).coord u H)
      rw [← nativeUVInteraction_pinnedFactor_eq σ L p.sqrtDisc hσ hL p.sqrtDisc_pos]
      exact h
    · exact nativeUVInteraction_limit_coord_zero p packet7C3UVProfile packet7Gaussian g c L w H hH

  refine ⟨H, nativeUVMarkedMeasure z q V, hH, hBound, hBoth.1, hBoth.2, V, rfl, ?_⟩
  intro f hf β r top'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hLim f hf ω β r top') (fun _ => zero_le) (fun M => ?_)
  unfold VectorMeasure.etvDist
  rw [← lintegral_one]
  exact lintegral_mono fun _ => nativeUVWeight_one_le η hη.le _

/-- The marked signed words reconstruct the actual finite-period UV
interaction on a common coupling disc. -/
theorem selectedNativeUVInteraction_signedWords_eventually
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ Metric.ball (0 : ℂ) d → ∀ w : ℤˣ, ∀ᶠ L : ℝ in atTop,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T := (c/2)*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      ∃ (H : Alg (irDim c L)) (μ : ∀ l : NativeUVMarkedIndex,
          VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ),
        NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g c L w H ∧
        nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1 (fun _ _ => []) μ
          ≤ ENNReal.ofReal (C*‖g‖) ∧
        let Y (l : NativeUVMarkedIndex) := nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l)
        (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
          (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u H)) := by
  obtain ⟨κ, d, C, hκ, hd, hC, h⟩ :=
    selectedNativeUVInteraction_signedWords_with_pinnedLimits_eventually P ρ hρ
  refine ⟨κ, d, C, hκ, hd, hC, ?_⟩
  intro i g hg w
  filter_upwards [h i g hg w] with L hL
  intro D c T a _ _
  obtain ⟨H, μ, hUV, hMass, hSum, hReads, _⟩ := hL
  exact ⟨H, μ, hUV, hMass, hSum, hReads⟩

end TiltedIsing.Impl.Reference.Packet7R1
