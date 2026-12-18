-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVProbeSeries
import all TiltedIsing.Impl.Reference.NativeUVWordReconstruction
import TiltedIsing.Impl.Reference.NativeUVTwoLegLimit
import TiltedIsing.Impl.Reference.NativeSourceSymmetry
import TiltedIsing.Impl.Reference.NativeUVProbeBound
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import all TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # The fixed-chart large-period limit of the raw UV density probe -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The raw UV probe and interaction limit on the same complex disc, with
the radius and bound uniform over the selected member. -/
theorem selectedNativeUVInteraction_probe_tendsto_uniform
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧
    ∀ i : W.weights × DressedSourceParameter s.val b,
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    ∀ g ∈ Metric.ball (0 : ℂ) d, ∀ w : ℤˣ,
      ∃ (H : (L : ℝ) → Alg (irDim c L)) (p : ℂ),
        (∀ᶠ L : ℝ in atTop, NativeUVInteractionLimit (packet7C3Parameters D)
          packet7C3UVProfile packet7Gaussian g c L w (H L)) ∧
        Tendsto (fun L => nativeSourceProbe c L (0, 0) w w (H L)) atTop (𝓝 p) ∧
        ‖p‖ ≤ A * ‖g‖ := by
  classical
  let K := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : 0 < s.val / (4 * (1 + b * s.val)) :=
    div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hK : K ⊆ Ioi 0 := fun _ h => hpos.trans_le h.1
  obtain ⟨κ, R, C, hκ, hR, hC, hMass⟩ :=
    nativeUV_markedPeriodMass_on_compact K isCompact_Icc hK 1 zero_lt_one
  obtain ⟨γ, hγ, hRead⟩ := nativeUVInteraction_coord_hasSum_of_pinnedLimits K isCompact_Icc hK
  obtain ⟨ε, hε, hVac⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K isCompact_Icc hK
  obtain ⟨d₀, A, hd₀, hA, hBound⟩ := selectedNativeUVInteraction_eventually_probe_le_uniform P
  let d := min d₀ (s.val^2 * min R (min γ (ε/2)))
  have hs : 0 < s.val^2 := pow_pos s.property 2
  refine ⟨d, A, lt_min hd₀ (mul_pos hs (lt_min hR (lt_min hγ (half_pos hε)))), hA, ?_⟩
  intro i D c g hg w
  let σ := c / 2
  let p := packet7C3Parameters D
  have hc : 0 < c := packet7InitialRadius_pos D
  have hσ : 0 < σ := half_pos hc
  have hWidth : σ ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let width : K := ⟨σ, hWidth⟩
  obtain ⟨hσ', k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  let Δ : ℂ := p.discriminant
  let z := g/Δ
  have hz : ‖z‖ < min R (min γ (ε/2)) :=
    (norm_selected_div_discriminant_le P i g).trans_lt
      ((div_lt_iff₀ hs).mpr ((mem_ball_zero_iff.mp hg).trans_le
        (by simpa only [mul_comm] using (min_le_right d₀ (s.val^2 * min R (min γ (ε/2)))))))
  let χ : Fin 1 → Bool := fun _ => decide (w = 1)
  let a : ℂ := (Real.sqrt (σ^3*p.sqrtDisc) : ℂ)⁻¹
  let q : ℂ := ((σ*p.sqrtDisc : ℝ) : ℂ)⁻¹
  let period (L : ℝ) : Ici (1 : ℝ) := ⟨max 1 (σ*L), le_max_left _ _⟩
  have hPeriod : Tendsto period atTop atTop := tendsto_Ici_atTop.mpr
    (tendsto_atTop_mono (fun L => le_max_right (1 : ℝ) (σ*L))
      (tendsto_id.const_mul_atTop hσ))
  have hFamily (T : Ici (1 : ℝ)) :=
    letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    hMass width T (zero_lt_one.trans_le T.property) T.property
  choose U hCut hMass' using hFamily
  have hCut' (T : Ici (1 : ℝ)) (f : ℕ) (hf : 2 ≤ f ∧ Even f)
      (β : Fin f → Bool × Bool) (r : ℕ) :
      let hp : 0 < T.val := zero_lt_one.trans_le T.property
      letI : Fact (0 < T.val) := ⟨hp⟩
      Tendsto (fun M => VectorMeasure.etvDist (U T f hf χ β r)
        (nativeUVC3TopCoefficient T σ hp hσ top 0 M r χ β (.inr 0))) atTop (𝓝 0) := by
    dsimp only
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hCut T f hf χ β r top) (fun _ => zero_le) (fun M => ?_)
    unfold VectorMeasure.etvDist
    rw [← lintegral_one]
    exact lintegral_mono fun _ => nativeUVWeight_one_le κ hκ.le _
  let finite (T : Ici (1 : ℝ)) (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool)
      (r : ℕ) : IsFiniteMeasure (U T f hf χ β (r+1)).variation := by
    let hT : 0 < T.val := zero_lt_one.trans_le T.property
    letI : Fact (0 < T.val) := ⟨hT⟩
    obtain ⟨M, hM⟩ := ((hCut' T f hf β (r+1)).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds σ 0 hσ le_rfl
    let B := nativeUVC3TopCoefficient T σ hT hσ top 0 M (r+1) χ β (.inr 0)
    letI : Nonempty (Fin ((r+1)+1)) := ⟨⟨0, by omega⟩⟩
    letI : IsFiniteMeasure B.variation :=
      topCoefficient_finiteVariation T hT σ hσ (hPot T hT T.property).continuous top 0 M χ β (.inr 0)
    exact finiteVariation_of_etvDist_lt_top _ B hM
  let U₂ (L : ℝ) (r : ℕ) (β : Fin 2 → Bool × Bool) := U (period L) 2 (by decide) χ β (r+1)
  have hPlane (r : ℕ) (β : Fin 2 → Bool × Bool) :=
    nativeUVMarkedTwoLeg_tendsto_of_cutoffLimits K isCompact_Icc hK top width χ β
      (r+1) (fun T => U T 2 (by decide) χ β (r+1)) (fun T => hCut' T 2 (by decide) β (r+1))
  choose V hV using hPlane
  have hvar (r : ℕ) (β : Fin 2 → Bool × Bool) :
      Tendsto (fun L => VectorMeasure.etvDist (U₂ L r β) (V r β)) atTop (𝓝 0) :=
    (hV r β).comp hPeriod
  let finiteU₂ (L : ℝ) (r : ℕ) (β : Fin 2 → Bool × Bool) :
      IsFiniteMeasure (U₂ L r β).variation := finite (period L) 2 (by decide) β r
  let finiteV (r : ℕ) (β : Fin 2 → Bool × Bool) : IsFiniteMeasure (V r β).variation := by
    obtain ⟨L, hL⟩ := ((hvar r β).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    exact finiteVariation_of_etvDist_lt_top _ (U₂ L r β)
      (by rwa [VectorMeasure.etvDist_comm])
  have hdom (L : ℝ) (r : ℕ) (β : Fin 2 → Bool × Bool) :
      R^(r+1) * (U₂ L r β).variation.real univ ≤ C * R := by
    let T := period L
    letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    have hBudget := hMass' T (R : ℂ) (by simpa [abs_of_pos hR])
    have hterm := (ENNReal.le_tsum r).trans hBudget
    rw [Complex.norm_real, Real.norm_of_nonneg hR.le] at hterm
    simp only [one_pow, ENNReal.ofReal_one, one_mul] at hterm
    have hOne : (U₂ L r β).variation univ ≤
        ∫⁻ y, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ y) ∂(U₂ L r β).variation := by
      rw [← lintegral_one]
      exact lintegral_mono fun _ => nativeUVWeight_one_le κ hκ.le _
    have hm := (ENNReal.le_tsum (f := fun f : ℕ => if hf : 2 ≤ f ∧ Even f then
      ENNReal.ofReal ((1 : ℝ)^f) * ∑ χ', ∑ α,
        ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x) ∂(U T f hf χ' α (r+1)).variation
      else 0) 2)
    simp only [dif_pos (show 2 ≤ 2 ∧ Even 2 by decide), one_pow, ENNReal.ofReal_one, one_mul] at hm
    let M (χ' : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :=
      ∫⁻ y, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ y) ∂(U T 2 (by decide) χ' α (r+1)).variation
    have hsum := ((Finset.single_le_sum (f := M χ) (fun _ _ => zero_le) (Finset.mem_univ β)).trans
      (Finset.single_le_sum (f := fun χ' => ∑ α, M χ' α) (fun _ _ => zero_le)
        (Finset.mem_univ χ))).trans hm
    have h := (mul_le_mul' le_rfl (hOne.trans hsum)).trans hterm
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * R)).mp
    rw [ENNReal.ofReal_mul (by positivity), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact h
  let F (L : ℝ) := ∑' r : ℕ, z^(r+1) * ∑ β, ∫ᵛ y, nativeUVLowestModeTest (period L) w β y
    ∂[ContinuousLinearMap.mul ℝ ℂ; U₂ L r β]
  let Fplane := ∑' r : ℕ, z^(r+1) * ∑ β, ∫ᵛ y, nativeUVLowestModeTest 0 w β y
    ∂[ContinuousLinearMap.mul ℝ ℂ; V r β]
  have hF : Tendsto F atTop (𝓝 Fplane) :=
    nativeUVLowestModeSeries_tendsto_of_variation (fun L => (period L).val)
      (tendsto_Ici_atTop.mp hPeriod)
      w U₂ V hvar z R (C*R) hR (hz.trans_le (min_le_left _ _))
      (Eventually.of_forall hdom)
  let K₀ := ((σ : ℂ)⁻¹)^2 * a⁻¹^2 * q
  have hg' : g ∈ Metric.ball (0 : ℂ) d₀ :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hg).trans_le (min_le_left _ _))
  have hmesh : Tendsto (fun L : ℝ => 2 * (Real.pi / L)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun L : ℝ => Real.pi / L) atTop (𝓝 0)).pow 2).const_mul 2
  have hEventually : ∀ᶠ L : ℝ in atTop, ∃ H,
      NativeUVInteractionLimit p packet7C3UVProfile packet7Gaussian g c L w H ∧
        ‖nativeSourceProbe c L (0, 0) w w H‖ ≤ A * ‖g‖ ∧
        nativeSourceProbe c L (0, 0) w w H = K₀ * F L := by
    filter_upwards [hBound i g hg' w, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop σ⁻¹,
      hmesh.eventually (gt_mem_nhds (sq_pos_of_pos hc))] with L ⟨H,hUV,hB⟩ hL hSide hmesh'
    refine ⟨H, hUV, hB, ?_⟩
    have hSide' : 1 ≤ σ*L := by
      rw [inv_eq_one_div] at hSide
      simpa only [mul_comm] using (div_le_iff₀ hσ).mp hSide
    have hp : period L = ⟨σ*L,hSide'⟩ := Subtype.ext (max_eq_right hSide')
    have hn := minimalModes_mem c hL hc hmesh' (0, 0) (Or.inl rfl)
    rw [show F L = ∑' r : ℕ, z^(r+1) * ∑ β, ∫ᵛ y,
      nativeUVLowestModeTest (σ*L) w β y ∂[ContinuousLinearMap.mul ℝ ℂ;
        U ⟨σ*L,hSide'⟩ 2 (by decide) χ β (r+1)] by simp only [F, U₂, hp]]
    let T : Ici (1 : ℝ) := ⟨σ*L,hSide'⟩
    letI : Fact (0 < σ*L) := ⟨mul_pos hσ hL⟩
    letI : Fact (0 < (1 : ℝ)*(σ*L)) := ⟨by simpa using mul_pos hσ hL⟩
    let U' f hf β r := U T f hf χ β r
    let finite' (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) (r : ℕ) :
        IsFiniteMeasure (U' f hf β (r+1)).variation := finite T f hf β r
    have hVac' : ∀ᶠ M : ℕ in atTop, ∀ t ∈ Metric.closedBall (0 : ℂ) (3/2 : ℝ),
        scalarPart (gmt20NativeUVWeight p packet7C3UVProfile c packet7Gaussian
          (t*g) L ((M : ℤ)+k+1)) ≠ 0 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      intro t ht
      rw [packet7C3WardUVVacuum_eq_transported D L hL k hσ hk top M hM (htop L hL M)]
      apply hVac width (σ*L) (mul_pos hσ hL) hSide' top M _
      change ‖(t*g) / Δ‖ ≤ ε
      rw [mul_div_assoc, norm_mul]
      have hzε := hz.trans_le ((min_le_right R _).trans (min_le_right γ _))
      have ht' := mem_closedBall_zero_iff.mp ht
      nlinarith only [mul_le_mul ht' hzε.le (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 3/2), hε]
    have hMassU := nativeUVMarkedMeasure_mass_le (σ*L) (κ/2) 1 (div_nonneg hκ.le (by norm_num)) z q U'
    have hM' : nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) (σ*L)
        (κ/2) 1 1 1 (fun _ _ => []) (nativeUVMarkedMeasure z q U') < ⊤ := by
      refine hMassU.trans_lt ?_
      rw [show 2*(κ/2) = κ by ring]
      rw [← ofReal_norm]
      apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      refine lt_of_le_of_lt (b := ENNReal.ofReal (C*‖z‖)) ?_ ENNReal.ofReal_lt_top
      refine le_trans ?_ (hMass' T z (hz.le.trans (min_le_left _ _)))
      apply ENNReal.tsum_le_tsum
      intro r
      apply mul_le_mul' le_rfl
      apply ENNReal.tsum_le_tsum
      intro f
      split_ifs with hf
      · apply mul_le_mul' le_rfl
        exact Finset.single_le_sum (f := fun χ' => ∑ β, ∫⁻ y,
          nativeUVWeight κ (referenceUV_toSquareTorus T ∘ y) ∂(U T f hf χ' β (r+1)).variation)
          (fun _ _ => zero_le) (Finset.mem_univ χ)
      · rfl
    have hh := nativeUVMarkedMeasure_hasSum_of_orders c L (σ*L) (κ/2) 1 (div_nonneg hκ.le (by norm_num))
      zero_lt_one a z q U' H hM' (fun u hu => ?_) (fun u hu =>
        nativeUVInteraction_limit_coord_zero p packet7C3UVProfile packet7Gaussian g c L w H hUV u hu)
    · have hr := nativeUVRawProbe_eq_twoLegSeries_of_coordinates D L (σ*L) hn w a z q U' H hh.2
      rw [hr, ← tsum_mul_left]
      apply tsum_congr
      intro r
      have hratio : (L : ℂ) / ((σ*L : ℝ) : ℂ) = (σ : ℂ)⁻¹ := by
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hL.ne', Complex.ofReal_ne_zero.mpr hσ.ne']
      rw [hratio]
      dsimp only [K₀, U', T]
      ring
    · have h := hRead D hWidth L hL hσ hSide' k hk top (htop L hL) g
        (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))) w H hUV hVac'
        u hu.1 (fun β r => U' u.card hu β (r+1))
        (fun β r => finite' u.card hu β r) (fun β r => hCut' T u.card hu β (r+1))
      dsimp only [q]
      rw [← nativeUVInteraction_pinnedFactor_eq σ L p.sqrtDisc hσ hL p.sqrtDisc_pos]
      exact h
  let H (L : ℝ) := if h : ∃ H,
      NativeUVInteractionLimit p packet7C3UVProfile packet7Gaussian g c L w H ∧
        ‖nativeSourceProbe c L (0, 0) w w H‖ ≤ A * ‖g‖ ∧
        nativeSourceProbe c L (0, 0) w w H = K₀ * F L then h.choose else 0
  have hH : ∀ᶠ L in atTop,
      NativeUVInteractionLimit p packet7C3UVProfile packet7Gaussian g c L w (H L) ∧
        ‖nativeSourceProbe c L (0, 0) w w (H L)‖ ≤ A * ‖g‖ ∧
        nativeSourceProbe c L (0, 0) w w (H L) = K₀ * F L :=
    hEventually.mono fun L hL => by
      have hh := hL.choose_spec
      simpa only [H, dif_pos hL] using hh
  have hp : Tendsto (fun L => nativeSourceProbe c L (0, 0) w w (H L)) atTop (𝓝 (K₀*Fplane)) :=
    (hF.const_mul K₀).congr' (hH.mono fun _ h => h.2.2.symm)
  exact ⟨H, K₀*Fplane, hH.mono fun _ h => h.1, hp,
    le_of_tendsto hp.norm (hH.mono fun _ h => h.2.1)⟩

/-- The raw UV probe and interaction limit on the same complex disc, with
one bound for the signed probe limit. -/
theorem selectedNativeUVInteraction_probe_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ g ∈ Metric.ball (0 : ℂ) d, ∀ w : ℤˣ,
      ∃ (H : (L : ℝ) → Alg (irDim c L)) (p : ℂ),
        (∀ᶠ L : ℝ in atTop, NativeUVInteractionLimit (packet7C3Parameters D)
          packet7C3UVProfile packet7Gaussian g c L w (H L)) ∧
        Tendsto (fun L => nativeSourceProbe c L (0, 0) w w (H L)) atTop (𝓝 p) ∧
        ‖p‖ ≤ A * ‖g‖ := by
  obtain ⟨d, A, hd, hA, h⟩ := selectedNativeUVInteraction_probe_tendsto_uniform P
  exact ⟨d, A, hd, hA, h i⟩

end TiltedIsing.Impl.Reference.Packet7R1
