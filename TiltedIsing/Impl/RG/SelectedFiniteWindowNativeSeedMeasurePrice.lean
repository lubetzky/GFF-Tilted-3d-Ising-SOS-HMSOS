-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeSeedMeasureLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedSteinerWords
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import all TiltedIsing.Impl.Reference.SelectedUVStart

/-! # A common seed price after physical exhaustion -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open TwoRun.PlaneContract

/-- Read a native seed on the auxiliary compensated word index. -/
@[expose] def nativeSeedOnAuxiliaryWords
    (V : ∀ p, VM (nativeCenteredZeroDegree p) 0) (q : AuxiliaryCompensatedWord) :
    VM (auxiliaryCompensatedDegree q) 0 :=
  cast (congrArg (fun f => VM f 0)
    (nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv q))
    (V (auxiliaryCompensatedWordNativeEquiv q))

/-- After physical cutoff and period removal the actual compensated seed
keeps the same calibrated price for every auxiliary evaluation period. -/
theorem selectedFiniteWindowNativeSeed_auxiliaryPeriodPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (A B : ℝ) (hA : 1 ≤ A) (hB : 0 < B) :
    ∃ κ > 0, ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let z := nativeStepRatio D (g : ℂ) 0
      let Q := packet7C3Parameters D
      let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
      ∃ M : AuxiliaryCompensatedWord → ℝ≥0∞,
        (∑' q, M q) < ⊤ ∧ ENNReal.ofReal B * (∑' q, M q) ≤ 2⁻¹ ∧
        ∀ (U V : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0),
          (∀ f hf β, OrdinaryUVSeedOrderLimits t (packet7InitialRadius_half_pos D)
            f hf β (U f hf β) (V f hf β)) →
          ∀ (T : ℝ) [Fact (0 < T)] (q : AuxiliaryCompensatedWord),
            let F := nativeSeedOnAuxiliaryWords (nativeCenteredZeroMeasure z
              ((g : ℂ)/(Q.discriminant : ℂ)) U (nativeCenteredC3KineticCoefficient Q t T 0 z a)) q
            ENNReal.ofReal (A^(auxiliaryCompensatedDegree q)) *
              (∫⁻ y, referenceUV_torusSteinerWeight T κ y ∂F.variation) ≤ M q := by
  obtain ⟨κ,hκ,d,hd,H⟩ := selectedFiniteWindowCalibratedOrdinarySteinerMass P A B hA hB
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨γ,hγ,hRatio⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K isCompact_Icc hpos
  refine ⟨κ,hκ,min d (γ*s.val^2),lt_min hd (mul_pos hγ (pow_pos s.property _)),?_⟩
  intro i g hg D t z Q a
  obtain ⟨M,hM,hSmall,hTail⟩ := H i g (hg.trans_le (min_le_left _ _))
  have hg' : ‖(g : ℂ)/(Q.discriminant : ℂ)‖ < γ := by
    refine (norm_selected_div_discriminant_le P i (g : ℂ)).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs, div_lt_iff₀ (pow_pos s.property _)]
    exact hg.trans_le (min_le_right _ _)
  let S := {L : ℝ // max 1 t⁻¹ ≤ L}
  let l := (atTop : Filter S).curry (atTop : Filter ℕ)
  let w (x : S × ℕ) : Window :=
    ⟨D,x.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans x.1.property),x.2⟩
  let : Nonempty S := ⟨⟨_,le_rfl⟩⟩
  let : IsDirectedOrder S := ⟨fun x y =>
    ⟨⟨max x.val y.val,x.property.trans (le_max_left _ _)⟩,le_max_left _ _,le_max_right _ _⟩⟩
  let : l.NeBot := by
    apply Filter.neBot_iff.2
    intro he
    have hh : ∀ᶠ _ : S × ℕ in l, False := by rw [he]; simp
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  have hL : Tendsto (Subtype.val : S → ℝ) atTop atTop := by
    apply tendsto_atTop.mpr
    intro L
    exact (eventually_ge_atTop (⟨max (max 1 t⁻¹) L,le_max_left _ _⟩ : S)).mono
      fun _ h => (le_max_right _ _).trans h
  have hZ : Tendsto (fun x : S × ℕ => zAt (w x) g 0) l (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    apply eventually_curry_iff.mpr
    filter_upwards [hL.eventually (hRatio D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
      g hg' ε hε)] with L h
    simpa only [dist_eq_norm, w] using h (w (L,0)).pos
  refine ⟨M,hM,hSmall,?_⟩
  intro U V hNative T hT q F
  have hBound : ∀ᶠ x : S × ℕ in l, ‖zAt (w x) g 0‖ ≤ 1/2 ∧
      ∀ p, ENNReal.ofReal (A^(auxiliaryCompensatedDegree p)) *
        (∫⁻ y, referenceUV_torusSteinerWeight T κ y
          ∂(auxiliaryCompensatedMeasure (w x) g T (zAt (w x) g 0) p).variation) ≤ M p := by
    apply eventually_curry_iff.mpr
    filter_upwards [hL.eventually hTail] with L h
    exact (h (w (L,0)).pos).mono fun _ hN => hN T
  have hz : ‖z‖ ≤ 1/2 := le_of_tendsto hZ.norm (hBound.mono fun _ h => h.1)
  have hζ : 1 + z ≠ 0 := by
    intro he
    have h := congrArg norm (eq_neg_of_add_eq_zero_right he)
    simp only [norm_neg, norm_one] at h
    linarith
  let Y (x : S × ℕ) := auxiliaryCompensatedMeasure (w x) g T (zAt (w x) g 0) q
  have hVar : Tendsto (fun x => (Y x - F).variation univ) l (𝓝 0) :=
    finiteWindow_auxiliaryCompensatedMeasure_tendsto_native_of_seedCutoffLimits
      D g z hζ U V hNative hZ T q
  let : Nonempty (Slots (auxiliaryCompensatedDegree q) 0) := ⟨.inl ⟨0,by
    cases q <;> simp [auxiliaryCompensatedDegree]⟩⟩
  obtain ⟨C,_,hC⟩ := referencePlanar_torusSteinerWeight_bounded T κ
    (I := Slots (auxiliaryCompensatedDegree q) 0)
  let c := ENNReal.ofReal (A^(auxiliaryCompensatedDegree q))
  have hDiff : Tendsto (fun x => c * (∫⁻ y, referenceUV_torusSteinerWeight T κ y
      ∂(Y x - F).variation)) l (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul hVar
      (a := ENNReal.ofReal C) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hh
    have hh' := ENNReal.Tendsto.const_mul hh (a := c) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hh'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh'
      (fun _ => bot_le) fun x => mul_le_mul' le_rfl ?_
    exact (lintegral_mono hC).trans_eq (lintegral_const _)
  have h := (tendsto_const_nhds (x := M q)).add hDiff
  rw [add_zero] at h
  apply ge_of_tendsto h
  filter_upwards [hBound] with x hx
  have hv : F.variation ≤ (Y x).variation + (Y x - F).variation := by
    have H := VectorMeasure.variation_sub_le (μ := Y x) (ν := Y x - F)
    rwa [sub_sub_cancel] at H
  refine (mul_le_mul' le_rfl (lintegral_mono' hv le_rfl)).trans ?_
  rw [lintegral_add_measure, mul_add]
  exact add_le_add (hx.2 q) le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
