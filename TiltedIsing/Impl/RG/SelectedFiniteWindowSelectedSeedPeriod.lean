-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeSeedGroupedPeriod
import TiltedIsing.Impl.RG.SelectedFiniteWindowLinearSteinerSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import all TiltedIsing.Impl.Reference.SelectedUVStart

/-! # The real-period passage of the fixed-period ordinary seed limits -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem weightedSeedSectionLimits_tendsto {I X : Type*} [MeasurableSpace X]
    {l : Filter I} (W : X → ℝ≥0∞)
    (U : I × ℕ → VectorMeasure X ℂ) (V : I → VectorMeasure X ℂ) (Y : VectorMeasure X ℂ)
    (hCut : ∀ᶠ i in l, Tendsto (fun N => ∫⁻ x, W x ∂(U (i,N)-V i).variation)
      atTop (𝓝 0))
    (hJoint : Tendsto (fun p => ∫⁻ x, W x ∂(U p-Y).variation) (l.curry atTop) (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, W x ∂(V i-Y).variation) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hε' : 0 < ε/2 := ENNReal.half_pos hε.ne'
  filter_upwards [hCut,eventually_curry_iff.mp (ENNReal.tendsto_nhds_zero.mp hJoint _ hε')]
    with i hCutI hNear
  obtain ⟨N,hV,hY⟩ := ((ENNReal.tendsto_nhds_zero.mp hCutI _ hε').and hNear).exists
  have hTri : (V i - Y).variation ≤ (U (i,N)-V i).variation + (U (i,N)-Y).variation := by
    have h := VectorMeasure.variation_add_le (μ := -(U (i,N)-V i)) (ν := U (i,N)-Y)
    rwa [VectorMeasure.variation_neg,neg_sub,sub_add_sub_cancel] at h
  refine (lintegral_mono' hTri le_rfl).trans ?_
  rw [lintegral_add_measure]
  exact (add_le_add hV hY).trans_eq (ENNReal.add_halves ε)

/-- At depth zero the UV limits of the actual signed prepared rows
converge as the physical period grows, on the native seed's
positive words and kinetic subtraction words. -/
theorem selectedFiniteWindow_groupedSeed_period_of_cutoffLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (κmax : ℝ) (hκmax : 0 < κmax) :
    ∃ κ d : ℝ, 0 < κ ∧ κ ≤ κmax ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let z := nativeStepRatio D (g : ℂ) 0
      let Q := packet7C3Parameters D
      let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
      let Side := {L : ℝ // max 1 t⁻¹ ≤ L}
      let w (x : Side × ℕ) : Window :=
        ⟨D,x.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans x.1.property),x.2⟩
      let tag := auxiliaryCompensatedSectorWord
      let kin v := (volume.withDensityᵥ (shellInverseFourierInterpolation
        (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q))).map
          nativeCenteredKineticPositions
      ∀ A B : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0,
      (∀ f hf β, OrdinaryUVSeedOrderLimits t (packet7InitialRadius_half_pos D) f hf β
        (A f hf β) (B f hf β)) →
      let Y := nativeSeedOnAuxiliaryWords (nativeCenteredZeroMeasure z
        ((g : ℂ)/(Q.discriminant : ℂ)) A kin)
      ∃ X : ∀ q : SectorWord 0, VM q.1 0,
        (∀ q F, MeasurableSet F → HasSum (fun p : tag ⁻¹' {q} =>
          (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (Y p.val)) F) (X q F)) ∧
        ∀ (u : Side × ℕ → ∀ q : SectorWord 0, VM q.1 0) (V : Side → SelectedPlaneWords),
          (∀ᶠ x in (atTop : Filter Side).curry atTop, FiniteWindowCompensatedPlaneSeedFibres (w x) g (u x)) →
          (∀ᶠ L : Side in atTop, ∀ q : SelectedScalarInputWord, Tendsto (fun N =>
            ∫⁻ y, referencePlanar_steinerWeight κ y
              ∂(u (L,N) ⟨q.1.val,q.2,Fin.elim0⟩ - V L q.1.val 0 q.2 Fin.elim0).variation)
              atTop (𝓝 0)) →
          ∀ q : SelectedScalarInputWord, Tendsto (fun L : Side =>
            ∫⁻ y, referencePlanar_steinerWeight κ y
              ∂(V L q.1.val 0 q.2 Fin.elim0 - X ⟨q.1.val,q.2,Fin.elim0⟩).variation) atTop (𝓝 0) := by
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2 : ℝ)
  have hK : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨γ,hγ,HR⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K isCompact_Icc hK
  obtain ⟨k,C,d₁,hk,_,hd₁,HP⟩ := selectedFiniteWindowCalibratedOrdinarySteinerMass_le_linear P 1 le_rfl
  obtain ⟨d₂,_,hd₂,_,HN⟩ := selectedNativeUV_kinetic_le P
  let k' := min k (2*κmax)
  have hk' : 0 < k' := lt_min hk (by positivity)
  let d := min (γ*s.val^2) (min d₁ d₂)
  refine ⟨k'/2,d,half_pos hk',by dsimp [k']; linarith [min_le_right k (2*κmax)],
    lt_min (mul_pos hγ (pow_pos s.property _)) (lt_min hd₁ hd₂),?_⟩
  intro i g hg D t z Q a Side w tag kin A B hAB Y
  have hL : Tendsto (Subtype.val : Side → ℝ) atTop atTop := by
    have hSide : (atTop : Filter Side) = comap (Subtype.val : Side → ℝ) atTop :=
      atTop_Ici_eq (max 1 t⁻¹)
    rw [hSide]
    exact tendsto_comap
  have hgγ : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    have h := norm_selected_div_discriminant_le P i (g : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans_lt ((div_lt_iff₀ (pow_pos s.property _)).mpr (hg.trans_le (min_le_left ..)))
  have hZ : Tendsto (fun x : Side × ℕ => zAt (w x) g 0)
      ((atTop : Filter Side).curry atTop) (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
    have h := HR D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 g hgγ ε hε
    filter_upwards [hL.eventually h] with L hL
    simpa only [dist_eq_norm] using hL (w (L,0)).pos
  have hgn : ‖(g : ℂ)‖ < d₂ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hg.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hz : 1+z ≠ 0 := (HN i (g : ℂ) hgn).2.2
  obtain ⟨e,he,hP⟩ := HP i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))
  have hPrice : ∀ᶠ x in (atTop : Filter Side).curry (atTop : Filter ℕ),
      ∀ (T : ℝ) [Fact (0 < T)], ∀ p, ∫⁻ y, referenceUV_torusSteinerWeight T k' y
        ∂(auxiliaryCompensatedMeasure (w x) g T (zAt (w x) g 0) p).variation ≤ e p := by
    apply eventually_curry_iff.mpr
    filter_upwards [hL.eventually hP] with L hPL
    filter_upwards [hPL (w (L,0)).pos] with N hPN
    intro T hT p
    let : Nonempty (Slots (auxiliaryCompensatedDegree p) 0) := ⟨.inl ⟨0,by
      cases p <;> simp [auxiliaryCompensatedDegree]⟩⟩
    exact (lintegral_mono (referenceTorus_torusSteinerWeight_mono T (min_le_left ..))).trans
      (by simpa only [one_pow,ENNReal.ofReal_one,one_mul] using hPN.2 T p)
  obtain ⟨X,hX,H⟩ := finiteWindow_groupedCompensatedSeed_tendsto_native_of_cutoffLimits
    D g z k' hk' A B e (he.trans_lt ENNReal.ofReal_lt_top) hAB hz hZ hPrice
  refine ⟨X,hX,?_⟩
  intro u V hu hCut q
  exact weightedSeedSectionLimits_tendsto _ (fun x => u x ⟨q.1.val,q.2,Fin.elim0⟩)
    (fun L => V L q.1.val 0 q.2 Fin.elim0) (X ⟨q.1.val,q.2,Fin.elim0⟩)
    (hCut.mono fun _ h => h q) (H u hu q)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
