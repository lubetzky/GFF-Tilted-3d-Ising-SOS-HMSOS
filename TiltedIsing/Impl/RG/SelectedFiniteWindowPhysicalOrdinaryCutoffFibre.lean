-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOrdinarySeedCutoff
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedSteinerWords
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCutoff
import all TiltedIsing.Impl.Reference.SelectedUVStart

/-! # Physical ordinary cutoff fibres on the common seed price -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- On the physical period, one ordinary seed price survives the cutoff
limit on the signed grouped word table. The incoming cutoff-limit ratio
on that period tends to the selected native ratio. -/
theorem selectedFiniteWindowPhysicalOrdinarySeed_cutoffFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ B : ℝ) (hρ : 1 ≤ ρ) (hB : 0 < B) :
    ∃ κ > 0, ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let fibre (q : SectorWord 0) := auxiliaryCompensatedSectorWord ⁻¹' {q}
      let read (V : SelectedPlaneWords) (q : SectorWord 0) := V q.1 0 q.2.1 q.2.2
      let move (q : SectorWord 0) (p : fibre q) : VM (auxiliaryCompensatedDegree p.val) 0 → VM q.1 0 :=
        cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
          (show auxiliaryCompensatedSectorWord p.val = q from p.property))
      ∃ (Z : ℝ → ℂ) (M : AuxiliaryCompensatedWord → ℝ≥0∞),
        Tendsto Z atTop (𝓝 (nativeStepRatio D (g : ℂ) 0)) ∧
        (∑' p, M p) < ⊤ ∧ ENNReal.ofReal B * (∑' p, M p) ≤ 2⁻¹ ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          let T := t*L
          let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
          let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
          let price (q : SectorWord 0) (V : VM q.1 0) := ENNReal.ofReal (ρ^q.1) *
            ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂V.variation
          ∃ (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords),
            Tendsto (fun N => zAt (w N) g 0) atTop (𝓝 (Z L)) ∧
            (∀ᶠ N in atTop, ∀ q F, MeasurableSet F →
              HasSum (fun p : fibre q => move q p
                (auxiliaryCompensatedMeasure (w N) g T (zAt (w N) g 0) p.val) F) (read (U N) q F)) ∧
            (∀ q, price q (read V q) ≤ ∑' p : fibre q, M p.val) ∧
            ∀ q, Tendsto (fun N => price q (read (U N) q - read V q)) atTop (𝓝 0) := by
  classical
  obtain ⟨κ,hκ,d,hd,H⟩ := selectedFiniteWindowCalibratedOrdinarySteinerMass P ρ B hρ hB
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨γ,hγ,HZ⟩ := finiteWindow_zAt_zero_cutoff_then_period_on_compact K isCompact_Icc hpos
  refine ⟨κ,hκ,min d (γ*s.val^2),lt_min hd (mul_pos hγ (pow_pos s.property 2)),?_⟩
  intro i g hg D t fibre read move
  obtain ⟨M,hM,hSmall,hTail⟩ := H i g (hg.trans_le (min_le_left ..))
  have hWidth : t ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hg' : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ :=
    (norm_selected_div_discriminant_le P i (g : ℂ)).trans_lt
      ((div_lt_iff₀ (pow_pos s.property 2)).2 (by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hg.trans_le (min_le_right ..)))
  obtain ⟨Z,hZ,hZlim⟩ := HZ D hWidth g hg'
  refine ⟨Z,M,hZlim,hM,hSmall,?_⟩
  have ht : 0 < t := packet7InitialRadius_half_pos D
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ t*L := (tendsto_id.const_mul_atTop ht).eventually_ge_atTop _
  filter_upwards [hTail,hZ,hSide,eventually_ge_atTop (1:ℝ)] with L hTail hZ hSize hL₁
  intro hL T hT w price
  let : Fact (0 < T) := hT
  let z (N : ℕ) := zAt (w N) g 0
  let A (N : ℕ) (p : AuxiliaryCompensatedWord) := auxiliaryCompensatedMeasure (w N) g T (z N) p
  have hPrice := (hTail hL).mono fun N h => h T
  have hz : ‖Z L‖ ≤ 1/2 := le_of_tendsto (hZ hL).norm (hPrice.mono fun _ h => h.1)
  have hζ : 1 + Z L ≠ 0 := by
    intro h
    have hNorm := congrArg norm (eq_neg_of_add_eq_zero_right h)
    simp only [norm_neg,norm_one] at hNorm
    linarith
  obtain ⟨V,hV⟩ := finiteWindow_auxiliaryCompensatedMeasure_physicalCutoff_of_ratio D hL₁ hSize
    g (Z L) hζ (hZ hL)
  let A₀ := auxiliaryCompensatedLimitMeasure D g T (Z L) V
  let weight (f : ℕ) (x : Pos f 0) :=
    if 0 < f then ENNReal.ofReal (ρ^f) * referenceUV_torusSteinerWeight T κ x else 1
  have hW (f : ℕ) (x : Pos f 0) : 1 ≤ weight f x := by
    by_cases hf : 0 < f
    · let : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
      simp only [weight, if_pos hf]
      have hρf : 1 ≤ ENNReal.ofReal (ρ^f) :=
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
      exact one_le_mul_of_one_le_of_one_le hρf (referenceUV_torusSteinerWeight_one_le T κ hκ.le x)
    · simp [weight,hf]
  have hp (p : AuxiliaryCompensatedWord) : 0 < auxiliaryCompensatedDegree p := by
    cases p <;> simp [auxiliaryCompensatedDegree]
  have hRaw : ∀ᶠ N in atTop, ∀ p,
      (∫⁻ x, weight _ x ∂(A N p).variation) ≤ M p := by
    filter_upwards [hPrice] with N hN p
    simpa only [weight, if_pos (hp p), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using hN.2 p
  have hLim (p : AuxiliaryCompensatedWord) :
      Tendsto (fun N => ∫⁻ x, weight _ x ∂(A N p - A₀ p).variation) atTop (𝓝 0) := by
    let f := auxiliaryCompensatedDegree p
    let : Nonempty (Slots f 0) := ⟨.inl ⟨0,hp p⟩⟩
    obtain ⟨C,_,hC⟩ := referencePlanar_torusSteinerWeight_bounded (I := Slots f 0) T κ
    let B₀ := ENNReal.ofReal (ρ^f) * ENNReal.ofReal C
    have hB₀ : B₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hh := ENNReal.Tendsto.const_mul (hV p) (a := B₀) (Or.inr hB₀)
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le) fun N => ?_
    refine (lintegral_mono (fun x => ?_)).trans_eq (lintegral_const _)
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (ρ^f))) (hC x)
    simpa only [weight, if_pos (hp p)] using h
  obtain ⟨U,W',hU,hW',hConv⟩ :=
    finiteWindowCalibratedOrdinaryWords_tendsto_of_seedMass A A₀ weight hW M hM.ne hRaw hLim
  refine ⟨U,W',hZ hL,hU.mono (fun _ h q => (h q).2),fun q => ?_,fun q => ?_⟩
  · by_cases hq : 0 < q.1
    · simpa only [price, weight, if_pos hq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using (hW' q).1
    · have hEmpty : IsEmpty (fibre q) := ⟨fun p => hq
        ((congrArg Sigma.fst p.property) ▸ hp p.val)⟩
      have hZero : read W' q = 0 := by
        ext F hF
        exact ((hW' q).2 F hF).tsum_eq.symm.trans (by simp)
      simp [price,hZero]
  · by_cases hq : 0 < q.1
    · simpa only [price, weight, if_pos hq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using hConv q
    · let : IsEmpty (fibre q) := ⟨fun p => hq
        ((congrArg Sigma.fst p.property) ▸ hp p.val)⟩
      have hZero : read W' q = 0 := by
        ext F hF
        exact ((hW' q).2 F hF).tsum_eq.symm.trans (by simp)
      apply tendsto_const_nhds.congr'
      filter_upwards [hU] with N hN
      have hZeroN : read (U N) q = 0 := by
        ext F hF
        exact ((hN q).2 F hF).tsum_eq.symm.trans (by simp)
      simp [price,hZero,hZeroN]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
