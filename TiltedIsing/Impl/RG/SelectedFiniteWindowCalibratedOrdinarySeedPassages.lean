-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryCutoff
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedSpatialPassages
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumLog
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCutoff

/-! # Auxiliary period and UV cutoff removal on the same seed fibres -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- On a physical cutoff-first tail, the actual compensated ordinary
seed has signed grouped limits in total variation. Removing the auxiliary
period and removing the UV cutoff use the same intermediate table and
the same degree prices. -/
theorem selectedFiniteWindowCalibratedOrdinarySeed_passages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (A B : ℝ) (hA : 1 ≤ A) (hB : 0 < B) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let wt (f : ℕ) : ℝ≥0∞ := ENNReal.ofReal (A^f)
      let fibre (q : SectorWord 0) := auxiliaryCompensatedSectorWord ⁻¹' {q}
      let move (q : SectorWord 0) (p : fibre q) : VM (auxiliaryCompensatedDegree p.val) 0 → VM q.1 0 :=
        cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
          (show auxiliaryCompensatedSectorWord p.val = q from p.property))
      let read (U : SelectedPlaneWords) (q : SectorWord 0) := U q.1 0 q.2.1 q.2.2
      ∃ M : AuxiliaryCompensatedWord → ℝ≥0∞,
        (∑' p, M p) < ⊤ ∧ ENNReal.ofReal B * (∑' p, M p) ≤ 2⁻¹ ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
          let A₀ (N : ℕ) (J : ℝ) := auxiliaryCompensatedMeasure (w N) g (t*J) (zAt (w N) g 0)
          ∃ (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords),
            (∀ q, wt q.1 * (read V q).variation univ ≤ ∑' p : fibre q, M p.val) ∧
            (∀ q, Tendsto (fun N => (read (U N) q - read V q).variation univ) atTop (𝓝 0)) ∧
            ∀ᶠ N in atTop, ∃ Ua : ℝ → SelectedPlaneWords,
              (∀ q, wt q.1 * (read (U N) q).variation univ ≤ ∑' p : fibre q, M p.val) ∧
              (∀ q, Tendsto (fun J => (read (Ua J) q - read (U N) q).variation univ) atTop (𝓝 0)) ∧
              ∀ᶠ J in atTop, ∀ q,
                wt q.1 * (read (Ua J) q).variation univ ≤ (∑' p : fibre q, M p.val) ∧
                ∀ E, MeasurableSet E →
                  HasSum (fun p : fibre q => move q p (A₀ N J p.val) E) (read (Ua J) q E) := by
  classical
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨c,hc,H⟩ := smallCompensatedInputMass P A B hA hB
  obtain ⟨γ,hγ,hCut⟩ := finiteWindow_zAt_zero_cutoff_then_period_on_compact K hK hpos
  refine ⟨min c (γ*s.val^2), lt_min hc (mul_pos hγ (pow_pos s.property _)), ?_⟩
  intro i g hg D t wt fibre move read
  obtain ⟨M,hM,hSmall,hTail⟩ := H i g (hg.trans_le (min_le_left _ _))
  have hy : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    refine (norm_selected_div_discriminant_le P i (g : ℂ)).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs, div_lt_iff₀ (pow_pos s.property _)]
    exact hg.trans_le (min_le_right _ _)
  obtain ⟨Z,hZ,_⟩ := hCut D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 g hy
  refine ⟨M,hM,hSmall,?_⟩
  have ht : 0 < t := packet7InitialRadius_half_pos D
  have hT : Tendsto (fun L : ℝ => t*L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ht).mpr tendsto_id
  filter_upwards [hTail,hZ,eventually_ge_atTop (1 : ℝ),hT.eventually_ge_atTop 1]
    with L hTail hZ hL hSize
  intro hL₀ w A₀
  have hIn : ‖Z L‖ ≤ 1/2 := by
    apply le_of_tendsto (hZ hL₀).norm
    filter_upwards [hTail hL₀] with N hN
    let : Fact (0 < t) := ⟨ht⟩
    exact (hN t).1
  have hζ : 1 + Z L ≠ 0 := by
    intro hzero
    have hh := congrArg norm (eq_neg_of_add_eq_zero_right hzero)
    simp at hh
    linarith
  obtain ⟨κ,hκ,V₀,hPass⟩ :=
    finiteWindow_auxiliarySeedSpatialPassages_of_cutoffRatio D hL hSize g (Z L) hζ
      (hZ (zero_lt_one.trans_le hL))
  let o (k : ℕ) : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
  let X (N k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
    (lift (w N) (n+1) Fin.elim0 β (o k)).plane.map (fun x => t • x)
  let Ub (N : ℕ) := auxiliaryCompensatedPlaneSeed D g (zAt (w N) g 0) (X N)
  let Vb := auxiliaryCompensatedPlaneSeed D g (Z L) V₀
  have hOne (f : ℕ) (x : Pos f 0) : 1 ≤ wt f :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hA)
  have hNonempty (p : AuxiliaryCompensatedWord) : Nonempty (Slots (auxiliaryCompensatedDegree p) 0) := by
    cases p <;> exact ⟨.inl ⟨0,by simp [auxiliaryCompensatedDegree]⟩⟩
  have hWeak {ι : Type} {l : Filter ι} (a : ι → ∀ p, VM (auxiliaryCompensatedDegree p) 0)
      (v : ∀ p, VM (auxiliaryCompensatedDegree p) 0) (p : AuxiliaryCompensatedWord)
      (h : Tendsto (fun j => ∫⁻ x, referencePlanar_steinerWeight κ x ∂(a j p - v p).variation)
        l (𝓝 0)) :
      Tendsto (fun j => ∫⁻ _ : Pos (auxiliaryCompensatedDegree p) 0,
        wt (auxiliaryCompensatedDegree p) ∂(a j p - v p).variation) l (𝓝 0) := by
    let := hNonempty p
    have hu : Tendsto (fun j => wt (auxiliaryCompensatedDegree p) *
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂(a j p - v p).variation) l (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => bot_le) (fun j => ?_)
    rw [lintegral_const]
    exact mul_le_mul' le_rfl (by
      rw [← lintegral_one]
      exact lintegral_mono (referencePlanar_steinerWeight_one_le κ hκ.le))
  have hAux (N : ℕ) (p : AuxiliaryCompensatedWord) :
      Tendsto (fun J => ∫⁻ _ : Pos (auxiliaryCompensatedDegree p) 0,
        wt (auxiliaryCompensatedDegree p) ∂(A₀ N J p - Ub N p).variation) atTop (𝓝 0) :=
    hWeak (A₀ N) (Ub N) p ((hPass p).2.1 N)
  have hUv (p : AuxiliaryCompensatedWord) :
      Tendsto (fun N => ∫⁻ _ : Pos (auxiliaryCompensatedDegree p) 0,
        wt (auxiliaryCompensatedDegree p) ∂(Ub N p - Vb p).variation) atTop (𝓝 0) :=
    hWeak Ub Vb p (hPass p).2.2
  have hAuxMass : ∀ᶠ N in atTop, ∀ᶠ J in atTop, ∀ p,
      (∫⁻ _ : Pos (auxiliaryCompensatedDegree p) 0,
        wt (auxiliaryCompensatedDegree p) ∂(A₀ N J p).variation) ≤ M p := by
    filter_upwards [hTail hL₀] with N hN
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ p
    letI : Fact (0 < t*J) := ⟨mul_pos ht hJ⟩
    let := hNonempty p
    rw [lintegral_const]
    exact (mul_le_mul' le_rfl (by
      rw [← lintegral_one]
      exact lintegral_mono (referenceUV_torusSteinerWeight_one_le (t*J) 0 le_rfl))).trans
        ((hN (t*J)).2 p)
  have hUvMass : ∀ᶠ N in atTop, ∀ p,
      (∫⁻ _ : Pos (auxiliaryCompensatedDegree p) 0,
        wt (auxiliaryCompensatedDegree p) ∂(Ub N p).variation) ≤ M p := by
    filter_upwards [hAuxMass] with N hN p
    have h := (tendsto_const_nhds (x := M p)).add (hAux N p)
    rw [add_zero] at h
    apply ge_of_tendsto h
    filter_upwards [hN] with J hJ
    have hv : (Ub N p).variation ≤ (A₀ N J p).variation + (A₀ N J p - Ub N p).variation := by
      have H := VectorMeasure.variation_sub_le (μ := A₀ N J p) (ν := A₀ N J p - Ub N p)
      rwa [sub_sub_cancel] at H
    refine (lintegral_mono' hv le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add (hJ p) le_rfl
  obtain ⟨U,V,hU,hV,hCutoff⟩ := finiteWindowCalibratedOrdinaryWords_tendsto_of_seedMass
    Ub Vb (fun f _ => wt f) hOne M hM.ne hUvMass hUv
  have hUnweight (q : SectorWord 0) {ι : Type} {l : Filter ι} (a : ι → VM q.1 0)
      (v : VM q.1 0) (h : Tendsto (fun j => ∫⁻ _ : Pos q.1 0, wt q.1 ∂(a j - v).variation)
        l (𝓝 0)) :
      Tendsto (fun j => (a j - v).variation univ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun j => ?_)
    rw [← lintegral_one]
    exact lintegral_mono (hOne q.1)
  refine ⟨U,V,fun q => ?_,fun q => hUnweight q _ _ (hCutoff q),?_⟩
  · simpa only [lintegral_const] using (hV q).1
  filter_upwards [hAuxMass,hU] with N hN hUN
  obtain ⟨Ua,V',hUa,hV',hPeriod⟩ := finiteWindowCalibratedOrdinaryWords_tendsto_of_seedMass
    (A₀ N) (Ub N) (fun f _ => wt f) hOne M hM.ne hN (hAux N)
  have hSame (q : SectorWord 0) : read V' q = read (U N) q := by
    ext E hE
    exact ((hV' q).2 E hE).unique ((hUN q).2 E hE)
  refine ⟨Ua,fun q => ?_,fun q => ?_,hUa.mono fun J hJ q => ⟨by simpa only [lintegral_const] using (hJ q).1, (hJ q).2⟩⟩
  · simpa only [lintegral_const] using (hUN q).1
  · rw [← hSame q]
    exact hUnweight q _ _ (hPeriod q)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
