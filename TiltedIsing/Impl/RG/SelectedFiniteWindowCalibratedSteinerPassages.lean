-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedSteinerGrouping
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinarySeedPassages
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePriceLimit
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner

/-! # The calibrated seed retains its spatial price through the iterated limits -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem planePrice_of_auxiliaryPeriod {f : ℕ} [Nonempty (Slots f 0)]
    (t κ : ℝ) (ht : 0 < t) (hκ : 0 ≤ κ) (A : ℝ → VM f 0) (V : VM f 0) (b : ℝ≥0∞)
    (hLim : Tendsto (fun J => (A J - V).variation univ) atTop (𝓝 0))
    (hBound : ∀ᶠ J : ℝ in atTop, ∀ hJ : 0 < J,
      letI : Fact (0 < t*J) := ⟨mul_pos ht hJ⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (t*J) κ x ∂(A J).variation) ≤ b) :
    (∫⁻ x, referencePlanar_steinerWeight κ x ∂V.variation) ≤ b := by
  let T (J : ℝ) : Ioi (0 : ℝ) := ⟨t * max 1 J, mul_pos ht (zero_lt_one.trans_le (le_max_left _ _))⟩
  have hT : Tendsto (fun J => (T J).val) atTop atTop :=
    (tendsto_id.const_mul_atTop ht).congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun J hJ => by simp only [T, id_eq, max_eq_right hJ])
  have hV : Tendsto (fun J => (V - A J).variation univ) atTop (𝓝 0) :=
    hLim.congr fun _ => VectorMeasure.etvDist_comm _ _
  have h := finiteWindowPlaneSteiner_mass_le_of_periodVariation T hT 1 κ one_pos hκ A V hV b
  simp only [one_mul, one_smul] at h
  refine h ?_
  filter_upwards [hBound, eventually_ge_atTop (1 : ℝ)] with J hB hJ
  simpa only [T, max_eq_right hJ] using hB (zero_lt_one.trans_le hJ)

private theorem planePrice_of_cutoff {f : ℕ} [Nonempty (Slots f 0)]
    (κ : ℝ) (hκ : 0 ≤ κ) (A : ℕ → VM f 0) (V : VM f 0) (b : ℝ≥0∞)
    (hLim : Tendsto (fun N => (A N - V).variation univ) atTop (𝓝 0))
    (hBound : ∀ᶠ N in atTop, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(A N).variation) ≤ b) :
    (∫⁻ x, referencePlanar_steinerWeight κ x ∂V.variation) ≤ b := by
  let T (N : ℕ) : Ioi (0 : ℝ) := ⟨((N+1 : ℕ) : ℝ), by change (0 : ℝ) < ((N+1 : ℕ) : ℝ); exact_mod_cast Nat.succ_pos N⟩
  have hT : Tendsto (fun N => (T N).val) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hV : Tendsto (fun N => (V - A N).variation univ) atTop (𝓝 0) :=
    hLim.congr fun _ => VectorMeasure.etvDist_comm _ _
  have h := finiteWindowPlaneSteiner_mass_le_of_periodVariation T hT 1 κ one_pos hκ A V hV b
  simp only [one_mul, one_smul] at h
  refine h (hBound.mono fun N hN => ?_)
  let : Fact (0 < (T N).val) := ⟨(T N).property⟩
  exact (lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar (T N).val κ hκ x).trans hN

/-- The auxiliary-period and UV cutoff limits of the signed calibrated
ordinary seed keep one positive spatial price on their common table.
The finite tables are identified by their signed setwise readback. -/
theorem selectedFiniteWindowCalibratedOrdinarySteinerPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (A B : ℝ) (hA : 1 ≤ A) (hB : 0 < B) :
    ∃ κ > 0, ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let fibre (q : SectorWord 0) := auxiliaryCompensatedSectorWord ⁻¹' {q}
      let move (q : SectorWord 0) (p : fibre q) : VM (auxiliaryCompensatedDegree p.val) 0 → VM q.1 0 :=
        cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
          (show auxiliaryCompensatedSectorWord p.val = q from p.property))
      let read (U : SelectedPlaneWords) (q : SectorWord 0) := U q.1 0 q.2.1 q.2.2
      let price (U : SelectedPlaneWords) (q : SectorWord 0) :=
        ENNReal.ofReal (A^q.1) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂(read U q).variation
      ∃ M : AuxiliaryCompensatedWord → ℝ≥0∞,
        (∑' p, M p) < ⊤ ∧ ENNReal.ofReal B * (∑' p, M p) ≤ 2⁻¹ ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
          let A₀ (N : ℕ) (J : ℝ) := auxiliaryCompensatedMeasure (w N) g (t*J) (zAt (w N) g 0)
          ∃ (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords),
            (∀ q, price V q ≤ ∑' p : fibre q, M p.val) ∧
            (∀ q, Tendsto (fun N => (read (U N) q - read V q).variation univ) atTop (𝓝 0)) ∧
            ∀ᶠ N in atTop, ∃ Ua : ℝ → SelectedPlaneWords,
              (∀ q, price (U N) q ≤ ∑' p : fibre q, M p.val) ∧
              (∀ q, Tendsto (fun J => (read (Ua J) q - read (U N) q).variation univ) atTop (𝓝 0)) ∧
              ∀ᶠ J in atTop, ∀ q, ∀ E, MeasurableSet E →
                HasSum (fun p : fibre q => move q p (A₀ N J p.val) E) (read (Ua J) q E) := by
  classical
  obtain ⟨δ,hδ,H⟩ := selectedFiniteWindowCalibratedOrdinarySeed_passages P A B hA hB
  obtain ⟨κ,hκ,δ',hδ',H'⟩ := selectedFiniteWindowCalibratedOrdinaryWords_of_steinerMass P A B hA hB
  refine ⟨κ,hκ,min δ δ',lt_min hδ hδ',?_⟩
  intro i g hg D t fibre move read price
  obtain ⟨_,_,_,hOld⟩ := H i g (hg.trans_le (min_le_left _ _))
  obtain ⟨M,hM,hSmall,hNew⟩ := H' i g (hg.trans_le (min_le_right _ _))
  refine ⟨M,hM,hSmall,?_⟩
  have ht : 0 < t := packet7InitialRadius_half_pos D
  filter_upwards [hOld,hNew] with L hOld hNew
  intro hL w A₀
  obtain ⟨U,V,_,hCut,hOld⟩ := hOld hL
  have hZero (q : SectorWord 0) (hq : ¬0 < q.1) : IsEmpty (fibre q) := by
    refine ⟨fun p => hq ?_⟩
    have h := congrArg Sigma.fst (show auxiliaryCompensatedSectorWord p.val = q from p.property)
    rw [← h]
    rcases p.val with a | v <;> simp [auxiliaryCompensatedSectorWord, auxiliaryCompensatedDegree]
  have hEvent : ∀ᶠ N in atTop, ∃ Ua : ℝ → SelectedPlaneWords,
      (∀ q, price (U N) q ≤ ∑' p : fibre q, M p.val) ∧
      (∀ q, Tendsto (fun J => (read (Ua J) q - read (U N) q).variation univ) atTop (𝓝 0)) ∧
      ∀ᶠ J in atTop, ∀ q, ∀ E, MeasurableSet E →
        HasSum (fun p : fibre q => move q p (A₀ N J p.val) E) (read (Ua J) q E) := by
    filter_upwards [hOld,hNew hL] with N hO hN
    obtain ⟨Ua,_,hLim,hSig⟩ := hO
    refine ⟨Ua,fun q => ?_,hLim,hSig.mono fun J hJ q => (hJ q).2⟩
    have hPrice : ∀ᶠ J : ℝ in atTop, ∀ hJ : 0 < J,
        letI : Fact (0 < t*J) := ⟨mul_pos ht hJ⟩
        ENNReal.ofReal (A^q.1) * (∫⁻ x, referenceUV_torusSteinerWeight (t*J) κ x
          ∂(read (Ua J) q).variation) ≤ ∑' p : fibre q, M p.val := by
      filter_upwards [hSig] with J hJ hp
      let : Fact (0 < t*J) := ⟨mul_pos ht hp⟩
      obtain ⟨_,U',hU'⟩ := hN (t*J)
      have he : read (Ua J) q = read U' q := by
        ext E hE
        exact ((hJ q).2 E hE).unique ((hU' q).2 E hE)
      rw [he]
      exact (hU' q).1
    by_cases hq : 0 < q.1
    · let : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,hq⟩⟩
      let e := ENNReal.ofReal (A^q.1)
      have he : e ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (zero_lt_one.trans_le hA) _)).ne'
      have hTop : e ≠ ⊤ := ENNReal.ofReal_ne_top
      have h := planePrice_of_auxiliaryPeriod t κ ht hκ.le _ _ ((∑' p : fibre q, M p.val)/e)
        (hLim q) (by
          filter_upwards [hPrice] with J hJ hp
          exact (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl hTop)).mpr
            (by simpa only [e, mul_comm] using hJ hp))
      simpa only [price, e, mul_comm] using
        (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl hTop)).mp h
    · let := hZero q hq
      have hZ : ∀ᶠ J in atTop, read (Ua J) q = 0 := hSig.mono fun J hJ => by
        ext E hE
        rw [← ((hJ q).2 E hE).tsum_eq, tsum_empty, zero_apply]
      have hU0 : read (U N) q = 0 := by
        apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
        exact le_antisymm (ge_of_tendsto (hLim q) (hZ.mono fun J hJ => by
          change _ ≤ VectorMeasure.etvDist (read (Ua J) q) _
          rw [hJ, VectorMeasure.etvDist_comm])) zero_le
      simp [price,hU0]
  refine ⟨U,V,fun q => ?_,hCut,hEvent⟩
  by_cases hq : 0 < q.1
  · let : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,hq⟩⟩
    let e := ENNReal.ofReal (A^q.1)
    have he : e ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (zero_lt_one.trans_le hA) _)).ne'
    have hTop : e ≠ ⊤ := ENNReal.ofReal_ne_top
    have h := planePrice_of_cutoff κ hκ.le (fun N => read (U N) q) (read V q)
      ((∑' p : fibre q, M p.val)/e) (hCut q) (hEvent.mono fun N ⟨_,hN,_,_⟩ =>
        (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl hTop)).mpr
          (by simpa only [price, e, mul_comm] using hN q))
    simpa only [price,e,mul_comm] using (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl hTop)).mp h
  · let := hZero q hq
    have hV₀ : (∫⁻ x, referencePlanar_steinerWeight κ x ∂(read V q).variation) ≤ 0 := by
      have hQ : ∀ᶠ N in atTop, read (U N) q = 0 := by
        filter_upwards [hEvent] with N hN
        obtain ⟨Ua,_,hLim,hSig⟩ := hN
        have hZ : ∀ᶠ J in atTop, read (Ua J) q = 0 := hSig.mono fun J hJ => by
          ext E hE
          rw [← (hJ q E hE).tsum_eq, tsum_empty, zero_apply]
        apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
        exact le_antisymm (ge_of_tendsto (hLim q) (hZ.mono fun J hJ => by
          change _ ≤ VectorMeasure.etvDist (read (Ua J) q) _
          rw [hJ, VectorMeasure.etvDist_comm])) zero_le
      have hV0 : read V q = 0 := by
        apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
        exact le_antisymm (ge_of_tendsto (hCut q) (hQ.mono fun N hN => by
          change _ ≤ VectorMeasure.etvDist (read (U N) q) _
          rw [hN, VectorMeasure.etvDist_comm])) zero_le
      simp [hV0]
    simpa only [price,le_zero_iff.mp hV₀,mul_zero] using
      (zero_le : 0 ≤ ∑' p : fibre q, M p.val)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
