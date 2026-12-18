-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLinearSteinerSeed
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinarySeedPassages
import all TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedSteinerPassages

/-! # Linear activity of the grouped lifted ordinary seeds -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The grouped auxiliary seed and its physical UV limit have linear activity
in one positive Steiner weight. The same grouped rows read back the signed
seed at finite auxiliary periods. -/
theorem selectedFiniteWindowCalibratedOrdinarySteinerPassages_le_linear
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ κ C d : ℝ, 0 < κ ∧ 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let fibre (q : SectorWord 0) := auxiliaryCompensatedSectorWord ⁻¹' {q}
      let move (q : SectorWord 0) (p : fibre q) : VM (auxiliaryCompensatedDegree p.val) 0 → VM q.1 0 :=
        cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
          (show auxiliaryCompensatedSectorWord p.val = q from p.property))
      let read (U : SelectedPlaneWords) (q : SectorWord 0) := U q.1 0 q.2.1 q.2.2
      let price (U : SelectedPlaneWords) (q : SectorWord 0) :=
        ENNReal.ofReal (A^q.1) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂(read U q).variation
      ∃ E : SectorWord 0 → ℝ≥0∞, (∑' q, E q) ≤ ENNReal.ofReal (C*|g|) ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
          let A₀ (N : ℕ) (J : ℝ) := auxiliaryCompensatedMeasure (w N) g (t*J) (zAt (w N) g 0)
          ∃ (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords),
            (∀ q, 0 < q.1 → price V q ≤ E q) ∧
            (∀ q, Tendsto (fun N => (read (U N) q - read V q).variation univ) atTop (𝓝 0)) ∧
            ∀ᶠ N in atTop, ∃ Ua : ℝ → SelectedPlaneWords,
              (∀ q, 0 < q.1 → price (U N) q ≤ E q) ∧
              (∀ q, Tendsto (fun J => (read (Ua J) q - read (U N) q).variation univ) atTop (𝓝 0)) ∧
              ∀ᶠ J in atTop, ∀ q, ∀ F, MeasurableSet F →
                HasSum (fun p : fibre q => move q p (A₀ N J p.val) F) (read (Ua J) q F) := by
  classical
  obtain ⟨κ,C,d₁,hκ,hC,hd₁,H₁⟩ := selectedFiniteWindowCalibratedOrdinarySteinerMass_le_linear P A hA
  obtain ⟨d₂,hd₂,H₂⟩ := selectedFiniteWindowCalibratedOrdinarySeed_passages P A 1 hA one_pos
  refine ⟨κ,C,min d₁ d₂,hκ,hC,lt_min hd₁ hd₂,?_⟩
  intro i g hg D t fibre move read price
  obtain ⟨M,hM,hMass⟩ := H₁ i g (hg.trans_le (min_le_left _ _))
  obtain ⟨_,_,_,hRows⟩ := H₂ i g (hg.trans_le (min_le_right _ _))
  let E (q : SectorWord 0) := ∑' p : fibre q, M p.val
  have hE : (∑' q, E q) ≤ ENNReal.ofReal (C*|g|) :=
    (ENNReal.tsum_fiberwise M auxiliaryCompensatedSectorWord).trans_le hM
  refine ⟨E,hE,?_⟩
  have ht : 0 < t := packet7InitialRadius_half_pos D
  filter_upwards [hRows,hMass] with L hRows hMass
  intro hL w A₀
  obtain ⟨U,V,_,hCut,hRows⟩ := hRows hL
  have hPass : ∀ᶠ N in atTop, ∃ Ua : ℝ → SelectedPlaneWords,
      (∀ q, 0 < q.1 → price (U N) q ≤ E q) ∧
      (∀ q, Tendsto (fun J => (read (Ua J) q - read (U N) q).variation univ) atTop (𝓝 0)) ∧
      ∀ᶠ J in atTop, ∀ q, ∀ F, MeasurableSet F →
        HasSum (fun p : fibre q => move q p (A₀ N J p.val) F) (read (Ua J) q F) := by
    filter_upwards [hRows,hMass hL] with N hRows hPrice
    obtain ⟨Ua,_,hLim,hSig⟩ := hRows
    refine ⟨Ua,?_,hLim,hSig.mono fun J hJ q => (hJ q).2⟩
    intro q hq
    let : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,hq⟩⟩
    let e := ENNReal.ofReal (A^q.1)
    have he : e ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (zero_lt_one.trans_le hA) _)).ne'
    have heTop : e ≠ ⊤ := ENNReal.ofReal_ne_top
    have h := planePrice_of_auxiliaryPeriod t κ ht hκ.le (fun J => read (Ua J) q) (read (U N) q)
      (E q/e) (hLim q) (by
        filter_upwards [hSig] with J hJ hp
        let : Fact (0 < t*J) := ⟨mul_pos ht hp⟩
        let μ (p : fibre q) := move q p (A₀ N J p.val)
        let wt := referenceUV_torusSteinerWeight (t*J) κ (I := Slots q.1 0)
        have hμ (p : fibre q) : (∫⁻ x, wt x ∂(μ p).variation) ≤ M p.val/e := by
          obtain ⟨p,hp⟩ := p
          change auxiliaryCompensatedSectorWord p = q at hp
          subst q
          apply (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl heTop)).mpr
          change (∫⁻ x, referenceUV_torusSteinerWeight (t*J) κ x
            ∂(A₀ N J p).variation) * ENNReal.ofReal (A^(auxiliaryCompensatedDegree p)) ≤ M p
          rw [mul_comm]
          exact hPrice.2 (t*J) p
        have hSum : ∑' p, (μ p).variation univ ≠ ⊤ := by
          have hFin : (∑' p : fibre q, M p.val/e) < ⊤ := by
            simp only [ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
            change e⁻¹ * E q < ⊤
            exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr he))
              ((ENNReal.le_tsum q).trans_lt (hE.trans_lt ENNReal.ofReal_lt_top))
          refine ((ENNReal.tsum_le_tsum ?_).trans_lt hFin).ne
          intro p
          rw [← lintegral_one]
          exact (lintegral_mono (referenceUV_torusSteinerWeight_one_le _ _ hκ.le)).trans (hμ p)
        have hVar := receivingWord_variation_le_of_setwise μ (read (Ua J) q) hSum (hJ q).2
        refine (lintegral_mono' hVar le_rfl).trans ?_
        rw [lintegral_sum_measure]
        refine (ENNReal.tsum_le_tsum hμ).trans_eq ?_
        simp only [ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left, E])
    simpa only [price,e,mul_comm] using
      (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl heTop)).mp h
  refine ⟨U,V,?_,hCut,hPass⟩
  intro q hq
  let : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,hq⟩⟩
  let e := ENNReal.ofReal (A^q.1)
  have he : e ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (zero_lt_one.trans_le hA) _)).ne'
  have heTop : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := planePrice_of_cutoff κ hκ.le (fun N => read (U N) q) (read V q)
    (E q/e) (hCut q) (hPass.mono fun N ⟨_,hN,_,_⟩ =>
      (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl heTop)).mpr
        (by simpa only [price,e,mul_comm] using hN q hq))
  simpa only [price,e,mul_comm] using
    (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl heTop)).mp h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
