-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLinearSteinerPassages
public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedSteinerInterpolation

/-! # The UV-cutoff weighted variation at the compensated seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The compensated seed has the cutoff comparison in the weighted word
norm of the prepared ratio passage. Its signed finite auxiliary fibres
identify the moving word tables, and one reserve bounds both cutoff
tables for all large physical periods. -/
theorem selectedStagedSeed_cutoffPreparedWordVariation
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
      let word (U : SelectedPlaneWords) (q : SelectedScalarInputWord) := U q.1.val 0 q.2 Fin.elim0
      let mass {f : ℕ} (k : ℝ) (μ : VM f 0) := ∫⁻ x, referencePlanar_steinerWeight k x ∂μ.variation
      ∃ E : SelectedScalarInputWord → ℝ≥0∞, (∑' q, E q) ≤ ENNReal.ofReal (C*|g|) ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
          let seed (N : ℕ) (J : ℝ) := auxiliaryCompensatedMeasure (w N) g (t*J) (zAt (w N) g 0)
          ∃ (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords),
            (∀ q, ENNReal.ofReal (A^q.1.val)*mass (2*κ) (word V q) ≤ E q) ∧
            (∀ q, Tendsto (fun N => mass κ (word (U N) q - word V q)) atTop (𝓝 0)) ∧
            ∀ᶠ N in atTop, ∃ Ua : ℝ → SelectedPlaneWords,
              (∀ q, ENNReal.ofReal (A^q.1.val)*mass (2*κ) (word (U N) q) ≤ E q) ∧
              (∀ q, Tendsto (fun J => (read (Ua J) q - read (U N) q).variation univ) atTop (𝓝 0)) ∧
              ∀ᶠ J in atTop, ∀ q F, MeasurableSet F →
                HasSum (fun p : fibre q => move q p (seed N J p.val) F) (read (Ua J) q F) := by
  obtain ⟨k,C,d,hk,hC,hd,H⟩ := selectedFiniteWindowCalibratedOrdinarySteinerPassages_le_linear P A hA
  refine ⟨k/2,C,d,half_pos hk,hC,hd,?_⟩
  intro i g hg D t fibre move read word mass
  obtain ⟨E,hE,H⟩ := H i g hg
  let e (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  have he : Function.Injective e := by
    rintro ⟨⟨n,hn⟩,p⟩ ⟨⟨m,hm⟩,q⟩ h
    have hnm : n = m := congrArg Sigma.fst h
    subst m
    have hpq : p = q := congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
    subst q
    rfl
  refine ⟨E ∘ e,(ENNReal.tsum_comp_le_tsum_of_injective he E).trans hE,?_⟩
  filter_upwards [H] with L hL
  intro hPos w seed
  obtain ⟨U,V,hV,hDiff,hU⟩ := hL hPos
  have hStretch : 2*(k/2) = k := by ring
  have hV' (q : SelectedScalarInputWord) :
      ENNReal.ofReal (A^q.1.val)*mass k (word V q) ≤ E (e q) := hV (e q) q.1.property.2
  have hPrice (q : SelectedScalarInputWord) (μ : VM q.1.val 0)
      (h : ENNReal.ofReal (A^q.1.val)*mass k μ ≤ E (e q)) : mass k μ ≤ E (e q) :=
    (le_mul_of_one_le_left' (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hA))).trans h
  refine ⟨U,V,fun q => hStretch.symm ▸ hV' q,?_,?_⟩
  · intro q
    have hFin : E (e q) < ⊤ := (ENNReal.le_tsum (f := E) _).trans_lt
      (hE.trans_lt ENNReal.ofReal_lt_top)
    letI : Nonempty (Slots q.1.val 0) := ⟨.inl ⟨0,q.1.property.2⟩⟩
    exact finiteWindow_seedPlanarVariation_tendsto_halfSpatialReserve hk (fun N => word (U N) q)
      (word V q) (E (e q)) hFin.ne
      (hU.mono fun N ⟨_,hPriceN,_,_⟩ => hPrice q _ (hPriceN (e q) q.1.property.2))
      (hPrice q _ (hV' q)) (hDiff (e q))
  · exact hU.mono fun N ⟨Ua,hPriceN,hAux,hFibre⟩ =>
      ⟨Ua,fun q => hStretch.symm ▸ hPriceN (e q) q.1.property.2,hAux,hFibre⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
