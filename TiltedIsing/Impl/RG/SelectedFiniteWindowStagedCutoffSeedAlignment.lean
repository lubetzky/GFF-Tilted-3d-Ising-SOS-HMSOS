-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedCutoffVariation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFirstState
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedSeedLimit

/-! # Alignment of the UV seed limit with the stopped plane table -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A regrouped auxiliary seed has at most one limiting word in total
variation. The plane seed built from the same physical window is that limit. -/
theorem FiniteWindowCompensatedPlaneSeedFibres.eq_of_auxiliaryWordLimit
    (w : Window) (g : ℝ) (v V : ∀ q : SectorWord 0, VM q.1 0)
    (u : ℝ → ∀ q : SectorWord 0, VM q.1 0)
    (hv : FiniteWindowCompensatedPlaneSeedFibres w g v) :
    let T (S : ℝ) := packet7InitialRadius w.D/2*S
    let p := auxiliaryCompensatedSectorWord
    let read (q : SectorWord 0) (S : ℝ) (F : Set (Pos q.1 0)) (a : p ⁻¹' {q}) :=
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) a.property)
        (auxiliaryCompensatedMeasure w g (T S) (zAt w g 0) a.val)) F
    (∀ᶠ S in atTop, ∀ q F, MeasurableSet F → HasSum (read q S F) (u S q F)) →
    ∀ q : SelectedScalarInputWord,
      Tendsto (fun S => (u S ⟨q.1.val,q.2,Fin.elim0⟩ - V ⟨q.1.val,q.2,Fin.elim0⟩).variation univ)
        atTop (𝓝 0) →
      v ⟨q.1.val,q.2,Fin.elim0⟩ = V ⟨q.1.val,q.2,Fin.elim0⟩ := by
  intro T p read hRead q hV
  let S := {S : ℝ // 0 < S}
  let l : Filter S := comap Subtype.val atTop
  letI : l.NeBot := comap_val_atTop_neBot
  have hVal : Tendsto (Subtype.val : S → ℝ) l atTop := tendsto_comap
  obtain ⟨κ₀,hκ₀,H⟩ := finiteWindowAuxiliaryGroupedSeed_tendsto_of_signedFibres w.D
  have hMass := H w rfl g 0 1 le_rfl hκ₀.le one_pos u v (hVal.eventually hRead) hv
  let q' : SectorWord 0 := ⟨q.1.val,q.2,Fin.elim0⟩
  letI : Nonempty (Slots q'.1 0) := ⟨.inl ⟨0,q.1.property.2⟩⟩
  have hLim : Tendsto (fun S : S => VectorMeasure.etvDist (u S.val q') (v q')) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMass (fun _ => zero_le) ?_
    intro B
    have hT : 0 < T B.val := mul_pos (packet7InitialRadius_half_pos w.D) B.property
    letI : Fact (0 < T B.val) := ⟨hT⟩
    letI : Fact (0 < 1*T B.val) := ⟨by simpa only [one_mul] using hT⟩
    have hQ := ENNReal.le_tsum (f := fun p : SectorWord 0 =>
      nativeJetMass (T B.val) 0 1 1 1 (selectedPlaneDirections ∘ p.2.1)
        ((u B.val-v) p)) q'
    refine le_trans ?_ hQ
    simp only [nativeJetMass,Real.sqrt_one,one_pow,mul_one,div_one,one_smul,
      ENNReal.ofReal_one,one_mul,Pi.sub_apply,VectorMeasure.etvDist,← lintegral_one]
    exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le _ _ le_rfl _
  have hV' : Tendsto (fun S : S => VectorMeasure.etvDist (u S.val q') (V q')) l (𝓝 0) :=
    hV.comp hVal
  apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
  have hSum := hLim.add hV'
  rw [zero_add] at hSum
  refine le_antisymm (ge_of_tendsto hSum (.of_forall fun B => ?_)) bot_le
  exact (VectorMeasure.etvDist_triangle (v q') (u B.val q') (V q')).trans_eq (by
    rw [VectorMeasure.etvDist_comm (v q')])

/-- At fixed physical period, the compensated seed cutoff variation is on
the actual initial table of any stopped construction of its signed fibres. -/
theorem selectedStagedSeed_cutoffVariation_of_planeFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ κ C d : ℝ, 0 < κ ∧ 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∃ E : SelectedScalarInputWord → ℝ≥0∞, (∑' q, E q) ≤ ENNReal.ofReal (C*|g|) ∧
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
        ∃ V : SelectedPlaneWords,
          (∀ q : SelectedScalarInputWord, ENNReal.ofReal (A^q.1.val) *
            (∫⁻ y, referencePlanar_steinerWeight (2*κ) y ∂(V q.1.val 0 q.2 Fin.elim0).variation) ≤ E q) ∧
          ∀ u : ℕ → ∀ q : SectorWord 0, VM q.1 0,
            (∀ᶠ N in atTop, FiniteWindowCompensatedPlaneSeedFibres (w N) g (u N)) →
            (∀ q : SelectedScalarInputWord,
              Tendsto (fun N => ∫⁻ y, referencePlanar_steinerWeight κ y
                ∂(u N ⟨q.1.val,q.2,Fin.elim0⟩ - V q.1.val 0 q.2 Fin.elim0).variation) atTop (𝓝 0)) := by
  obtain ⟨κ,C,d,hκ,hC,hd,H⟩ := selectedStagedSeed_cutoffPreparedWordVariation P A hA
  refine ⟨κ,C,d,hκ,hC,hd,?_⟩
  intro i g hg D
  obtain ⟨E,hE,H⟩ := H i g hg
  refine ⟨E,hE,?_⟩
  filter_upwards [H] with L hL
  intro hpos w
  obtain ⟨U,V,hV,hUV,hU⟩ := hL hpos
  refine ⟨V,hV,?_⟩
  intro u hu q
  refine (hUV q).congr' ?_
  filter_upwards [hu,hU] with N hN hTable
  obtain ⟨Ua,_,hAux,hRead⟩ := hTable
  have hEq := FiniteWindowCompensatedPlaneSeedFibres.eq_of_auxiliaryWordLimit (w N) g
    (u N) (fun a => U N a.1 0 a.2.1 a.2.2) (fun S a => Ua S a.1 0 a.2.1 a.2.2)
    hN hRead q (hAux ⟨q.1.val,q.2,Fin.elim0⟩)
  rw [hEq]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
