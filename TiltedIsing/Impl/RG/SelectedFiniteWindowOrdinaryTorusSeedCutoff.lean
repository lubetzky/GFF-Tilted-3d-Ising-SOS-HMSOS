-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOrdinaryCutoffFibre
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedSpatialSeedAt

/-! # The compensated physical seed provides the ordinary cutoff base -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Every signed grouping of the actual compensated seed has the same
cutoff-free word limits. The geometric field price gives total
variation convergence after division by the fixed positive weight. -/
theorem selectedFiniteWindow_ordinarySeed_cutoffVariation_of_compensatedFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        ∃ V : ∀ q : SectorWord 0, VM q.1 0,
          ∀ (U : ℕ → ∀ q : SectorWord 0, VM q.1 0),
            (∀ᶠ N : ℕ in atTop, FiniteWindowCompensatedSeedFibres ⟨D,L,hL,N⟩ g L hL (U N)) →
            ∀ p : SelectedScalarInputWord, Tendsto (fun N => VectorMeasure.etvDist
              (U N ⟨p.1.val,p.2,Fin.elim0⟩) (V ⟨p.1.val,p.2,Fin.elim0⟩)) atTop (𝓝 0) := by
  obtain ⟨κ,hκ,d,hd,H⟩ := selectedFiniteWindowPhysicalOrdinarySeed_cutoffFibres P 1 1 le_rfl one_pos
  refine ⟨d,hd,?_⟩
  intro i g hg D
  obtain ⟨_,_,_,_,_,hCut⟩ := H i g hg
  filter_upwards [hCut] with L hCut
  intro hL
  obtain ⟨u,v,_,hSigned,_,hLim⟩ := hCut hL
  refine ⟨fun q => v q.1 0 q.2.1 q.2.2,?_⟩
  intro U hU p
  let q : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  have hEq : ∀ᶠ N : ℕ in atTop, U N q = u N q.1 0 q.2.1 q.2.2 := by
    filter_upwards [hU,hSigned] with N hU hS
    ext F hF
    exact (hU q F hF).unique (hS q F hF)
  let T := packet7InitialRadius D/2*L
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
  have h := hLim q
  simp only [one_pow,ENNReal.ofReal_one,one_mul] at h
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun N => ?_)).congr' (hEq.mono fun N hN =>
      congrArg (fun μ => VectorMeasure.etvDist μ (v q.1 0 q.2.1 q.2.2)) hN.symm)
  rw [VectorMeasure.etvDist, ← lintegral_one]
  exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le T κ hκ.le x

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
