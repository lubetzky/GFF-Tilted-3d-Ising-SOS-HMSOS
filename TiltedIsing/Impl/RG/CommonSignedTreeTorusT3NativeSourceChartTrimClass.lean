-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceClasses
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeSymbols
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

private theorem sourceChart_symbol_one_eq_zero {p : Fin 2 → ℝ × ℝ}
    (U : JetKernel p) (a : Fin 1 → Fin 4) (q : Fin 1 → ℝ × ℝ) : U.symbol 0 a q = 0 := by
  have hOne (b : Fin 1 → JetLeg) (x : Fin 1 → ℤ × ℤ) :
      U.value 1 b x = 0 := U.support 1 b (fun h => by omega) x
  simp only [JetKernel.symbol, hOne, zero_mul, tsum_zero, Finset.sum_const_zero]

/-- On the adapted slow fields, the remainder has the full
symbol with its local Taylor polynomial subtracted. -/
theorem sourceRGAction_sampledTrim_eq_subtraction_of_finiteAt
    (D : AdaptedInfraredCutoffData) (j : ℕ) (K : JetKernel D.shell.p)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell j).FiniteAt κ ρ (infraredScale D.shell j) →
    let s := infraredScale D.shell j
    (sourceRGActionSetoid D j).r (K.trim D.shell j)
      (K.add ((JetKernel.localize D.shell.p s (K.localReadout s)).smul (-1))) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro hTK s
  let R := jetEnlargedSamplingRadius D j
  let W : RenormalizedQuasiparticleInteraction :=
    { lattice := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp,
        fun _ _ _ => by simp⟩
      balanced := fun _ _ _ _ => rfl
      fermiPoint := D.shell.p
      radius := R
      radius_pos := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).1
      separated := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact jetEnlargedSamplingRadius_separated D j
        · rw [momentumTorusDistance_comm]
          exact jetEnlargedSamplingRadius_separated D j
        · exact (hab rfl).elim }
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hR : W.radius < Real.pi / 2 := by
    change R < _
    linarith [(jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).2]
  let J := (JetKernel.localize D.shell.p s (K.localReadout s)).smul (-1)
  have hJ : J.FiniteAt κ ρ s := (JetKernel.localize_finiteAt _ _ _ _ _).smul _
  have hSub : (K.trim D.shell j).LowEquivalent R (K.add J) :=
    jetF54_trim_subtraction D j W hK hκ hρ hs le_rfl
  have hSym := hSub.symbolEquivalent_of_finiteAt W hR hTK (hK.add hJ hs.le) hκ.le hρ hs
  intro n a q hq
  have hq' : JetPhysicalCarrier D.shell.p R a q := by
    refine ⟨fun i => ?_, hq.2⟩
    have hi : Complex.mk (q i).1 (q i).2 ∈ jetAdaptedLowRegion D j := hq.1 i
    have hball := jetAdaptedLowRegion_subset_enlargedBall D j hi
    simpa [Metric.mem_closedBall, dist_zero_right, momentumNorm, Complex.norm_def,
      Complex.normSq_apply, pow_two, R] using hball
  exact hSym n a q hq'

/-- At fixed weight, subtraction preserves equality of the physical
symbols for the entire adapted region. -/
theorem sourceRGAction_sampledTrim_congr_of_finiteAt
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (h : (sourceRGActionSetoid D j).r K L) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell j).FiniteAt κ ρ (infraredScale D.shell j) →
    (L.trim D.shell j).FiniteAt κ ρ (infraredScale D.shell j) →
    (sourceRGActionSetoid D j).r (K.trim D.shell j) (L.trim D.shell j) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro hTK hTL
  let s := infraredScale D.shell j
  let J := (JetKernel.localize D.shell.p s (K.localReadout s)).smul (-1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hJ : J.FiniteAt κ ρ s := (JetKernel.localize_finiteAt _ _ _ _ _).smul _
  have hRead := sourceRGAction_localReadout_congr D j h s
  have hKsub := sourceRGAction_sampledTrim_eq_subtraction_of_finiteAt D j K hκ hρ hK hTK
  have hLsub := sourceRGAction_sampledTrim_eq_subtraction_of_finiteAt D j L hκ hρ hL hTL
  change (sourceRGActionSetoid D j).r (L.trim D.shell j)
    (L.add ((JetKernel.localize D.shell.p s (L.localReadout s)).smul (-1))) at hLsub
  rw [← hRead] at hLsub
  intro n a q hq
  rw [hKsub _ _ _ hq, hLsub _ _ _ hq]
  cases n with
  | zero => simp only [sourceChart_symbol_one_eq_zero]
  | succ n =>
    rw [hK.symbol_add hJ hκ.le hρ hs, hL.symbol_add hJ hκ.le hρ hs, h _ _ _ hq]

end TiltedIsing.Impl.RG
