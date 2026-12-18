-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.Theorem1ModelsReduction
import all TiltedIsing.Impl.V2.FlatInterfaceCutoffPartition
import all TiltedIsing.Impl.V2.FlatInterfaceCutoffTVBound
import all TiltedIsing.Impl.V2.FlatInterfaceCutoffTVProof

/-! # Uniform flat-interface cutoff comparison -/

@[expose] public section

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal

namespace TiltedIsing.V2

theorem uniformFlatInterfaceCutoff : UniformFlatInterfaceCutoffStatement := by
  obtain ⟨bPart, hPart⟩ := flatInterfacePartitionBounds_eventually
  obtain ⟨β₀, hβ₀, hTV⟩ := flatInterface_tv
  intro δ hδ hδlt
  let s : ℝ := δ⁻¹ + 1
  have hs : 0 ≤ s := by dsimp [s]; positivity
  obtain ⟨Ctv, hCtv, hTVs⟩ := hTV s hs
  let b : ℝ := max bPart β₀
  let C : ℝ := max 1 Ctv
  refine ⟨b, C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro β hβ hβb θ₁ θ₂ hθ₁ hθ₂ Θ hΘ M hM A η
    have hbPart : bPart ≤ β := by
      dsimp [b] at hβb
      exact (le_max_left _ _).trans hβb
    have hβlarge : β₀ ≤ β := by
      dsimp [b] at hβb
      exact (le_max_right _ _).trans hβb
    have hPartSeq := hPart β hβ hbPart θ₁ θ₂ Θ hΘ M hM
    have hmargin := flatInterfaceMargin_lt_cutoff_eventually θ₁ θ₂ Θ hΘ M hM
    have hratio : ∀ᶠ n : ℕ+ in atTop,
        (M n : ℝ) / ((n : ℕ) : ℝ)^2 > 1 :=
      hM.eventually_gt_atTop 1
    have hslope₁ : ∀ᶠ n : ℕ+ in atTop,
        (((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ) ≤ s :=
      hΘ.1.eventually (eventually_le_nhds (by
        dsimp [s]
        linarith [hθ₁.2]))
    have hslope₂ : ∀ᶠ n : ℕ+ in atTop,
        (((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ) ≤ s :=
      hΘ.2.eventually (eventually_le_nhds (by
        dsimp [s]
        linarith [hθ₂.2]))
    filter_upwards [hPartSeq, hmargin, hratio, hslope₁, hslope₂]
      with n hnPart hnmargin hnratio hnθ₁ hnθ₂
    dsimp only
    rcases hnPart with ⟨hn, hParts⟩
    obtain ⟨hrootTop, hflatZero, hflatTop⟩ := hParts hn
    have hmarginNat : flatInterfaceTranslateMargin (Θ n).1 (Θ n).2 + 1 ≤ M n :=
      hnmargin
    have hMgt : ((n : ℕ) : ℝ)^2 < (M n : ℝ) := by
      have hn2 : 0 < ((n : ℕ) : ℝ)^2 := by positivity
      exact (one_lt_div hn2).mp hnratio
    have hMposReal : 0 < (M n : ℝ) :=
      lt_trans (by positivity : (0 : ℝ) < ((n : ℕ) : ℝ)^2) hMgt
    have hMpos : 0 < M n := by exact_mod_cast hMposReal
    let m : ℕ+ := ⟨M n, hMpos⟩
    have hMmargin : flatInterfaceTranslateMargin (Θ n).1 (Θ n).2 ≤ (m : ℕ) := by
      dsimp [m]
      omega
    have hTVevent := hTVs hn β hβlarge hnθ₁ hnθ₂ m hMmargin
      hrootTop hflatZero hflatTop
    let E : Set (ℤ × ℤ → ℤ) := interfaceHeightCylinder A η
    have hE : MeasurableSet E := interfaceHeightCylinder_measurable A η
    have hcut := hTVevent E hE
    have hflatAtoms :
        ∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2,
          flatInterfaceRootProbabilityENN β n (Θ n).1 (Θ n).2 (M n) I = 1 := by
      simp only [flatInterfaceRootProbabilityENN, ENNReal.div_eq_inv_mul,
        ENNReal.tsum_mul_left]
      exact ENNReal.inv_mul_cancel hflatZero hflatTop
    have hflatUniv :
        flatInterfaceLaw β n (Θ n).1 (Θ n).2 (M n) Set.univ = 1 := by
      rw [flatInterfaceLaw_apply_rootAtoms β n (Θ n).1 (Θ n).2 (M n)
        Set.univ MeasurableSet.univ]
      simpa only [Set.mem_univ, ite_true] using hflatAtoms
    have hflatE : flatInterfaceLaw β n (Θ n).1 (Θ n).2 (M n) E ≤ 1 := by
      calc
        _ ≤ flatInterfaceLaw β n (Θ n).1 (Θ n).2 (M n) Set.univ :=
          measure_mono (Set.subset_univ E)
        _ = 1 := hflatUniv
    have hflatEtop :
        flatInterfaceLaw β n (Θ n).1 (Θ n).2 (M n) E ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hflatE
    refine ⟨hflatEtop, ?_⟩
    have harea : (torusArea n (Θ n).1 (Θ n).2 : ℝ) =
        ((n : ℕ) : ℝ)^2 + ((n : ℕ) : ℝ) *
          ((((Θ n).1 : ℕ) : ℝ) + (((Θ n).2 : ℕ) : ℝ)) := by
      simp only [torusArea, Nat.cast_mul, Nat.cast_add]
      ring
    let x : ℝ := (torusArea n (Θ n).1 (Θ n).2 : ℝ) / (M n : ℝ)
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hscale : min 1 (Ctv * x) ≤ C * min 1 x := by
      by_cases hx1 : x ≤ 1
      · calc
          min 1 (Ctv * x) ≤ Ctv * x := min_le_right _ _
          _ ≤ C * x := by
            apply mul_le_mul_of_nonneg_right
            · dsimp [C]
              exact le_max_right _ _
            · exact hx
          _ = C * min 1 x := by rw [min_eq_right hx1]
      · have hx1' : 1 ≤ x := le_of_not_ge hx1
        calc
          min 1 (Ctv * x) ≤ 1 := min_le_left _ _
          _ ≤ C := by dsimp [C]; exact le_max_left _ _
          _ = C * min 1 x := by rw [min_eq_left hx1', mul_one]
    have hcut' :
        |(flatInterfaceLaw β n (Θ n).1 (Θ n).2 (M n) E).toReal -
          (interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2 E).toReal| ≤
            C * min 1 x := by
      calc
        _ ≤ min 1 (Ctv * (torusArea n (Θ n).1 (Θ n).2 : ℝ) / (M n : ℝ)) := by
          simpa [m] using hcut
        _ = min 1 (Ctv * x) := by
          congr 1
          dsimp [x]
          ring
        _ ≤ C * min 1 x := hscale
    rw [interfaceHeightCutoffError, ← harea]
    simpa [x] using hcut'

end TiltedIsing.V2

end
