-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingSourceTrim

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredSourceStencil
import Mathlib.Tactic

/-! # The moving sampler in the actual positive-source recursion -/

public section

open Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The sampler and the exterior average commute with moving kernel
limits at the singleton word. Every other degree carries the same
untrimmed coefficient through the finite and production steps. -/
theorem KernelChart.tendsto_item5FiniteSourceTrim_of_dominated (D : KernelChart)
    (j : ℕ) (hvalid : D.sampler.Valid D.shell (j + 1))
    (e : CoefficientRgEdge) (KF : Item5Cutoff → Raw) (K : Raw) (A : SourceBilinearKernel)
    (s : ℝ) (hs : 0 < s) (hts : infraredScale D.shell (j + 1) ≤ s)
    (hK : ∀ a, (∑' u : (Fin 2 → JetMultiIndex) × (Fin 2 → Pt), ENNReal.ofReal
      (‖bilinear e K a u.1 u.2‖ * s ^ (∑ i, (u.1 i).order) *
        (1 + s * ∑ i, momentumNorm (rgIntegerDisplacement (u.2 i))))) < ⊤)
    (hA : ∀ a, (∑' u : (Fin 2 → JetMultiIndex) × (Fin 2 → Pt), ENNReal.ofReal
      (‖A a u.1 u.2‖ * s ^ (∑ i, (u.1 i).order) *
        (1 + s * ∑ i, momentumNorm (rgIntegerDisplacement (u.2 i))))) < ⊤)
    (hconv : ∀ n l x, Tendsto (fun F => KF F n l x) Item5Cutoff.exhaustion (𝓝 (K n l x)))
    (hdom : ∀ a, ∀ᶠ F in Item5Cutoff.exhaustion,
      ∀ x, ‖bilinear e (KF F) a (fun _ => JetMultiIndex.zero) x -
        bilinear e K a (fun _ => JetMultiIndex.zero) x‖ ≤ ‖A a (fun _ => JetMultiIndex.zero) x‖)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    Tendsto (fun F : Item5Cutoff => D.item5FiniteSourceTrim (j + 1) (F.1.sourceTrim j) e
      (KF F) n l x) Item5Cutoff.exhaustion (𝓝 (D.sourceR (j + 1) e K n l x)) := by
  by_cases hn : n = 2
  · subst n
    let sampler : JetSamplingKernel := D.sampler
    let lπ (π : Equiv.Perm (Fin 2)) := fun i => (l (π i)).1
    let mπ (π : Equiv.Perm (Fin 2)) := fun i => (l (π i)).2
    let xπ (π : Equiv.Perm (Fin 2)) := (fun i => x i - anchor e) ∘ π
    have hbilin (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (y : Fin 2 → Pt) :
        Tendsto (fun F => bilinear e (KF F) a m y) Item5Cutoff.exhaustion
          (𝓝 (bilinear e K a m y)) := hconv 2 _ _
    have hlim (π : Equiv.Perm (Fin 2)) := item5_finiteBilinearTrim_tendsto_of_dominated
      (S := sampler) D.shell j hvalid (fun F => bilinear e (KF F) (lπ π))
      (bilinear e K (lπ π)) (A (lπ π)) s hs hts (hK _) (hA _) (hbilin _) (hdom _) (mπ π) (xπ π)
    have hsum := (tendsto_const_nhds (x := ((2 : ℕ).factorial : ℂ)⁻¹)).mul
      (tendsto_finsetSum Finset.univ fun π _ =>
        (tendsto_const_nhds (x := (Equiv.Perm.sign π : ℂ))).mul (hlim π))
    have cancel (a b : ℂ) : a + (b - a) = b := by abel
    simpa only [lπ, mπ, xπ, KernelChart.item5FiniteSourceTrim, KernelChart.sourceR, sourceRGRawAdd,
      sourceRGRawSub, liftBilinear, sourceRGRawSector, dite_true, bilinear, sub_add_cancel, cancel,
      sourceBilinearAlternating, jetKernelOneStepAlternating, Function.comp_def, Prod.mk.eta] using hsum
  · have hprod : D.sourceR (j + 1) e K n l x = K n l x := by
      simp only [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear,
        sourceRGRawSector, dite_eq_right hn, sub_self, add_zero]
    simpa only [D.item5FiniteSourceTrim_eq_of_degree_ne_two _ _ _ _ _ _ _ hn, hprod] using hconv n l x

end TiltedIsing.Impl.RG.Packet3
