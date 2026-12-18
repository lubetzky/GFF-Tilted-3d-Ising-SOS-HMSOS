-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import all TiltedIsing.Impl.Reference.C3WardVacuumIntegratedRows
import Mathlib.Tactic

/-! # Residual winding bound through a limit of finite-volume Gram matrices -/

public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- A residual cube integral inherits the winding estimate when the
comparison covariance is an entrywise limit of Gram matrices. The
comparison volumes can use different Hilbert spaces. -/
theorem wardResidualIntegral_lift_defect_le_of_gramLimit
    {V H I : Type*} [Fintype V] [LinearOrder V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {l : Filter I} [l.NeBot] {E : I → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    {q degree : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
    (hS : S ∈ wickSpanningTrees (V := V)) (h : ContractionHistory q S.toList.length)
    (hdegree : q - S.toList.length ≤ degree)
    (A B : Fin q → H) (A' B' : ∀ k, Fin q → E k)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hA' : ∀ᶠ k in l, ∀ i, ‖A' k i‖ ≤ 1) (hB' : ∀ᶠ k in l, ∀ i, ‖B' k i‖ ≤ 1)
    (P : Matrix (Fin q) (Fin q) ℂ)
    (hlim : ∀ i j, Tendsto (fun k => ⟪A' k i, B' k j⟫_ℂ) l (𝓝 (P i j)))
    (K c R len : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hlen : 0 ≤ len)
    (hshort : len < R → ∀ᶠ k in l, ∀ i j,
      ‖⟪A' k (contractionResidualBlack h i), B' k (contractionResidualWhite h j)⟫_ℂ -
        ⟪A (contractionResidualBlack h i), B (contractionResidualWhite h j)⟫_ℂ‖ ≤
        K * Real.exp (-c * R)) :
    let J (D : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w D t h).det
    (4 / 5 : ℝ)^degree * ‖J P - J (fun i j => ⟪A i, B j⟫_ℂ)‖ ≤
      max (250*K) 2 * Real.exp (-c*R) * Real.exp (c*len) := by
  intro J
  let Q : Matrix (Fin q) (Fin q) ℂ := fun i j => ⟪A i, B j⟫_ℂ
  let Q' (k : I) : Matrix (Fin q) (Fin q) ℂ := fun i j => ⟪A' k i, B' k j⟫_ℂ
  have hJ : Continuous J := TiltedIsing.Impl.Reference.wardVacuumResidualIntegral_continuous S hS b w h
  have hT : Tendsto Q' l (𝓝 P) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hlim i)
  have hLim := (((hJ.tendsto P).comp hT).sub_const (J Q)).norm.const_mul ((4/5 : ℝ)^degree)
  have hshort' : ∀ᶠ k in l, len < R → ∀ i j,
      ‖Q' k (contractionResidualBlack h i) (contractionResidualWhite h j) -
        Q (contractionResidualBlack h i) (contractionResidualWhite h j)‖ ≤ K * Real.exp (-c * R) := by
    by_cases hR : len < R
    · exact (hshort hR).mono (fun _ hk _ => hk)
    · exact Eventually.of_forall (fun _ h => (hR h).elim)
  apply le_of_tendsto hLim
  filter_upwards [hA', hB', hshort'] with k hkA hkB hk
  exact wickResidualIntegral_lift_defect_le S b w hS h hdegree A B (A' k) (B' k)
    hA hB hkA hkB K c R len hK hc hlen hk

end TiltedIsing.Impl.RG.Weak51.WardMerger
