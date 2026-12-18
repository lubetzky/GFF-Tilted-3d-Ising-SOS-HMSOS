-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedIntegratedRow
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedRowVolume
import all TiltedIsing.Impl.Reference.C3WardVacuumIntegratedRows

/-! # Continuity of the fast integrands before taking the plane limit -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- Assign zero to the pinned root and the corresponding integration
variable to each other vertex. Evaluation at every vertex is continuous. -/
theorem packet7C3_pinnedTreePosition_continuous
    {n : ℕ} (root i : Fin (n+1)) :
    Continuous (fun y : {k : Fin (n+1) // k ≠ root} → ℝ × ℝ =>
      if hi : i ≠ root then y ⟨i,hi⟩ else 0) := by
  by_cases hi : i ≠ root
  · simp only [dite_eq_left hi]
    exact continuous_apply (⟨i,hi⟩ : {k : Fin (n+1) // k ≠ root})
  · simp only [dite_eq_right hi]
    exact continuous_const

/-- The product of the selected covariances and interpolated residual
determinant is continuous in all input positions at fixed period. -/
theorem packet7C3OccupiedFastFactors_continuous
    {X V : Type*} [TopologicalSpace X] [Fintype V] [LinearOrder V] {m t : ℕ}
    (P : GMT20Parameters) (s L : ℝ) (j : ℕ) (z : ℂ)
    (A : GaussianOccurrenceFamily V (m+m+t)) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length) (χ ψ : Fin m → Bool)
    (x y : X → Fin m → ℝ × ℝ) (hx : Continuous x) (hy : Continuous y) :
    let C u := packet7C3OccupiedProbeMatrix P s L j z χ ψ (x u) (y u)
    Continuous (fun u => (A.wickSign * (contractionHistorySign H : ℂ)) *
      contractionCovarianceProduct (C u) H *
      ∫ v in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S A.blackVertex A.whiteVertex (C u) v H).det) := by
  intro C
  let Y := (Fin m → ℝ × ℝ) × (Fin m → ℝ × ℝ)
  let M (w : Y) := packet7C3OccupiedProbeMatrix P s L j z χ ψ w.1 w.2
  have hM : Continuous M := (occupiedProbeMatrix_continuous_bounded P s L j z χ ψ).1
  have hC : Continuous C := by
    change Continuous (M ∘ fun u => (x u,y u))
    exact hM.comp (hx.prodMk hy)
  let D (M : Matrix (Fin m) (Fin m) ℂ) :=
    ∫ v in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S A.blackVertex A.whiteVertex M v H).det
  have hD : Continuous D := wardVacuumResidualIntegral_continuous S hS A.blackVertex A.whiteVertex H
  have hB : Continuous (fun M : Matrix (Fin m) (Fin m) ℂ => contractionCovarianceProduct M H) :=
    wardVacuumContractionProduct_continuous H
  exact ((hB.comp hC).const_mul _).mul (hD.comp hC)

end TiltedIsing.Impl.Reference
