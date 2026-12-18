-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowOrderedLimit
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopProbeMass
import Mathlib.Tactic

/-! # Finite-box period limit of the two actual clipped readouts -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology TwoBlock

/-- The fixed contour-box values of the two rooted scalar probes. -/
noncomputable def topBoxPlaneClippedPair (N : ℕ) (v : ℝ) (s : ℕ) (d : ℝ) : ℂ × ℂ :=
  (∑ x₂ ∈ topReadoutBox N, ∑ x₃ ∈ topReadoutBox N, ∑ x₄ ∈ topReadoutBox N,
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        topBoxPlaneClippedWord (m := 2) N v d s (localizedQuarticWord x₂ x₃ x₄ σ),
    ∑ r ∈ topReadoutBox N, (r.1 : ℂ) *
      topBoxPlaneClippedWord (m := 1) N v d s (planeTopKineticProbe r))

private theorem quarticPermutationTerm_eq_lifted (n : ℕ) (V : Alg (pairCount n))
    (x₂ x₃ x₄ : Position) (σ : Equiv.Perm (Fin 4)) :
    quarticPermutationTerm n V x₂ x₃ x₄ σ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * liftedKernel n (localizedQuarticWord x₂ x₃ x₄ σ) V := by
  dsimp only [quarticPermutationTerm]
  rw [phaseStrippedKernel_eq_liftedKernel_div, mul_assoc, div_mul_cancel₀]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => Complex.exp_ne_zero _

private theorem kineticLiftedTerm_eq (n : ℕ) (V : Alg (pairCount n)) (r : Position) :
    -Complex.I * (((r.1 : ℂ) * Complex.I * positionCharacter (fermiPoint 0) r) *
      rootedQuadratic n V 0 r) =
      (r.1 : ℂ) * liftedKernel n (planeTopKineticProbe r) V := by
  have hphase (x : Position) : fermiPhase 0 x = 1 := by
    simp [fermiPhase, fermiPoint, positionCharacter]
  change -Complex.I * (((r.1 : ℂ) * Complex.I * fermiPhase 0 r) *
    phaseStrippedKernel n V (planeTopKineticProbe r)) = _
  rw [phaseStrippedKernel_eq_liftedKernel_div]
  have he (j : Fin 2) : fermiPhase (planeTopKineticProbe r j).2 (planeTopKineticProbe r j).1 = 1 := by
    fin_cases j <;> exact hphase _
  simp only [hphase, he, Finset.prod_const_one, div_one, mul_one]
  calc
    _ = -(Complex.I * Complex.I) * ((r.1 : ℂ) * liftedKernel n (planeTopKineticProbe r) V) := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]

/-- At fixed clipping radius the actual first-step pair converges
to the corresponding signed contour-box cumulant readouts. -/
theorem topClippedPair_tendsto_boxContour {N : ℕ} {d : ℝ} (hd : d ≤ N)
    (v : ℝ) (s : ℕ) :
    Tendsto (fun n => topClippedPair n v s d) atTop (𝓝 (topBoxPlaneClippedPair N v s d)) := by
  classical
  let Y (n : ℕ) := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
    (topClippedLogCoefficient n v s d)
  have hQ (x₂ x₃ x₄ : Position) (σ : Equiv.Perm (Fin 4)) :
      Tendsto (fun n : ℕ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        liftedKernel n (localizedQuarticWord x₂ x₃ x₄ σ) (Y n)) atTop
        (𝓝 (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          topBoxPlaneClippedWord (m := 2) N v d s (localizedQuarticWord x₂ x₃ x₄ σ))) := by
    refine (topClippedLiftedWord_tendsto_boxContour (m := 2) hd v s _ 0 (σ 0) rfl ?_).const_mul _
    intro i j he
    exact σ.injective (congrArg Prod.snd he)
  have hK (r : Position) :
      Tendsto (fun n : ℕ => (r.1 : ℂ) * liftedKernel n (planeTopKineticProbe r) (Y n)) atTop
        (𝓝 ((r.1 : ℂ) * topBoxPlaneClippedWord (m := 1) N v d s (planeTopKineticProbe r))) := by
    by_cases hr : r = 0
    · subst r
      simpa only [Prod.fst_zero, Int.cast_zero, zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · refine (topClippedLiftedWord_tendsto_boxContour (m := 1) hd v s _ 0 0 rfl ?_).const_mul _
      intro i j he
      fin_cases i <;> fin_cases j <;> try rfl
      · exact False.elim (hr (neg_eq_zero.mp (congrArg Prod.fst he).symm))
      · exact False.elim (hr (neg_eq_zero.mp (congrArg Prod.fst he)))
  have hq := tendsto_finsetSum (topReadoutBox N) (fun x₂ _ =>
    tendsto_finsetSum (topReadoutBox N) (fun x₃ _ =>
      tendsto_finsetSum (topReadoutBox N) (fun x₄ _ =>
        tendsto_finsetSum Finset.univ (fun σ _ => hQ x₂ x₃ x₄ σ))))
  have hk := tendsto_finsetSum (topReadoutBox N) (fun r _ => hK r)
  have hlim := hq.prodMk_nhds hk
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (2 * N)] with n hn
  rw [topClippedPair_eq_box (by omega : 2 * N ≤ n + 2) (by omega : N < n + 2) hd]
  simp only [quarticPermutationTerm_eq_lifted, Finset.mul_sum, kineticLiftedTerm_eq, Y]

end TiltedIsing.Impl.Reference.GMT17Native
