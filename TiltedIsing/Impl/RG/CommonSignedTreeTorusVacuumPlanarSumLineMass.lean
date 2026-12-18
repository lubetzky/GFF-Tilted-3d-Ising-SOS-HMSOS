-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPatchSupport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalFourier
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # Uniform spatial row bounds before torus projection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal ContDiff

/-- The same lattice line norm applies at every root and every member
at the common outer scale. The correction's Fourier decay is used in
the plane, before periodization or the momentum-section sampling. -/
theorem vacuumPlanarAbsorbedLine_mass_of_rescaledJets
    {ι : Type*} {C₀ : FirstStepFamilyConstants}
    (F : ι → DressedDispersionSourceFastFamily)
    (z : ∀ i, DressedSourceParameter (F i).s₀.val (F i).bStar)
    (O : ι → AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hscale : ∀ i, infraredScale (O i).shell 0 = s)
    (K : ∀ i, FirstStepFamilyData (DressedSourceParameter (F i).s₀.val (F i).bStar) C₀)
    (hK : ∀ i x, (K i).covariance.kernel (z i) x = dressedSourceFastSpatialMatrixElement (F i) (z i) x)
    (j : Fin 2) (I A B : ℝ) (hI : 0 < I) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hreg : ∀ i w,
      ContDiff ℝ ∞ (physicalTorusUVLocalCorrection (sourceFastSetup (F i) (z i)) (O i) j w) ∧
      ∀ q ∈ Function.support (physicalTorusUVLocalCorrection (sourceFastSetup (F i) (z i)) (O i) j w),
        momentumNorm ((O i).A q) ≤ 2 * infraredScale (O i).shell 0)
    (hjets : ∀ i w, ShellRescaledGevreyJets
      (physicalTorusUVLocalCorrection (sourceFastSetup (F i) (z i)) (O i) j w)
      (infraredScale (O i).shell 0) A B) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ i x,
      let f := physicalVacuumNativeLatticeRow (F i) (z i) (O i) j
      Summable (fun y => ‖f y‖) ∧
      (∑' y, vacuumPlanarAbsorbedLine f x y) ≤ ENNReal.ofReal G := by
  let P i := sourceFastSetup (F i) (z i)
  obtain ⟨M,d,hM,hd,hdec⟩ := physicalTorusUVLocalCorrection_pointwise_of_rescaledJets
    O P j I A B hI hA hB hinv hreg hjets 0 0
  obtain ⟨R,hR,hBnd⟩ := infraredWeightedL1_le_of_decay d 1 hd one_pos
  let G := 8 * Real.exp 2 * (C₀.rowMass + 2 * (R*M/s))
  have hG : 0 ≤ G := by dsimp [G]; have := C₀.rowMass_pos; positivity
  refine ⟨G,hG,?_⟩
  intro i x f
  let g w (x : HexCoord) :=
    shellInverseFourierInterpolation (physicalTorusUVLocalCorrection (P i) (O i) j w) (x.1,x.2)
  let E w (x : HexCoord) := Real.exp (d/2 * Real.sqrt (s * momentumNorm (x.1,x.2))) * ‖g w x‖
  have hbound (w : Fin 2) : Summable (fun x => ‖g w x‖) ∧ (∑' x, ‖g w x‖) ≤ R*M/s := by
    have hg (x : HexCoord) : ‖g w x‖ ≤ M*s * Real.exp (-d * Real.sqrt (s * momentumNorm (x.1,x.2))) := by
      simpa only [g, shellMultiPartial, shellPartialXIterate, shellPartialYIterate, Nat.add_zero,
        pow_one, hscale i] using hdec i w (x.1,x.2)
    obtain ⟨he,he'⟩ := hBnd s (M*s) hs hs₁ (by positivity) (g w) hg
    have hm (x : HexCoord) : ‖g w x‖ ≤ E w x := by
      apply le_mul_of_one_le_left (norm_nonneg _)
      exact Real.one_le_exp (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    have hf := he.of_nonneg_of_le (fun _ => norm_nonneg _) hm
    refine ⟨hf, (hf.tsum_le_tsum hm he).trans (he'.trans_eq ?_)⟩
    field_simp [hs.ne']
  let outer := dressedSourceFastSpatialMatrixElement (F i) (z i)
  have houter : Summable (fun x => ‖outer x‖) ∧ (∑' x, ‖outer x‖) ≤ C₀.rowMass := by
    have h := (K i).fastSpatialWeightedMass (z i)
    have hpoint (x : HexCoord) : ‖(K i).covariance.kernel (z i) x‖ ≤
        firstIntegrationSpatialWeight C₀.rowExponent x * ‖(K i).covariance.kernel (z i) x‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
        (mul_nonneg C₀.rowExponent_pos.le (Real.sqrt_nonneg _)))
    have hs := h.1.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
    rw [show outer = (K i).covariance.kernel (z i) from (funext (hK i)).symm]
    exact ⟨hs,(hs.tsum_le_tsum hpoint h.1).trans h.2⟩
  let envelope (x : HexCoord) := ‖outer x‖ + ∑ w, ‖g w x‖
  have henv : Summable envelope := houter.1.add (summable_sum fun w _ => (hbound w).1)
  have hnorm (x : HexCoord) : ‖f x‖ ≤ envelope x := by
    apply (norm_add_le _ _).trans
    apply add_le_add_right
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro w _
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hf := henv.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have hmass : (∑' x, ‖f x‖) ≤ C₀.rowMass + 2*(R*M/s) := by
    refine (hf.tsum_le_tsum hnorm henv).trans ?_
    change (∑' x : HexCoord, (‖outer x‖ + ∑ w, ‖g w x‖)) ≤ _
    rw [houter.1.tsum_add (summable_sum fun w _ => (hbound w).1),
      Summable.tsum_finsetSum (fun w _ => (hbound w).1), Fin.sum_univ_two, two_mul]
    exact add_le_add houter.2 (add_le_add (hbound 0).2 (hbound 1).2)
  refine ⟨hf, ?_⟩
  rw [vacuumPlanarAbsorbedLine_row_sum,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hf]
  have hnonneg : 0 ≤ C₀.rowMass + 2*(R*M/s) := by have := C₀.rowMass_pos; positivity
  calc
    _ ≤ (8 * ENNReal.ofReal (Real.exp 2)) * ENNReal.ofReal (C₀.rowMass + 2*(R*M/s)) :=
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hmass) bot_le
    _ = ENNReal.ofReal G := by
      unfold G
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
        ENNReal.ofReal_ofNat]

end TiltedIsing.Impl.RG.Packet3

