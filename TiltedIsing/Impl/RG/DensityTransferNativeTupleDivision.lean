-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeTuple
public import TiltedIsing.Impl.RG.DensityTransferWordRescale
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim

/-! # Field division in a fixed native transfer tuple -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The native coefficient's input divisors act on exactly the same
vertices as field division of the moving signed words. The tuple
retains its rooted logarithmic factorial. -/
theorem selectedNativeTransferTuple_divided_coord_eq_cumulant
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ k, Even (f k))
    (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (hDirs : ∀ k l, (dirs k l).length ≤ 2)
    (keep : Fin m ≃ Σ k, Fin (src k)) (q : Fin m → ℤ × ℤ)
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation] (d : Fin (r+1) → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L)))
    (hu : u.Nonempty) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let w : Window := ⟨D, L, hL, 0⟩
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let read := (basis _).coord u
    let Valid := {S : ∀ k, Finset (Fin (f k)) //
      0 < ∑ k, (S k).card ∧ NativePositionSlotsBalanced β S}
    let K (S : Valid) := nativePositionRetainedSubsetOfSlots hf β S
    let ν (S : Valid) := (K S).coefficient (nativePositionShellGeometryT D g j L)
      0 dirs keep U d 1
    let input k := finiteWindowTransferWord w (β k) (dirs k)
      (fun l => q (keep.symm ⟨k,l⟩)) (U k)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (∑ S : Valid, read (finiteWindowTransferWord w (K S).colors ((K S).directions dirs) q (ν S))) =
      (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun k => splitAlg (substitute (rescaleEven (d k) (input k)))))) := by
  classical
  intro D c T w C read Valid K ν input hConserve
  let G := nativePositionShellGeometryT D g j L
  let base (S : Valid) := (K S).coefficient G 0 dirs keep U (fun _ => 1) 1
  let price := ∏ k, d k^(f k/2)
  obtain ⟨_, κ₀, _, hκ₀, hMass⟩ := selectedPositionTorusRetainedSubset_weightedMass_of_inputMass P
  have hCoeff (S : Valid) :
      read (finiteWindowTransferWord w (K S).colors ((K S).directions dirs) q (ν S)) =
        price * read (finiteWindowTransferWord w (K S).colors ((K S).directions dirs) q (base S)) := by
    let : IsFiniteMeasure (base S).variation :=
      ((hMass i g j hz hL 0 le_rfl hκ₀.le (K S) 0 dirs hDirs hf keep (fun _ => 1) 1).1 U).1
    have hScale : ν S = price • base S := by
      simpa only [one_mul] using (K S).coefficient_eq_smul_unit G 0 dirs keep U d 1
    rw [hScale]
    exact finiteWindowTransferWord_coord_smul w (K S).colors ((K S).directions dirs)
      q (base S) price u
  simp_rw [hCoeff, ← Finset.mul_sum]
  have h := selectedNativeTransferTuple_coord_eq_cumulant P i g j hz hL
    hf β dirs hDirs keep q U u hu hConserve
  change (∑ S : Valid,
      read (finiteWindowTransferWord w (K S).colors ((K S).directions dirs) q (base S))) =
      (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun k => splitAlg (substitute (input k))))) at h
  rw [h]
  let F := centeredCumulantTest C (n := r+1) read
  have hDiv (k : Fin (r+1)) : rescaleEven (d k) (input k) = d k^(f k/2) • input k := by
    rw [← finiteWindowTransferWord_rescale]
    refine (basis _).ext_elem fun v => ?_
    change (basis _).coord v _ = (basis _).coord v (d k^(f k/2) • input k)
    rw [map_smul, smul_eq_mul]
    exact finiteWindowTransferWord_coord_smul w (β k) (dirs k) (fun l => q (keep.symm ⟨k,l⟩))
      (U k) (d k^(f k/2)) v
  have hF : F (fun k => rescaleEven (d k) (input k)) = price * F input := by
    simp_rw [hDiv]
    exact F.map_smul_univ (fun k => d k^(f k/2)) input
  have hValue : read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun k => splitAlg (substitute (rescaleEven (d k) (input k)))))) =
      price * read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun k => splitAlg (substitute (input k))))) := by
    simpa only [F, centeredCumulantTest_apply] using hF
  rw [hValue]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
