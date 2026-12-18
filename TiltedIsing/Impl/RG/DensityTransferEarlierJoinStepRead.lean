-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeTupleDivision
public import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The native rooted order with both source slots reads on the same
incoming-divided measures used in the receiving mass bound. -/
theorem selectedNativeTwoSourceTransferTuple_coord_eq_cumulant
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ k, Even (f k))
    (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (hDirs : ∀ k l, (dirs k l).length ≤ 2)
    (keep : Fin 2 ≃ Σ k, Fin (src k)) (q : Fin 2 → ℤ × ℤ)
    (U : ∀ k, VM (f k) (src k)) [∀ k, IsFiniteMeasure (U k).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L)))
    (hu : u.Nonempty) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let w : Window := ⟨D, L, hL, 0⟩
    let G := nativePositionShellGeometryT D g j L
    let d (k : Fin (r+1)) := if k = 0 then (nativeDivisor D g j)⁻¹ else 1
    let V k := d k^(f k/2) • U k
    let X k := finiteWindowTransferWord w (β k) (dirs k)
      (fun l => q (keep.symm ⟨k,l⟩)) (U k)
    (∀ y, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T y l) =
      ∏ l, finiteWindowTransferCharacter T y (q l)) →
    (∑ K : NativePositionRetainedSubset f β, (basis _).coord u
      (finiteWindowTransferWord w K.colors (K.directions dirs) q (K.coefficient G 0 dirs keep V (fun _ => 1) 1))) =
      (r.factorial : ℂ)⁻¹ * (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal (nativeReceivingCovariance D g L j))
        (fun k => splitAlg (substitute (rescaleEven (d k) (X k)))))) := by
  classical
  intro D c T w G d V X hConserve
  letI (k : Fin (r+1)) : IsFiniteMeasure (V k).variation := by
    dsimp [V]
    infer_instance
  let e := nativePositionRetainedSubsetSlotsEquiv hf β
  let F (K : NativePositionRetainedSubset f β) :=
    (basis _).coord u (finiteWindowTransferWord w K.colors (K.directions dirs) q
      (K.coefficient G 0 dirs keep V (fun _ => 1) 1))
  change (∑ K, F K) = _
  rw [← e.sum_comp F]
  have h := selectedNativeTransferTuple_coord_eq_cumulant P i g j hz hL
    hf β dirs hDirs keep q V u hu hConserve
  have hWord (k : Fin (r+1)) :
      finiteWindowTransferWord w (β k) (dirs k) (fun l => q (keep.symm ⟨k,l⟩)) (V k) =
        rescaleEven (d k) (X k) :=
    finiteWindowTransferWord_rescale w (β k) (dirs k) (fun l => q (keep.symm ⟨k,l⟩)) (U k) (d k)
  let test (Y : Fin (r+1) → Alg (irDim c L)) :=
    (r.factorial : ℂ)⁻¹ * (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal (nativeReceivingCovariance D g L j)) (fun k => splitAlg (substitute (Y k)))))
  exact h.trans (congrArg test (funext hWord))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
