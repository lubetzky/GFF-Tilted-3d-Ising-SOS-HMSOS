-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticSeries
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPreparedRead
import TiltedIsing.Impl.Reference.RecursiveShellReadout
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit

/-! # Signed outgoing coordinate sums on the auxiliary period -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The orderwise auxiliary cut read may be assembled before the next
field division. A single absolute sum over the cuts gives the actual
outgoing coordinate, with the kinetic subtraction applied once. Both
ratios belong to the fixed physical window. -/
theorem finiteWindowOrdinary_preparedCoord_eq_of_auxiliaryCutSums
    (w : Window) (g B : ℝ) (j : ℕ) (hScalar : scalarPart (ordinary w g j B) = 0)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty)
    {I : ℕ → Type*} (cut : (Σ r, I r) → ℂ) (hAbs : Summable fun p => ‖cut p‖) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let C := P.shellCovariance c B j z
    let X := substitute (gmt20NativeShellInput P c B z (ordinary w g j B))
    let Q := nativeReceivingLowModeProjection c B (j+1)
    let read := (basis (irDim c B)).coord u
    let K := localQuadratic c B (fun _ => 0) (fun ω =>
      (z' * Complex.I * P.sqrtDisc, -z' * ((ω : ℤ) : ℂ) * P.sqrtDisc))
    (∀ V, read (Q V) = read V) →
    Summable (fun r => ‖scalarPart (stepLogCoefficient C X r)‖) →
    (∀ r, HasSum (fun i => cut ⟨r,i⟩) (read (stepLogCoefficient C X (r+1)))) →
    (1+z')⁻¹ ^ (u.card/2) * ((∑' p, cut p) - read K) =
      read (Q (gmt20NativeShellInput P c B z' (ordinary w g (j+1) B))) := by
  intro c P z z' C X Q read K hMask hVac hCut
  obtain ⟨_, hPrep⟩ :=
    finiteWindowOrdinary_preparedCoord_hasSum_of_vacuumLog w g B j hScalar u hu hMask hVac
  have hOrder : HasSum (fun r => read (stepLogCoefficient C X (r+1))) (∑' p, cut p) := by
    have hs := hAbs.of_norm
    exact hs.hasSum.sigma hCut
  have hKin : HasSum (fun r : ℕ => if r = 0 then read K else 0) (read K) := hasSum_ite_eq 0 _
  change HasSum (fun r => (1+z')⁻¹ ^ (u.card/2) *
    (read (Q (stepLogCoefficient C X (r+1))) - if r = 0 then read (Q K) else 0)) _ at hPrep
  simp only [hMask] at hPrep
  exact ((hOrder.sub hKin).mul_left ((1+z')⁻¹ ^ (u.card/2))).unique hPrep

/-- The masked ordinary order expansion for a prepared algebra input at a prescribed ratio. -/
theorem finiteWindowOrdinary_logOrder_hasSum_of_maskedRows_atRatio
    (D : AdaptedInfraredCutoffData) (B : ℝ) (j r : ℕ) (z : ℂ)
    (A : Alg (irDim (packet7InitialRadius D) B))
    {I : Type} (Y : I → Alg (irDim (packet7InitialRadius D) B))
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) B))) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let C := P.shellCovariance c B j z
    let Q := nativeReceivingLowModeProjection c B j
    let Q' := nativeReceivingLowModeProjection c B (j+1)
    let b := basis (irDim c B)
    (∀ V, b.coord u (Q' V) = b.coord u V) →
    (∀ v, Summable (fun i => ‖b.coord v (Q (Y i))‖)) →
    (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q A))) →
    HasSum (fun p : Fin (r+1) → I => ((r+1).factorial : ℂ)⁻¹ *
      b.coord u (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (Y (p i)))))))
      (b.coord u (stepLogCoefficient C (substitute A) (r+1))) := by
  intro c P C Q Q' b hMask hs hY
  have hc : 0 < c := by
    have h : 0 < c/2 := packet7InitialRadius_half_pos D
    linarith
  have hQ (V : Alg (irDim c B)) : b.coord u (Q V) = b.coord u V := by
    rw [← hMask (Q V)]
    change b.coord u (nativeReceivingLowModeProjection c B (j+1)
      (nativeReceivingLowModeProjection c B j V)) = _
    rw [nativeReceivingLowModeProjection_succ_apply c B hc j, hMask]
  rw [stepLogCoefficient_eq_cumulant, map_smul, map_smul, smul_eq_mul]
  exact (auxiliaryCumulant_hasSum_of_maskedRows (D := D) (k := r+1) (I := fun _ => I)
    B j z (fun _ => Y) (fun _ => A) (fun _ => hs) (fun _ => hY) (b.coord u) hQ).mul_left _

/-- Masked incoming ordinary words give each auxiliary logarithmic order
as a signed tuple sum on every next-mask coordinate. The covariance uses
the auxiliary period and the physical window's prescribed ratio. -/
theorem finiteWindowOrdinary_logOrder_hasSum_of_auxiliaryMaskedRows
    (w : Window) (g B : ℝ) (j r : ℕ)
    {I : Type} (Y : I → Alg (irDim (packet7InitialRadius w.D) B))
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c B j z
    let A := gmt20NativeShellInput P c B z (ordinary w g j B)
    let Q := nativeReceivingLowModeProjection c B j
    let Q' := nativeReceivingLowModeProjection c B (j+1)
    let b := basis (irDim c B)
    (∀ V, b.coord u (Q' V) = b.coord u V) →
    (∀ v, Summable (fun i => ‖b.coord v (Q (Y i))‖)) →
    (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q A))) →
    HasSum (fun p : Fin (r+1) → I => ((r+1).factorial : ℂ)⁻¹ *
      b.coord u (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (Y (p i)))))))
      (b.coord u (stepLogCoefficient C (substitute A) (r+1))) := by
  intro c P z C A Q Q' b
  exact finiteWindowOrdinary_logOrder_hasSum_of_maskedRows_atRatio w.D B j r z A Y u

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
