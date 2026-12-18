-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVConnectedScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import all TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Tactic

/-! # Signed scalar and connected action of the actual stopped array -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeSourceAugmentationTopRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

/-- Exact normalized stopped action, using the finite connected logarithm. -/
@[expose] def physicalT3SourceStoppedAction (W : Algebra 2) : Algebra 2 :=
  finiteVolumeConnectedInteraction ((grassmannScalarPart 2 W)⁻¹ • W)

/-- Recover a stopped polynomial from its augmentation and connected action. -/
theorem physicalT3_sourceStoppedAction_exp {W : Algebra 2} (hEven : GrassmannEven W)
    (hAug : grassmannScalarPart 2 W ≠ 0) :
    NormedSpace.exp (physicalT3SourceStoppedAction W) = (grassmannScalarPart 2 W)⁻¹ • W := by
  let Y := (grassmannScalarPart 2 W)⁻¹ • W
  have hY : grassmannScalarPart 2 Y = 1 := by
    change grassmannScalarPart 2 ((grassmannScalarPart 2 W)⁻¹ • W) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hAug]
  obtain ⟨hn, he⟩ := finiteVolume_exp_connectedInteraction Y
    ((Algebra.even 2).smul_mem hEven _) hY
  let rat : NormedAlgebra ℚ (Algebra 2) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact (lastMode_exp_eq_nilpotent _ hn).trans he

/-- The connected action is even, so the terminal exponential can be
split at the empty-source action without any inverse Berezin value. -/
theorem physicalT3_sourceStoppedAction_even {W : Algebra 2} (hEven : GrassmannEven W) :
    GrassmannEven (physicalT3SourceStoppedAction W) := by
  let A := Algebra.even 2
  have hY : GrassmannEven ((grassmannScalarPart 2 W)⁻¹ • W) := A.smul_mem hEven _
  unfold physicalT3SourceStoppedAction finiteVolumeConnectedInteraction
  exact A.sum_mem fun i _ => A.smul_mem (A.pow_mem (A.sub_mem hY A.one_mem) _) _

/-- Signed scalar increments through regular shells and the terminal step,
on the actual compensated polynomial. The UV compensation determinant
is common to all source amplitudes and stays outside the scalar logarithm. -/
theorem physicalT3_sourceStoppedAugmentation_of_orders
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ} {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (frame : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes)
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E)
    (hDet : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0) :
    let A := movingNativeChart O
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites E X
    let uv k := physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites X 0 k
    let shell j k := physicalT3NativeRegularVacuumOrder G A u UV j k
    let terminal k := physicalT3NativeTerminalVacuumOrder G A u J selected UV k
    Summable (fun k => ‖uv k‖) →
    (∀ j < J, Summable (fun k => ‖shell j k‖)) →
    Summable (fun k => ‖terminal k‖) →
    let W := physicalT3NativeStoppedPolynomial G A u J selected UV
    GrassmannEven W ∧
      grassmannScalarPart 2 W = (∏ i, physicalTorusUVJetFactor G frame O 0 i) *
        Complex.exp ((∑' k, uv k) + (∑ j ∈ Finset.range J, ∑' k, shell j k) + ∑' k, terminal k) := by
  intro A UV uv shell terminal hUV hReg hTerm W
  have hEven := physicalTorusCompensatedUVPolynomial_even F β ξ hT G frame O cut r G.sites E X
  have hW : GrassmannEven W := by
    dsimp only [W]
    rw [physicalT3NativeStoppedPolynomial_eq_interaction_mul_bare]
    refine (physicalT3_nativeStoppedInteraction_even_of_uvEven G A u J selected UV hEven).mul ?_
    rw [← Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
    exact quadraticExp_even _
  let d := ∏ i, physicalTorusUVJetFactor G frame O 0 i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hDet i
  have hU := physicalTorusUVVacuum_eq_exp_siteOrders_of_summable
    F β ξ hT G frame O cut r G.sites (0 : JetFlowLocalVector) X 0 hDet hUV
  have hU' : grassmannScalarPart G.modes UV = Complex.exp (Complex.log d + ∑' k, uv k) := by
    rw [Complex.exp_add, Complex.exp_log hd]
    exact hU
  obtain ⟨hPrefix, hn⟩ :=
    physicalT3_nativeRegularVacuum_of_summableOrders G A u UV hEven J _ hU' hReg J le_rfl
  have ht := physicalT3_nativeTerminalVacuum_of_summableOrders G A u J selected UV hEven hn hTerm
  refine ⟨hW, ?_⟩
  rw [ht, hPrefix, ← Complex.exp_add]
  rw [show (Complex.log d + (∑' k, uv k) + (∑ j ∈ Finset.range J, ∑' k, shell j k)) +
    (∑' k, terminal k) = Complex.log d + ((∑' k, uv k) +
      (∑ j ∈ Finset.range J, ∑' k, shell j k) + ∑' k, terminal k) by abel,
    Complex.exp_add, Complex.exp_log hd]

end

end TiltedIsing.Impl.RG.Packet3
