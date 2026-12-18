-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPreparedWords
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory

/-! # Incoming normalization at the physical preparation boundary -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Dimers Filter Grassmann Lozenge Weak51
open scoped Topology

variable {T : RGTorusShape} {E : Finset CoefficientRgEdge}
variable (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
variable (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)

/-- At a positive boundary the connected interaction and the signed kinetic
bilinear exponentiate to the independently prepared unnormalized input,
divided by the incoming vacuum. The same physical field map acts on both. -/
theorem preparedInteraction_exp_succ (k : ℕ) (X : CoefficientRgFiniteSource E)
    (hEven : GrassmannEven (moment G A V Z (k + 1) X))
    (hVac : grassmannScalarPart G.modes (moment G A V Z (k + 1) X) ≠ 0) :
    let Y := moment G A V Z (k + 1) X
    let W := preparedInteraction G A V Z (k + 1) X
    let J := kineticSubtraction G A V (k + 1)
    IsNilpotent W ∧ IsNilpotent.exp W =
      (grassmannScalarPart G.modes Y)⁻¹ •
        fieldMap G A V (k + 1) (Y * bilinearExp G.modes J) := by
  intro Y W J
  let aug := grassmannScalarPart G.modes
  have hY : aug ((aug Y)⁻¹ • Y) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hVac]
  obtain ⟨hNil, hExp⟩ := finiteVolume_exp_connectedInteraction _ (hEven.smul _) hY
  let B := bilinearForm G.modes J
  have hB : IsNilpotent B := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hComm : Commute (connected G Y) B := ((bilinearForm_even _).commute _).symm
  have hSum := hComm.isNilpotent_add hNil hB
  have hW : W = fieldMap G A V (k + 1) (connected G Y + B) := by
    simp [W, preparedInteraction, Y, B, J]
  refine ⟨hW.symm ▸ hSum.map _, ?_⟩
  rw [hW, ← IsNilpotent.map_exp hSum, IsNilpotent.exp_add_of_commute hComm hNil hB,
    show IsNilpotent.exp (connected G Y) = (aug Y)⁻¹ • Y from hExp,
    show IsNilpotent.exp B = bilinearExp G.modes J from
      (bipartiteBilinearExp_eq_nilpotent_exp _).symm, smul_mul_assoc, map_smul]

private theorem connected_smul (Y : Algebra G.modes) {c : ℂ} (hc : c ≠ 0) :
    connected G (c • Y) = connected G Y := by
  unfold connected
  rw [map_smul, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- The two evaluations at the first boundary have the same outgoing
connected polynomial. The connected evaluation has outgoing augmentation
equal to the independent moment's augmentation divided by the incoming
vacuum. This is the normalized finite step used in the second T2 read. -/
theorem firstBoundary_connected_and_vacuum (X : CoefficientRgFiniteSource E)
    (hEven : GrassmannEven (moment G A V Z 1 X))
    (hVac : grassmannScalarPart G.modes (moment G A V Z 1 X) ≠ 0) :
    let C := physicalTorusGridMatrix G A 1 (PhysicalT2BulkHistory.state A V 1).1
    let P := G.projection (physicalNativeShellChart A) 2
    let N := finiteVolumeShellMoment C LinearMap.id P
      (IsNilpotent.exp (preparedInteraction G A V Z 1 X))
    connected G N = connected G (moment G A V Z 2 X) ∧
    grassmannScalarPart G.modes N =
      grassmannScalarPart G.modes (moment G A V Z 2 X) /
        grassmannScalarPart G.modes (moment G A V Z 1 X) := by
  intro C P N
  have h := (preparedInteraction_exp_succ G A V Z 0 X hEven hVac).2
  have hN : N = (grassmannScalarPart G.modes (moment G A V Z 1 X))⁻¹ •
      moment G A V Z 2 X := by
    dsimp only [N]
    rw [h]
    conv_rhs => arg 2; rw [moment]
    simp only [one_ne_zero, ite_false, finiteVolumeShellMoment, map_smul, C, P]
  rw [hN]
  exact ⟨connected_smul G _ (inv_ne_zero hVac), by
    rw [map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]⟩

/-- The equality of the two connected second moments holds for each
labelled Taylor read on the given source germ. -/
theorem firstBoundary_orderedReadout (hIncoming : ∀ᶠ X in 𝓝 (0 : CoefficientRgFiniteSource E),
    GrassmannEven (moment G A V Z 1 X) ∧
      grassmannScalarPart G.modes (moment G A V Z 1 X) ≠ 0)
    {m : ℕ} (w : Fin m → E) (I : Finset (Fin (2 * G.modes))) :
    let C := physicalTorusGridMatrix G A 1 (PhysicalT2BulkHistory.state A V 1).1
    let P := G.projection (physicalNativeShellChart A) 2
    let N X := finiteVolumeShellMoment C LinearMap.id P
      (IsNilpotent.exp (preparedInteraction G A V Z 1 X))
    physicalT3PreparedInteractionReadout (fun X => connected G (N X)) w I =
      physicalT3PreparedInteractionReadout (fun X => connected G (moment G A V Z 2 X)) w I := by
  intro C P N
  have h : (fun X => (monomialBasis G.modes).coord I (connected G (N X))) =ᶠ[𝓝 0]
      (fun X => (monomialBasis G.modes).coord I (connected G (moment G A V Z 2 X))) := by
    filter_upwards [hIncoming] with X hX
    exact congrArg ((monomialBasis G.modes).coord I)
      (firstBoundary_connected_and_vacuum G A V Z X hX.1 hX.2).1
  unfold physicalT3PreparedInteractionReadout coefficientRgSourceTaylorReadout
  rw [(h.iteratedFDeriv ℂ m).eq_of_nhds]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
