-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareChoiceFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareChoiceCount
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareChoiceFactorial
import Mathlib.Tactic

/-! # Count the emitted choices inside the bare patch estimate -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

/-- The joint mass of the bare contraction at a fixed original tuple.
After the label factorial and the two incomplete fast colours are
charged, each emitted occurrence costs one inverse square root of the
shell scale and a reserve on the original input slots. -/
theorem physicalFieldBarePlanar_weightedCountedPatchMass_le_with_factorial
    {C₀ : FirstStepFamilyConstants} {r : ℕ} {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel S.member x =
      dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights S.member
      (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (m : ℝ) (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    (hJet : ∀ i, ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2)
    (out : Finset (Fin (2*G.modes))) (hOut : out.Nonempty)
    (weighted : HexCoord → ℂ) {s η : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hη : 0 < η) :
    let patch v := (vacuumPlanarInputPatch L M (fat v) (P v)).2.2
    let words := vacuumBarePlanarWords P
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let N := Fintype.card (FirstTreeInputSlot words)
    let C : Matrix (Fin N) (Fin N) ℂ := fun i k =>
      physicalVacuumNativeLatticeRow S.family S.member O j
        (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
    let Cw : Matrix (Fin N) (Fin N) ℂ := fun i k =>
      weighted (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
    let mass (i : PhysicalFieldBarePlanarHistory P G.modes) :=
      physicalFieldBareWeightedCoordinateMass C Cw a (fun l => !(label l).2)
        (physicalFieldBarePlanarRetainedWave G S O j ∘ label) out i
    let CE := max 5 (2 * Real.exp 1 / η)
    ENNReal.ofReal ((∑' i, mass i) * (∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖)) ≤
      ENNReal.ofReal (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B) *
        (∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine weighted)
            (P (firstTreeLabelledParent S k)).support (P k.succ).support) *
        ENNReal.ofReal ((out.card.factorial : ℝ) * CE^out.card / (Real.sqrt s)^out.card * Real.exp (η*N)) := by
  intro patch words a label N C Cw mass CE
  let K := 2 / Real.sqrt (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)
  have hK : 0 ≤ K := by unfold K; positivity
  have hK' : K ≤ 2 := by
    apply div_le_self (by norm_num)
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have hCard : 0 < Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := Fintype.card_pos
    exact_mod_cast (show 1^2 ≤ Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) from by omega)
  let choices := TorusFirstStepBBFChoice (fun l => !(label l).2)
  let degree (c : choices) := firstTreeRoleCount (firstTreeChoiceRole (fun l => !(label l).2) c.val) .external
  let I := {c : choices // degree c = out.card}
  let A := (out.card.factorial : ℝ) * K^out.card * Real.exp (out.card : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hCount := physicalFieldBare_emittedChoiceMass_le_of_scaleReserve_with_factorial
    (fun l => !(label l).2) out.card hs hs₁ hη hK hK'
  let Dpatch := ∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖
  let cost := ENNReal.ofReal (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B)
  let trees := ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
    ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine weighted)
      (P (firstTreeLabelledParent S k)).support (P k.succ).support
  have hMass (i : PhysicalFieldBarePlanarHistory P G.modes) : 0 ≤ mass i := by
    unfold mass physicalFieldBareWeightedCoordinateMass
    positivity
  have hSum : (∑ c : choices, ENNReal.ofReal (if degree c = out.card then A else 0)) =
      ENNReal.ofReal (A * (Fintype.card I : ℝ)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> positivity)]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_subtype (p := fun c => degree c = out.card) (Finset.univ.filter (fun c => degree c = out.card))
      (fun c => by simp) (fun _ => A), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [((Summable.of_finite) : Summable mass).tsum_sigma,
    ← tsum_mul_right]
  have hSumMass : Summable (fun c : choices => (∑' h, mass ⟨c,h⟩) * Dpatch) := Summable.of_finite
  rw [ENNReal.ofReal_tsum_of_nonneg (fun c => mul_nonneg
      (tsum_nonneg (fun h => hMass ⟨c,h⟩)) (by unfold Dpatch; positivity)) hSumMass, tsum_fintype]
  calc
    _ ≤ ∑ c : choices, cost * trees * ENNReal.ofReal (if degree c = out.card then A else 0) :=
      Finset.sum_le_sum fun c _ => physicalFieldBarePlanar_weightedChoiceFibre_le
        G S O j D hD u W B hGram L M fat P m hm hlocal hmass hJet out hOut weighted c
    _ = cost * trees * ENNReal.ofReal (A * (Fintype.card I : ℝ)) := by
      rw [← Finset.mul_sum, hSum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hCount) bot_le

end TiltedIsing.Impl.RG.Packet3

