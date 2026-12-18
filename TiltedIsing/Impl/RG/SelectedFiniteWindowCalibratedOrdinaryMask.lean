-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryWords
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeReceivingGrouping
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PositionMaskedReads

/-! # Masked readback of the grouped compensated seed -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A signed setwise grouping of the calibrated seed reads back the
actual prepared ordinary input. The target is evaluated at the auxiliary
period with the ratio of the original physical window. -/
theorem finiteWindowCalibratedOrdinaryMask_of_seedMass
    (w : Window) (hL : 1 ≤ w.L) (g : ℝ) (S : {L : ℝ // 0 < L})
    (κ A : ℝ) (hκ : 0 ≤ κ) (hA : 1 ≤ A) (U : SelectedPlaneWords) :
    let c := packet7InitialRadius w.D
    let T := c/2*S.val
    let z := zAt w g 0
    let a (p : AuxiliaryCompensatedWord) := auxiliaryCompensatedMeasure w g T z p
    let Q := nativeReceivingLowModeProjection c S.val 0
    let v (q : SectorWord 0) := U q.1 0 q.2.1 q.2.2
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) S.property⟩
    (∑' p, ENNReal.ofReal (A^(auxiliaryCompensatedDegree p)) *
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(a p).variation)) < ⊤ →
    (∀ q E, MeasurableSet E →
      HasSum (fun p : auxiliaryCompensatedSectorWord ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
          (show auxiliaryCompensatedSectorWord p.val = q from p.property)) (a p.val)) E) (v q E)) →
    ∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u (Q
      (finiteWindowTransferWord ⟨w.D,S.val,S.property,w.M⟩ (Prod.fst ∘ p.2)
        (selectedPlaneDirections ∘ p.2) Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩))))
      ((basis _).coord u (Q (gmt20NativeShellInput (packet7C3Parameters w.D)
        c S.val z (ordinary w g 0 S.val)))) := by
  intro c T z a Q v hMass hSet
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) S.property⟩
  let : Fact (0 < (1 : ℝ)*T) := ⟨by rw [one_mul]; exact Fact.out⟩
  let I (_ : Fin 2) := AuxiliaryCompensatedWord
  let hPos (p : AuxiliaryCompensatedWord) : 0 < auxiliaryCompensatedDegree p := by
    cases p <;> simp [auxiliaryCompensatedDegree]
  let labels : NativePositionWordLabels I :=
    ⟨fun _ => auxiliaryCompensatedDegree, fun _ => auxiliaryCompensatedColors, fun _ _ _ => [],
      fun _ => auxiliaryCompensatedDegree_even, fun _ => hPos⟩
  let rows : NativePositionWords labels := Fin.cases (motive := fun m =>
    ∀ i : I m, VM (labels.degree m i) m.val) a (fun _ _ => 0)
  let d : ∀ i k, (labels.directions 0 i k).length ≤ 2 := fun _ _ => by
    change 0 ≤ 2
    omega
  have hRaw : (∑' i, (a i).variation univ) < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun i => ?_).trans_lt hMass
    letI : Nonempty (Slots (auxiliaryCompensatedDegree i) 0) := ⟨.inl ⟨0,hPos i⟩⟩
    have hOne : 1 ≤ ENNReal.ofReal (A^(auxiliaryCompensatedDegree i)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hA)
    rw [← lintegral_one, ← one_mul (∫⁻ _ : Pos (auxiliaryCompensatedDegree i) 0, 1 ∂(a i).variation)]
    exact mul_le_mul' hOne (lintegral_mono (referenceUV_torusSteinerWeight_one_le _ _ hκ))
  let x := gmt20NativeShellInput (packet7C3Parameters w.D) c S.val z (ordinary w g 0 S.val)
  have hRead := finiteWindow_auxiliaryCompensatedWord_coord_hasSum_of_mass w hL g S hRaw
  have hMass' : nativeJetFamilyMass (labels.degree 0) T κ A 1 1 (labels.directions 0) (rows 0) < ⊤ := by
    unfold nativeJetFamilyMass
    refine (ENNReal.tsum_le_tsum fun i => ?_).trans_lt hMass
    change nativeJetMass T κ A 1 1 (fun _ => []) (a i) ≤ _
    simp only [nativeJetMass, Real.sqrt_one, one_pow, mul_one, one_mul, div_one, one_smul] <;> rfl
  let q : Window := ⟨w.D,S.val,S.property,w.M⟩
  obtain ⟨V,_,hV,hSeries⟩ := nativePositionOrdinaryGroupedRows_of_maskedReads labels d q 0 κ A hκ
    (zero_lt_one.trans_le hA) rows x (by simpa only [pow_zero, inv_one] using hMass')
    (hasSum_maskedRead_of_maskedCoordinates c S.val 0
      (fun i => nativeSuccessorPairedJetWord c S.val T
        ((Real.sqrt ((c/2)^3*(packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹)
        (auxiliaryCompensatedColors i) (fun _ => []) (a i)) x (fun u _ => hRead u))
  change ∀ q E, MeasurableSet E →
    HasSum (fun i : auxiliaryCompensatedSectorWord ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
        (show auxiliaryCompensatedSectorWord i.val = q from i.property)) (a i.val)) E) (V q E) at hV
  have hEq : V = v := by
    funext q
    ext E hE
    exact (hV q E hE).unique (hSet q E hE)
  rw [← hEq]
  exact hSeries

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
