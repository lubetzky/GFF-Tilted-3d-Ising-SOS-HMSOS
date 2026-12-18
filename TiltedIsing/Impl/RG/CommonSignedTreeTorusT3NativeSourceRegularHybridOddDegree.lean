-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlotPrefix
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # Odd-degree vanishing of the native source field difference

The two-slot readout `GridModes.periodizedSource_eq_absoluteWords` needs the
source slot to vanish in odd degree. Here this is proved for the native
source field difference `sourceRGSourceFieldDifference … T.sourceField k X`
at every shell `k` and source vector `X`, by charge balance:

* every canonical color contraction has even external degree
  (`JetKernelOneStepColorDatum.external_even`), so in odd degree the raw
  Gaussian step and the ordered field are the identity on their input;
* hence the odd part of the field difference at shell `k` is the normalized
  odd part of the seed `T.sourceField X`;
* a raw kernel with charge support (`SourceRGRawExteriorField`) vanishes in
  odd degree, since a word of `n` legs of charge `±1` has charge `≡ n mod 2`;
* the first-step source field has charge support, because the moving
  first-step Taylor coefficients vanish on unbalanced supports
  (`movingFirstStepBulkKernel_unbalanced`), and so does every positive-order
  Taylor readout of it.
-/

public section

namespace TiltedIsing.Impl.RG

/-- A canonical color contraction vanishes outside even degree. -/
theorem sourceRGRawColorContraction_eq_zero_of_odd {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (r : ℕ) (d : JetKernelOneStepColorDatum r)
    (K : Fin r → SourceRGRawKernel) {n : ℕ} (hn : ¬ Even n)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawColorContraction g r d K n a x = 0 := by
  unfold sourceRGRawColorContraction sourceRGRawSector
  split
  · rename_i h
    subst h
    exact absurd d.external_even hn
  · rfl

/-- In odd degree the raw Gaussian step is the identity. -/
theorem sourceRGRawGaussianStep_of_odd {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V : SourceRGRawKernel) {n : ℕ} (hn : ¬ Even n)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawGaussianStep g V n a x = V n a x := by
  simp only [sourceRGRawGaussianStep, sourceRGRawColorContraction_eq_zero_of_odd g _ _ _ hn,
    tsum_zero, mul_zero, add_zero]

/-- Odd-degree vanishing passes from the seed to every shell of the
source field difference. -/
theorem sourceRGSourceFieldDifference_eq_zero_of_odd (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (h₀ : ∀ A n, ¬ Even n → ∀ a x, δ₀ A n a x = 0) (j : ℕ) (A : CoefficientRgFiniteSource F)
    {n : ℕ} (hn : ¬ Even n) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGSourceFieldDifference D shells H V₀ δ₀ j A n a x = 0 := by
  induction j with
  | zero => exact h₀ A n hn a x
  | succ j ih =>
    simp only [sourceRGSourceFieldDifference, sourceRGRawNormalize, sourceRGRawSub,
      sourceRGRawGaussianStep_of_odd _ _ hn, sourceRGRawAdd, ih, add_zero, sub_self, mul_zero]

/-- A word of legs of charge `±1` with total charge zero has even length. -/
theorem even_of_jetKernelOneStepColorCharge_sum_eq_zero {n : ℕ} (a : Fin n → JetLeg)
    (h : ∑ i, jetKernelOneStepColorCharge (a i) = 0) : Even n := by
  have hc (l : JetLeg) : ((jetKernelOneStepColorCharge l : ℤ) : ZMod 2) = 1 := by
    unfold jetKernelOneStepColorCharge
    split_ifs
    · simp
    · push_cast
      decide
  have hs : (((∑ i, jetKernelOneStepColorCharge (a i) : ℤ)) : ZMod 2) = (n : ZMod 2) := by
    push_cast
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h, Int.cast_zero] at hs
  exact (ZMod.natCast_eq_zero_iff_even).mp hs.symm

/-- A raw kernel with charge support vanishes in odd degree. -/
theorem SourceRGRawExteriorField.eq_zero_of_odd {U : SourceRGRawKernel}
    (hU : SourceRGRawExteriorField U) {n : ℕ} (hn : ¬ Even n)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : U n a x = 0 :=
  hU.2 n a x fun h => hn (even_of_jetKernelOneStepColorCharge_sum_eq_zero a h)

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Transfer Weak51

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

local instance packet8OddDegreeFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The first-step source field of the selected member vanishes in odd degree. -/
theorem firstStepSourceField_eq_zero_of_odd (T : Packet8NativeTrajectoryAt hb hx w d)
    (p : Fin 2 → ℝ × ℝ) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    {n : ℕ} (hn : ¬ Even n) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    coefficientRgFirstStepSourceField T.bulk p A n α z = 0 :=
  (coefficientRgFirstStepSourceField_exteriorField_of_balancedSupports T.bulk p A
    (fun S hS m => movingFirstStepBulkKernel_unbalanced T.split (T.packetOne.K T.weight)
      T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites T.parameter S hS m)).eq_zero_of_odd
    hn α z

/-- Every positive word of the corrected source endpoint vanishes in odd degree. -/
theorem correctedSource_cons_eq_zero_of_odd (T : Packet8NativeTrajectoryAt hb hx w d)
    (e : CoefficientRgEdge) (es : SourceWord) {n : ℕ} (hn : ¬ Even n)
    (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    T.correctedSource (e :: es) n α z = 0 := by
  have hend : firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es) n α z = 0 := by
    unfold firstStepOrderedSourceEndpoint coefficientRgSourceTupleReadout
      coefficientRgSourceTaylorReadout
    have h0 : (fun U : CoefficientRgFiniteSource
        (coefficientRgSourceTupleSupport (e :: es).get) =>
          coefficientRgFirstStepSourceField T.bulk T.outer.shell.p U n α z) = fun _ => 0 :=
      funext fun U => T.firstStepSourceField_eq_zero_of_odd _ U hn α z
    dsimp only
    rw [h0, iteratedFDeriv_fun_zero]
    simp
  unfold correctedSource physicalT2CorrectedSource physicalNativeUVBulkSource
  simp only [orderedField, sourceRGRawColorContraction_eq_zero_of_odd _ _ _ _ hn, tsum_zero,
    add_zero, allocate, mul_zero, Finset.sum_const_zero]
  exact hend

/-- The native seed `T.sourceField X` vanishes in odd degree. -/
theorem sourceField_eq_zero_of_odd (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {n : ℕ} (hn : ¬ Even n) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    T.sourceField X n α z = 0 := by
  unfold sourceField
  have hm (m : ℕ) : coefficientRgSourceTaylorSum (m + 1)
      (fun e => T.correctedSource (List.ofFn fun i => (e i).val) n α z) X = 0 := by
    unfold coefficientRgSourceTaylorSum
    refine Finset.sum_eq_zero fun e _ => ?_
    beta_reduce
    rw [List.ofFn_succ, T.correctedSource_cons_eq_zero_of_odd _ _ hn, zero_mul]
  simp only [hm, tsum_zero]

/-- **Odd-degree vanishing of the native source slot**, in the form of the
premise `hodd` of `physicalT3NativeHybridTwoSlot_self_eq_gridRows`. -/
theorem sourceFieldDifference_odd (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (k : ℕ) (X : CoefficientRgFiniteSource E)
    (i : ℕ) (a : Fin (2 * i + 3) → JetLeg) (z : Fin (2 * i + 3) → ℤ × ℤ) :
    sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField k X (2 * i + 3) a z = 0 :=
  sourceRGSourceFieldDifference_eq_zero_of_odd _ _ _ _ _
    (fun A _ hn a z => T.sourceField_eq_zero_of_odd A hn a z) k X
    (Nat.not_even_iff_odd.mpr ⟨i + 1, by ring⟩) a z

/-- **The native two-slot diagonal readout as grid rows**, at every shell `j` (also `j = 0`),
with the odd-degree premise discharged (`sourceFieldDifference_odd`). The only remaining
premise on the background slot is `FiniteAt` of the source-free input at shell `j`. -/
theorem twoSlotDiag_eq_gridRows (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice S))
    (X : CoefficientRgFiniteSource E) :
    let A := movingNativeChart T.outer
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField j
    let row := hmsosSampledShell_gridVacuumRow (torusFirstStepModePeriodLattice S)
      (G.flavorTwist T.native) G.grid site
      (physicalT3HybridSampledShells G A (PhysicalT2BulkHistory.state A T.compensated)) j κ ρ
      (infraredScale T.native.shell j)
      (G.periodize T.native hκ hρ j
        (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j) hV)
    T.twoSlotDiag G j X =
      ∑' r, (row (physicalT3SourceWordRow G A (δ X)) r - row (physicalT3SourceWordRow G A (δ 0)) r) :=
  physicalT3NativeTwoSlotDiag_eq_gridRows G (movingNativeChart T.outer) _ _ _ j hκ hρ hV
    (fun X => T.sourceFieldDifference_odd j X) site X

/-- **The native two-slot hybrid at its diagonal index** `j ≥ 1`
(`twoSlotHybrid_self_eq_twoSlotDiag`, `twoSlotDiag_eq_gridRows`). On a cold matched
trajectory `FiniteAt` follows from the uniform cap `sampledInputCap_of_coldMatch`. -/
theorem twoSlotHybrid_self_eq_gridRows (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes) (j : ℕ) (hj : 1 ≤ j)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice S))
    (X : CoefficientRgFiniteSource E) :
    let A := movingNativeChart T.outer
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField j
    let row := hmsosSampledShell_gridVacuumRow (torusFirstStepModePeriodLattice S)
      (G.flavorTwist T.native) G.grid site
      (physicalT3HybridSampledShells G A (PhysicalT2BulkHistory.state A T.compensated)) j κ ρ
      (infraredScale T.native.shell j)
      (G.periodize T.native hκ hρ j
        (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j) hV)
    T.twoSlotHybrid G UV j j j X =
      ∑' r, (row (physicalT3SourceWordRow G A (δ X)) r - row (physicalT3SourceWordRow G A (δ 0)) r) := by
  rw [T.twoSlotHybrid_self_eq_twoSlotDiag G UV j hj X]
  exact T.twoSlotDiag_eq_gridRows G j hκ hρ hV site X

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

