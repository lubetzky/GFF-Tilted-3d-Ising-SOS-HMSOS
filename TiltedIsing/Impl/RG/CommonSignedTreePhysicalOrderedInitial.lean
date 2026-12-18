-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalInitial
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
public import TiltedIsing.Impl.RG.CoefficientRgSourceTupleExpansion
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse

/-! # The ordered source endpoint of the actual first integration -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal NNReal

/-- The positive-order endpoint is the Taylor coefficient of the first-step
source field on the intrinsic finite support of the word. Each occurrence
has its own position in the derivative, including coincident marks. -/
@[expose] noncomputable def firstStepOrderedSourceEndpoint [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (p : Fin 2 → ℝ × ℝ)
    (e : PosWord) : Raw :=
  fun n α x => coefficientRgSourceTupleReadout
    (fun E U => coefficientRgFirstStepSourceField w p (F := E) U n α x)
    (e.1 :: e.2).get

/-- Use the marked norm to identify the intrinsic ordered endpoint
with the Taylor readout on any surrounding source support. -/
theorem firstStepOrderedSourceEndpoint_eq_readout_of_markedNorm [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (p : Fin 2 → ℝ × ℝ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (e : PosWord) (E : Finset CoefficientRgEdge) (he : ∀ u ∈ e.1 :: e.2, u ∈ E)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    firstStepOrderedSourceEndpoint w p e n α x =
      coefficientRgSourceTaylorReadout
        (fun U : CoefficientRgFiniteSource E => coefficientRgFirstStepSourceField w p U n α x)
        (fun i => ⟨(e.1 :: e.2).get i, he _ (List.get_mem _ _)⟩) := by
  classical
  let v := (e.1 :: e.2).get
  let E₀ := coefficientRgSourceTupleSupport v
  have hsub : E₀ ⊆ E := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact he _ (List.get_mem _ _)
  let f (F : Finset CoefficientRgEdge) (U : CoefficientRgFiniteSource F) :=
    coefficientRgFirstStepSourceField w p U n α x
  let v₀ (i : Fin (e.1 :: e.2).length) : E₀ :=
    ⟨v i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let vE (i : Fin (e.1 :: e.2).length) : E := ⟨v i,hsub (v₀ i).property⟩
  obtain ⟨P,r,hP⟩ :=
    coefficientRgFirstStepSourceField_analyticAt_of_markedNorm w a c ρ hρ hw p E n α x
  have hres (U : CoefficientRgFiniteSource E₀) :
      f E₀ U = f E (coefficientRgSourceExtendTo E₀ E U) := by
    have h := coefficientRgFirstStepSourceField_extend w p hsub U
    exact (congrFun (congrFun (congrFun h n) α) x).symm
  change coefficientRgSourceTaylorReadout (f E₀) v₀ = coefficientRgSourceTaylorReadout (f E) vE
  exact coefficientRgSourceTaylorReadout_eq_of_extension (coefficientRgSourceExtendTo E₀ E)
    Metric.isOpen_eball (Metric.mem_eball_self hP.r_pos)
    hP.analyticOnNhd.contDiffOn_of_completeSpace (Filter.Eventually.of_forall hres)
    v₀ vE (fun i => coefficientRgSourceExtendTo_single hsub (v₀ i))

/-- The incoming source endpoint of the physical chart is the ordered
coefficient of the full compensated physical interaction on the same
split. The compensating jet is constant in the source and drops out of
every positive-order readout. -/
theorem physicalMovingInitial_orderedReadout_of_markedNorm
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {s b : ℝ} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter s b) C) (z : DressedSourceParameter s b)
    (O : AdaptedInfraredCutoffData) (a c : {x : ℝ // 0 < x})
    (hp : ∀ i j, i ≠ j →
      2 * (movingNativeScale O.shell.dStar).val < momentumTorusDistance (O.shell.p i) (O.shell.p j))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≠ ⊤)
    (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L T sites z) a c ρ < ⊤)
    (e : PosWord) (E : Finset CoefficientRgEdge) (he : ∀ u ∈ e.1 :: e.2, u ∈ E)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    coefficientRgSourceTaylorReadout
        (fun U : CoefficientRgFiniteSource E => physicalMovingInitial Q L T sites K z O a c hp hK U n α x)
        (fun i => ⟨(e.1 :: e.2).get i, he _ (List.get_mem _ _)⟩) =
      firstStepOrderedSourceEndpoint (movingFirstStepBulkKernel Q K L T sites z) O.shell.p e n α x := by
  let w := movingFirstStepBulkKernel Q K L T sites z
  let f (U : CoefficientRgFiniteSource E) := coefficientRgFirstStepSourceField w O.shell.p U n α x
  let V := movingFirstStepPhysicalInteraction Q L T K z sites a c
    (movingNativeScale O.shell.dStar) O.shell.p hp hK
  let t := (coefficientRgCompensatedInitialInteraction V.toJetKernel O.shell.dStar.val z.val).value n α x
  rw [firstStepOrderedSourceEndpoint_eq_readout_of_markedNorm w O.shell.p a c ρ hρ hw e E he n α x]
  let m := (e.1 :: e.2).length
  let labels (i : Fin m) : E := ⟨(e.1 :: e.2).get i, he _ (List.get_mem _ _)⟩
  change coefficientRgSourceTaylorReadout (fun U => t + f U) labels =
    coefficientRgSourceTaylorReadout f labels
  have hf : ContDiffAt ℂ m f 0 :=
    (coefficientRgFirstStepSourceField_analyticAt_of_markedNorm w a c ρ hρ hw
      O.shell.p E n α x).contDiffAt
  have ht : ContDiffAt ℂ m (fun _ : CoefficientRgFiniteSource E => t) 0 := contDiffAt_const
  have hm : m ≠ 0 := Nat.succ_ne_zero _
  have hd :
      iteratedFDeriv ℂ m (fun U => t + f U) 0 = iteratedFDeriv ℂ m f 0 := by
    change iteratedFDeriv ℂ m ((fun _ : CoefficientRgFiniteSource E => t) + f) 0 = _
    rw [iteratedFDeriv_add_apply ht hf, iteratedFDeriv_const_of_ne hm, Pi.zero_apply, zero_add]
  unfold coefficientRgSourceTaylorReadout
  rw [hd]

end TiltedIsing.Impl.RG.Packet3

