-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumOmittedPlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSections
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Removing the slow momentum section in a fixed bare vacuum history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge MeasureTheory Transfer
open scoped Topology

private theorem continuous_bbfCoordinateEntry
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {N m d : ℕ}
    (a : GaussianOccurrenceFamily V N) (colour : Fin N → Bool)
    (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d) (U : Finset (Fin (2*d)))
    (i : TorusFirstStepBBFCoordinateIndex (d := d) a colour) :
    Continuous (fun C : Matrix (Fin m) (Fin m) ℂ =>
      torusFirstStepBBFCoordinateEntry C a colour b w e U i) := by
  let role := firstTreeChoiceRole colour i.1.val
  let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role i.1.property)
  let b' := b ∘ firstTreeRoleBlackSlot role i.1.property
  let w' := w ∘ firstTreeRoleWhiteSlot role i.1.property
  let S := i.2.1.val
  let h := i.2.2.1.val
  let sub (C : Matrix (Fin m) (Fin m) ℂ) := C.submatrix b' w'
  have hsub x y : Continuous (fun C => sub C x y) :=
    (continuous_apply (w' y)).comp (continuous_apply (b' x))
  have hprod : Continuous (fun C => contractionCovarianceProduct (sub C) h) := by
    simp only [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    exact continuous_finsetProd _ (fun _ _ => hsub _ _)
  have hI : Continuous (fun C : Fin m → Fin m → ℂ =>
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S f.blackVertex f.whiteVertex (sub C) t h).det) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply Continuous.matrix_det
    apply continuous_matrix
    intro x y
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      (((continuous_forestInterpolation (wickSpanningTrees_isTree i.2.1.property).isAcyclic
        _ _).comp (continuous_forestEdgeParameters _ _ S)).comp continuous_snd)).mul
        ((hsub _ _).comp continuous_fst)
  unfold torusFirstStepBBFCoordinateEntry torusFirstStepBBFCoordinateSummand
  exact (((continuous_const.mul hprod).mul hI).mul continuous_const).mul continuous_const

/-- The same bare history evaluated against a supplied original-site
pairing. Its allocation, input amplitudes and two factorials agree
with the original full-plane evaluation. -/
@[expose] noncomputable def physicalVacuumBarePlanarRowAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} {k m : ℕ}
    (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin k)
    (u : VacuumPlanarTuple T e owner) (h : VacuumBarePlanarHistory u.val.1)
    (g : HexCoord → ℂ) : ℂ :=
  let word := vacuumBarePlanarWords u.val.1
  let label := firstTreeInputSlotLabel word
  let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot word)))
      (Fin (Fintype.card (FirstTreeInputSlot word))) ℂ := fun a d =>
    g (torusFirstStepModeCoordinates (label a).1 - torusFirstStepModeCoordinates (label d).1)
  let marks := vacuumLiftedSourceEdge T e u.val.2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ w (u.val.1 v)
    (sourceAllocatedDirections owner marks v)
  (Nat.factorial (m+1) : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * (∏ v, amp v) *
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily word)
      (fun l => !(label l).2) id id (fun _ => 0) ∅ h

/-- Pointwise convergence of the absorbed pairing suffices for a fixed
complete history, even if an original endpoint lies in the omitted part. -/
theorem physicalVacuumBarePlanarRowAt_tendsto_of_pairing
    {ι Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} {k m : ℕ}
    (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin k)
    (u : VacuumPlanarTuple T e owner) (h : VacuumBarePlanarHistory u.val.1)
    {F : Filter ι} {g : ι → HexCoord → ℂ} {G : HexCoord → ℂ}
    (hg : ∀ x, Tendsto (fun t => g t x) F (𝓝 (G x))) :
    Tendsto (fun t => physicalVacuumBarePlanarRowAt D β ξ w e owner u h (g t)) F
      (𝓝 (physicalVacuumBarePlanarRowAt D β ξ w e owner u h G)) := by
  letI nonemptyVertices : Nonempty (Fin k) := ⟨owner 0⟩
  unfold physicalVacuumBarePlanarRowAt
  dsimp only
  refine Filter.Tendsto.const_mul _ (?_)
  refine (continuous_bbfCoordinateEntry _ _ _ _ _ _ h).continuousAt.tendsto.comp ?_
  exact tendsto_pi_nhds.mpr (fun a => tendsto_pi_nhds.mpr (fun d => hg _))

/-- Both absorbed bare cutoffs are the row limits of their diagonal
slow-momentum sections. The original sites and complete history are held
fixed while the mesh is removed. -/
theorem physicalVacuumBarePlanarSection_tendsto_of_chartBounds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    (hsP : (sourceFastSetup S.family S.member).s0 = O.shell.dStar)
    (hparam : physicalChartParameterNorm (sourceFastSetup S.family S.member).y ≤ O.shell.dStar.val)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    {k m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin k)
    (u : VacuumPlanarTuple T e owner) (history : VacuumBarePlanarHistory u.val.1)
    (j : Fin 2) :
    Tendsto (fun h => physicalVacuumBarePlanarRowAt D β ξ w e owner u history
      (physicalVacuumPlanarSectionRow S.family S.member O (I * (2 * O.shell.dStar.val)) h j))
      (𝓝[>] 0) (𝓝 (physicalVacuumBarePlanarCutoffRow D β ξ w S O e owner u history j)) := by
  exact physicalVacuumBarePlanarRowAt_tendsto_of_pairing D β ξ w e owner u history
    (physicalVacuumPlanarSectionRow_tendsto_of_chartBounds S.family S.member O hsP hparam I E
      hI hE hmap hderiv hcapD hcapJ j)

end TiltedIsing.Impl.RG.Packet3

