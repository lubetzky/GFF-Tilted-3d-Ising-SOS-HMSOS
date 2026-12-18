-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterModeRegrouping
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteImageFibre
import Mathlib.Tactic

/-! # The finite split between the native UV emission and its receiving sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The signed Fourier readout is linear in the single outgoing vector. -/
theorem physicalT3AssignedSiteReadout_sum_smul {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) {I : Type*} (S : Finset I)
    (c : I → ℂ) (v : I → GeneratorSpace G.modes) (α : Fin 4) (x : Q[T]) :
    physicalT3AssignedSiteReadout G (∑ q ∈ S, c q • v q) α x =
      ∑ q ∈ S, c q * physicalT3AssignedSiteReadout G (v q) α x := by
  classical
  unfold physicalT3AssignedSiteReadout
  calc
    _ = ∑ j : Fin (2 * G.modes), ∑ q ∈ S, c q *
        (if physicalT3AssignedSlotLabel G j = α then
          v q j * physicalT3AssignedSlotSiteCoefficient G j x else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : physicalT3AssignedSlotLabel G j = α <;>
        simp [hj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- The signed site coefficient of a retained UV generator is the sum
over its original intermediate emissions. The complete signed image
sum stays at the intermediate site. Its projection and inverse jet
factor act only in the receiving coefficient. -/
theorem physicalT3_outerRetainedAssignedSiteReadout_eq_siteSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (p : Fin (Fintype.card X[T]) × Fin 2) (o : X[T] → HexCoord)
    (ho : ∀ q, (o q : X[T]) = q) (α : Fin 4) (x : Q[T]) :
    let M := (G.projection (physicalNativeShellChart (movingNativeChart O)) (if j = 0 then 0 else 1)).comp
      (physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O j i)⁻¹)
    physicalT3AssignedSiteReadout G
        (physicalTorusUVRetainedSiteMap G S O cut r out j (physicalTorusOuterWordVector p)) α x =
      ∑ q : X[T], (∑' γ : Γ[T], physicalT3OuterSiteLine cut G.twist r p.2
          (o (rgBerezinCoordinateIndex T p.1)) (o q) γ) *
        physicalT3AssignedSiteReadout G (M (physicalT3OuterProjectedSite G O p.2 q)) α x := by
  intro M
  rw [physicalT3_outerRetainedSiteMap_eq_postcompose]
  change physicalT3AssignedSiteReadout G
    (M (physicalTorusOuterSiteMap G O cut r out (physicalTorusOuterWordVector p))) α x = _
  rw [physicalT3_outerSiteMap_eq_signedSiteSum G O cut r out p _ o (ho _) ho, map_sum]
  simp only [map_smul]
  exact physicalT3AssignedSiteReadout_sum_smul G _ _ _ _ _

/-- Split the complete product of outgoing site sums at a joint
cutoff. The same signed value is used in the kept window and its
complement. -/
theorem physicalT3_outgoingSiteSum_eq_window_add_complement
    {I X : Type*} [Fintype I] [Fintype X] [DecidableEq (I → X)]
    (b : ℂ) (slot : I → X → ℂ) (W : Finset (I → X)) :
    b * (∏ i, ∑ q, slot i q) =
      (∑ q ∈ W, b * ∏ i, slot i (q i)) +
        ∑ q ∈ Finset.univ \ W, b * ∏ i, slot i (q i) := by
  classical
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact ((add_comm _ _).trans
    (Finset.sum_sdiff (f := fun q => b * ∏ i, slot i (q i)) (Finset.subset_univ W))).symm

/-- At a fixed allocated UV history the original mode sum is the
product of the physical intermediate emission sums at the same
ordered receiving word. The joint cutoff and its signed complement
can be inserted using `physicalT3_outgoingSiteSum_eq_window_add_complement`. -/
theorem physicalT3_outerAllocated_sum_modes_eq_intermediateSiteProduct
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {d : ℕ} (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k G.modes)
    (owner : Fin m → Fin k) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (α : Fin (physicalT3OuterEmittedDegree h) → Fin 4) (x : Fin (physicalT3OuterEmittedDegree h) → Q[T]) :
    let L := physicalTorusUVRetainedSiteMap G S O cut r out j
    let b := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C w h owner
    let history (u : Fin (physicalT3OuterEmittedDegree h) → Fin (2 * G.modes)) :
        PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k G.modes :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, u⟩
    let M := (G.projection (physicalNativeShellChart (movingNativeChart O)) (if j = 0 then 0 else 1)).comp
      (physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O j i)⁻¹)
    let slot i (q : X[T]) :=
      let p := physicalT3OuterEmittingLabel h i
      (∑' γ : Γ[T], physicalT3OuterSiteLine cut G.twist r p.2 (o (rgBerezinCoordinateIndex T p.1)) (o q) γ) *
        physicalT3AssignedSiteReadout G (M (physicalT3OuterProjectedSite G O p.2 q)) (α i) (x i)
    (∑ u, if ∀ i, physicalT3AssignedSlotLabel G (u i) = α i then
      physicalT3OuterAllocatedAmplitude D β ξ hT cut G.twist C w L (history u) owner *
        ∏ i, physicalT3AssignedSlotSiteCoefficient G (u i) (x i)
      else 0) =
      b * ∏ i, ∑ q, slot i q := by
  classical
  intro L b history M slot
  calc
    _ = b * ∏ i, physicalT3AssignedSiteReadout G
        (L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h i))) (α i) (x i) :=
      physicalT3_outerAllocated_sum_modes_eq_orderedSiteReadout D β ξ hT cut G.twist G C w L h owner α x
    _ = b * ∏ i, ∑ q, slot i q := by
      apply congrArg (b * ·)
      apply Finset.prod_congr rfl
      intro i _
      exact physicalT3_outerRetainedAssignedSiteReadout_eq_siteSum G S O cut r out j
        (physicalT3OuterEmittingLabel h i) o ho (α i) (x i)

end TiltedIsing.Impl.RG.Packet3

