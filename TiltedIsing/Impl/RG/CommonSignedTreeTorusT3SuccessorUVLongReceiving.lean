-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVOutgoingSplit
import Mathlib.Tactic

/-! # Signed Fourier collection at a restricted native UV image window -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- Sum the Fourier assignments at each actual ordered receiving word
before taking absolute values. The image window stays fixed during the
collection and may be the omitted window of the primitive length cut. -/
theorem uvJointOutgoingTest_sum_modes_eq_siteReadout
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d n : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : X[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    (p : Fin n → Fin (Fintype.card X[T]) × Fin 2)
    (α : Fin n → Fin 4) (x : Fin n → Q[T])
    (W : Finset (Fin n → UVOutgoingImageAddress images)) (B : ℂ) :
    let e i (a : UVOutgoingImageAddress images) : GeneratorSpace G.modes :=
      fun k => uvRetainedImageEntry G S O cut r out j o (p i) k a
    (∑ k : Fin n → Fin (2 * G.modes),
      if ∀ i, physicalT3AssignedSlotLabel G (k i) = α i then
        (B * ∏ i, physicalT3AssignedSlotSiteCoefficient G (k i) (x i)) *
          uvJointOutgoingTest G S O cut r out j o p k W
      else 0) =
      B * ∑ a ∈ W, ∏ i, physicalT3AssignedSiteReadout G (e i (a i)) (α i) (x i) := by
  intro e
  let ok (k : Fin n → Fin (2 * G.modes)) := ∀ i, physicalT3AssignedSlotLabel G (k i) = α i
  let c (k : Fin n → Fin (2 * G.modes)) :=
    B * ∏ i, physicalT3AssignedSlotSiteCoefficient G (k i) (x i)
  let row (a : Fin n → UVOutgoingImageAddress images) (k : Fin n → Fin (2 * G.modes)) :=
    if ok k then c k * ∏ i, e i (a i) (k i) else 0
  have he (k : Fin n → Fin (2 * G.modes)) :
      (if ok k then c k * uvJointOutgoingTest G S O cut r out j o p k W else 0) =
        ∑ a ∈ W, row a k := by
    rw [uvJointOutgoingTest_eq_sum_entries]
    by_cases hk : ok k <;> simp [row, hk, c, e, Finset.mul_sum]
  change (∑ k, if ok k then c k * uvJointOutgoingTest G S O cut r out j o p k W else 0) = _
  simp_rw [he]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [physicalT3AssignedSiteReadout, Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : ok k
  · rw [show row a k = c k * ∏ i, e i (a i) (k i) by simp only [row, hk, ite_true]]
    simp only [ok] at hk
    simp only [c, hk, ite_true, Finset.prod_mul_distrib, mul_assoc, mul_comm]
  · rw [show row a k = 0 by simp only [row, hk, ite_false]]
    obtain ⟨i, hi⟩ := not_forall.mp hk
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

/-- Collecting the original modes of one retained image gives the
physical paired-receiving coefficient at its original quotient site.
A wrong output colour vanishes before the receiving sum. -/
theorem uvRetainedImageEntry_siteReadout_eq_receivingCoefficient
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : X[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    (p : Fin (Fintype.card X[T]) × Fin 2) (a : UVOutgoingImageAddress images)
    (α : Fin 4) (x : Q[T]) :
    let q := out a.1
    physicalT3AssignedSiteReadout G
        (fun k => uvRetainedImageEntry G S O cut r out j o p k a) α x =
      if q.2 = decide (p.2 = 0) then
        physicalT3OuterSiteLine (T := T) cut G.twist r p.2 (o (rgBerezinCoordinateIndex T p.1))
          (o q.1) a.2.val * physicalT3UVReceivingCoefficient G S O j p.2 q.1 α x
      else 0 := by
  intro q
  let A := movingNativeChart O
  let M := (G.projection (physicalNativeShellChart A) (if j = 0 then 0 else 1)).comp
    (physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O j i)⁻¹)
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let c := physicalTorusOuterOutgoingImage (T := T) cut G.twist r p.2
    (o (rgBerezinCoordinateIndex T p.1)) (o q.1,q.2) a.2.val
  have hscalar (w : GeneratorSpace G.modes) (b : ℂ) :
      physicalT3AssignedSiteReadout G (b • w) α x =
        b * physicalT3AssignedSiteReadout G w α x := by
    unfold physicalT3AssignedSiteReadout
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [mul_assoc]
  change physicalT3AssignedSiteReadout G
    (c • uvRetainedImageTransport G S O cut r out j (Pi.single a.1 1)) α x = _
  rw [hscalar]
  by_cases hcol : q.2 = decide (p.2 = 0)
  · rw [ite_eq_left hcol]
    have he : uvRetainedImageTransport G S O cut r out j (Pi.single a.1 1) =
        physicalT3OuterOutgoingSiteUnit T G.twist rB rW q.2 •
          M (physicalT3OuterProjectedSite G O p.2 q.1) := by
      change M (G.projection O 0 (firstBulkDualGeneratorMap G.modes
        (lastModeSpatialGridMap G.twist rB rW out G.grid A.shell.p (Pi.single a.1 1)))) = _
      rw [physicalT3_outerOutgoing_basis_eq_siteGenerator G A rB rW out a.1]
      change M (G.projection O 0 (physicalT3OuterOutgoingSiteUnit T G.twist rB rW q.2 •
        ∑ w : Fin 2, physicalT3SiteGenerator G A
          ((if q.2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T q.1))) = _
      simp only [map_smul, physicalT3OuterProjectedSite, hcol, decide_eq_true_eq, A]
    rw [he, hscalar]
    change c * (physicalT3OuterOutgoingSiteUnit T G.twist rB rW q.2 *
      physicalT3UVReceivingCoefficient G S O j p.2 q.1 α x) = _
    unfold c physicalT3OuterSiteLine
    rw [hcol]
    ring
  · rw [ite_eq_right hcol]
    have hc : c = 0 := by
      by_cases hp : p.2 = 0
      · have hq : q.2 = false := by simpa [hp] using hcol
        simp [c, hp, hq, physicalTorusOuterOutgoingImage]
      · have hq : q.2 = true := by simpa [hp] using hcol
        simp [c, hp, hq, physicalTorusOuterOutgoingImage]
    rw [hc, zero_mul]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
