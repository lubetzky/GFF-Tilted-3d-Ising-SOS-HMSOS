-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionNestedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneOuterFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneOuter

/-! # The individual length reserve on a literal plane child query -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

/-- Transport the lengths through the original ordered-support fibre.
The on-site compensating row is present at its original address and has
length zero. -/
@[expose] noncomputable def uvPlaneOuterRawRowLength
    [LinearOrder FieldOccurrence] {m d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (orders : Finset ℕ)
    (R : ℕ → SourceWord → Finset (Fin (2*d)) → PhysicalT3PlaneRows)
    (L : ∀ (k : orders) U, (R k.val [] U).Index → ℝ)
    (a : Fin m → JetLeg) (x : Fin m → Pt)
    (h : (physicalT3PlaneOuterRawRows J sites orders R [] m a x).Index) : ℝ :=
  if hg : 2 ≤ m ∧ ∀ i, (a i).2 = JetMultiIndex.zero then
    match physicalT3OrdinaryPlaneOuterFibreEquiv J sites orders R a x hg.1 hg.2 h with
    | .inl ⟨k,U,j⟩ => L k U.val j
    | .inr _ => 0
  else 0

theorem uvPlaneOuterRawRowLength_nonneg
    [LinearOrder FieldOccurrence] {m d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (orders : Finset ℕ)
    (R : ℕ → SourceWord → Finset (Fin (2*d)) → PhysicalT3PlaneRows)
    (L : ∀ (k : orders) U, (R k.val [] U).Index → ℝ) (hL : ∀ k U h, 0 ≤ L k U h)
    (a : Fin m → JetLeg) (x : Fin m → Pt)
    (h : (physicalT3PlaneOuterRawRows J sites orders R [] m a x).Index) :
    0 ≤ uvPlaneOuterRawRowLength J sites orders R L a x h := by
  unfold uvPlaneOuterRawRowLength
  split
  · split
    · exact hL _ _ _
    · exact le_rfl
  · exact le_rfl

/-- Expanding the reserve on a raw child fibre keeps the signed ordinary
amplitudes inside their individual norms. The compensation contributes
exactly its unweighted absolute amplitude at the literal ordered query. -/
theorem uvPlaneOuterRawRows_reservedMass_eq
    [LinearOrder FieldOccurrence] {m d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (orders : Finset ℕ)
    (R : ℕ → SourceWord → Finset (Fin (2*d)) → PhysicalT3PlaneRows)
    (L : ∀ (k : orders) U, (R k.val [] U).Index → ℝ)
    (a : Fin m → JetLeg) (x : Fin m → Pt) (s c : ℝ) :
    let v := initialEndpoint_originalTuple (fun i => (a i).1) (fun i => -x i)
    let row := physicalT3PlaneOuterRawRows J sites orders R [] m a x
    row.reservedMass (uvPlaneOuterRawRowLength J sites orders R L a x) s c =
      (if 2 ≤ m ∧ ∀ i, (a i).2 = JetMultiIndex.zero then
        ∑ k : orders, ∑ U : {U : Finset (Fin (2*d)) //
            U.image (firstTreeWindowOutput sites d) = Finset.univ.image v},
          let P := R k.val [] U.val
          ∑ j ∈ @Finset.univ P.Index P.finite,
            ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L k U.val j))) *
              ‖(initialEndpoint_orderingSign v * infraredFermiPhase p (fun i => (a i).1) x) *
                (P.amplitude j * initialEndpoint_orderingSign
                  (initialEndpoint_windowTuple sites d U.val))‖ₑ
      else 0) + ‖J.value m a x‖ₑ := by
  intro v row
  letI rowFinite : Fintype row.Index := row.finite
  by_cases hg : 2 ≤ m ∧ ∀ i, (a i).2 = JetMultiIndex.zero
  · rw [ite_eq_left hg]
    let e := physicalT3OrdinaryPlaneOuterFibreEquiv J sites orders R a x hg.1 hg.2
    letI orderFinite (k : orders) (U : {U : Finset (Fin (2*d)) //
        U.image (firstTreeWindowOutput sites d) = Finset.univ.image v}) :
        Fintype (R k.val [] U.val).Index := (R k.val [] U.val).finite
    unfold PhysicalT3PlaneRows.reservedMass
    rw [← e.symm.sum_comp, Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro U _
      apply Finset.sum_congr rfl
      intro j _
      have hlen : uvPlaneOuterRawRowLength J sites orders R L a x (e.symm (.inl ⟨k,U,j⟩)) =
          L k U.val j := by
        unfold uvPlaneOuterRawRowLength
        rw [dif_pos hg]
        change (match e (e.symm (.inl ⟨k,U,j⟩)) with
          | .inl ⟨k,U,j⟩ => L k U.val j
          | .inr _ => 0) = _
        rw [e.apply_symm_apply]
      rw [hlen, physicalT3_ordinaryPlaneOuterFibreEquiv_symm_amplitude J sites orders R a x hg.1 hg.2,
        mul_comm (initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U.val))]
    · rw [Fintype.sum_unique]
      have hlen : uvPlaneOuterRawRowLength J sites orders R L a x (e.symm (.inr ())) = 0 := by
        unfold uvPlaneOuterRawRowLength
        rw [dif_pos hg]
        change (match e (e.symm (.inr ())) with
          | .inl ⟨k,U,j⟩ => L k U.val j
          | .inr _ => 0) = _
        rw [e.apply_symm_apply]
      rw [hlen, physicalT3_ordinaryPlaneOuterFibreEquiv_symm_compensation J sites orders R a x hg.1 hg.2]
      simp
  · rw [ite_eq_right hg, zero_add]
    have hlen (j : row.Index) : uvPlaneOuterRawRowLength J sites orders R L a x j = 0 :=
      dif_neg hg
    simp only [PhysicalT3PlaneRows.reservedMass, hlen, mul_zero, Real.sqrt_zero, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]
    have hr : row = PhysicalT3PlaneRows.empty.add
        (PhysicalT3PlaneRows.single (J.value m a x)) := by
      simp only [row, physicalT3PlaneOuterRawRows, ite_eq_right hg, ite_true]
    let mass (A : PhysicalT3PlaneRows) := ∑ j ∈ @Finset.univ A.Index A.finite, ‖A.amplitude j‖ₑ
    change mass row = _
    rw [hr]
    change (∑ j : PEmpty ⊕ Unit,
      ‖Sum.elim PEmpty.elim (fun _ => J.value m a x) j‖ₑ) = _
    simp only [Fintype.sum_sum_type, Finset.sum_of_isEmpty, zero_add, Fintype.sum_unique, Sum.elim_inr]

end TiltedIsing.Impl.RG.Packet3
