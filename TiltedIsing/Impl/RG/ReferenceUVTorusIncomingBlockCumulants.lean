-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusFiniteBlockCumulants
import Mathlib.Tactic

/-! # The direct lower band as a finite sum on the actual upper action -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical Grassmann

/-- The finite carrier of occupied subsets of bare labels. -/
@[expose] noncomputable def referenceUV_occupiedLabelSets (V : Type*) [Fintype V] :
    Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.erase ∅

/-- An incoming choice consists of a nonempty set of bare labels and
one exterior degree on the common carrier. -/
noncomputable abbrev ReferenceUVIncomingBlock (V : Type*) [Fintype V] (m : ℕ) :=
  ↥(referenceUV_occupiedLabelSets V) × Fin (2*m+1)

/-- The bare-label multi-index of an incoming block. -/
@[expose] noncomputable def referenceUV_incomingBlockIndex {V : Type*} [Fintype V]
    {m : ℕ} (i : ReferenceUVIncomingBlock V m) : V →₀ ℕ :=
  referenceUV_labelIndex i.1.val

private theorem incomingBlockIndex_ne_zero {V : Type*} [Fintype V]
    {m : ℕ} (i : ReferenceUVIncomingBlock V m) : referenceUV_incomingBlockIndex i ≠ 0 := by
  intro h
  have hi : i.1.val ≠ ∅ := by
    have h := i.1.property
    simpa [referenceUV_occupiedLabelSets] using h
  apply hi
  simpa [referenceUV_incomingBlockIndex] using congrArg Finsupp.support h

/-- If the incoming coefficients vanish above a fixed degree, the
finite block index can use that bound on every common carrier. -/
theorem referenceUV_torusFormalLog_fullLabel_eq_incomingBlockCumulants_of_degree_bound
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) (D : ℕ) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL k N M LinearMap.id X heven)
    let A := fun (i : ReferenceUVIncomingBlock V D) =>
      referenceUV_evenExteriorDegree (coeff (referenceUV_incomingBlockIndex i) W) i.2.val
    let b := referenceUV_labelIndex (Finset.univ : Finset V)
    letI : LinearOrder (ReferenceUVIncomingBlock V D) :=
      LinearOrder.lift' (Fintype.equivFin (ReferenceUVIncomingBlock V D))
        (Fintype.equivFin (ReferenceUVIncomingBlock V D)).injective
    (∀ S : Finset V, S.Nonempty → ∀ f, 2 * D < f →
      referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f = 0) →
    ((coeff b (referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL h N M P X heven)) : Algebra.even d) : Algebra d) =
      ∑ S ∈ (Finset.univ : Finset (ReferenceUVIncomingBlock V D)).powerset with b =
        referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S),
        gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h k M)
          (fun i : S => referenceUV_externalSubstitution P (A i).val) := by
  classical
  intro m W A b hD
  let _ : LinearOrder (ReferenceUVIncomingBlock V D) :=
    LinearOrder.lift' (Fintype.equivFin (ReferenceUVIncomingBlock V D))
      (Fintype.equivFin (ReferenceUVIncomingBlock V D)).injective
  let U := referenceUV_labeledIncrement (fun S =>
    ∑ f ∈ Finset.range (2*D+1), referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f)
  have hU : U = ∑ i : ReferenceUVIncomingBlock V D,
      monomial (referenceUV_incomingBlockIndex i) (A i) := by
    unfold U referenceUV_labeledIncrement
    calc
      _ = ∑ S ∈ referenceUV_occupiedLabelSets V,
          monomial (referenceUV_labelIndex S)
            (∑ f ∈ Finset.range (2*D+1),
              referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f) := by
        exact Finset.sum_congr (by ext s; simp [referenceUV_occupiedLabelSets]) fun _ _ => rfl
      _ = _ := by
        rw [Fintype.sum_prod_type, ← Finset.sum_attach (referenceUV_occupiedLabelSets V)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        exact (Fin.sum_univ_eq_sum_range (fun f =>
          monomial (referenceUV_labelIndex i.val)
            (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex i.val) W) f))
          (2*D+1)).symm
  have hstep := referenceUV_torusFormalLog_fullLabel_shellStep_of_blockReadout L hL h k N M P X heven
    (fun _ : Finset V => Finset.range (2*D+1))
    (fun S f => referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f)
    (fun S hS => by
      rw [referenceUV_sum_evenExteriorDegree_of_vanishing _ _ (hD S hS)]
      exact referenceUV_torusFormalLog_coeff_labels_eq_cumulant L hL k N M S LinearMap.id X heven)
  change coeff b (referenceUV_formalSourceShellStep
    (referenceUV_evenTorusExpectation L hL h k M P).toAddMonoidHom U) = _ at hstep
  rw [← hstep, hU]
  have hf := referenceUV_torusShellStep_fullLabel_eq_finiteBlockCumulants L hL h k M P
    referenceUV_incomingBlockIndex incomingBlockIndex_ne_zero A
  dsimp only at hf
  rw [hf]
  exact Finset.sum_congr (by ext S; simp [b]) fun _ _ => rfl

/-- Regrouping the actual upper-band action gives a finite sum of
connected shell cumulants. Every term uses one exterior sector of
each incoming block and only disjoint covering blocks contribute. -/
theorem referenceUV_torusFormalLog_fullLabel_eq_incomingBlockCumulants
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL k N M LinearMap.id X heven)
    let A := fun (i : ReferenceUVIncomingBlock V m) =>
      referenceUV_evenExteriorDegree (coeff (referenceUV_incomingBlockIndex i) W) i.2.val
    let b := referenceUV_labelIndex (Finset.univ : Finset V)
    letI : LinearOrder (ReferenceUVIncomingBlock V m) :=
      LinearOrder.lift' (Fintype.equivFin (ReferenceUVIncomingBlock V m))
        (Fintype.equivFin (ReferenceUVIncomingBlock V m)).injective
    ((coeff b (referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL h N M P X heven)) : Algebra.even d) : Algebra d) =
      ∑ S ∈ (Finset.univ : Finset (ReferenceUVIncomingBlock V m)).powerset with b =
        referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S),
        gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h k M)
          (fun i : S => referenceUV_externalSubstitution P (A i).val) := by
  dsimp only
  exact referenceUV_torusFormalLog_fullLabel_eq_incomingBlockCumulants_of_degree_bound
    L hL h k N M P X heven _
    (fun S _ f hf => referenceUV_evenExteriorDegree_eq_zero_of_carrier_lt _ hf)

end TiltedIsing.Impl.RG
