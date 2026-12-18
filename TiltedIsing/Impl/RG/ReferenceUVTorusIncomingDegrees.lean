-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusFormalShellAssembly
import Mathlib.Tactic

/-! # The exterior-degree regrouping of the incoming torus action

The finite input at a fixed output coefficient is assembled from
the exterior-degree components of every occupied source and
coupling block. The shells are integrated on the common carrier.
-/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The component of an even polynomial in exterior degree (f). -/
@[expose] noncomputable def referenceUV_evenExteriorDegree {n : ℕ} (Z : Algebra.even n)
    (f : ℕ) : Algebra.even n := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin (2*n)))).filter
    (fun u => Even u.card ∧ u.card = f)
  exact ⟨∑ u ∈ S, (monomialBasis n).coord u Z.val • monomialBasis n u,
    grassmannEven_sum _ _ fun u hu =>
      (grassmannEven_of_mem_exteriorPower (Finset.mem_filter.mp hu).2.1
        (monomialBasis_mem_exteriorPower u)).smul _⟩

/-- Reading all possible exterior degrees reconstructs every even
polynomial on the finite carrier, including its scalar component. -/
theorem referenceUV_sum_evenExteriorDegree {n : ℕ} (Z : Algebra.even n) :
    (∑ f ∈ Finset.range (2*n+1), referenceUV_evenExteriorDegree Z f) = Z := by
  classical
  apply Subtype.ext
  let S := (Finset.univ : Finset (Finset (Fin (2*n)))).filter (fun u => Even u.card)
  let c := fun u => (monomialBasis n).coord u Z.val • monomialBasis n u
  have hf (u : Finset (Fin (2*n))) (_ : u ∈ S) : u.card ∈ Finset.range (2*n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ u))
  let C : Algebra.even n →ₐ[ℂ] Algebra n := (Algebra.even n).val
  change C (∑ f ∈ Finset.range (2*n+1), referenceUV_evenExteriorDegree Z f) = C Z
  rw [map_sum]
  calc
    _ = ∑ f ∈ Finset.range (2*n+1), ∑ u ∈ S.filter (fun u => u.card = f), c u := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [C, c, S, referenceUV_evenExteriorDegree, Subalgebra.val_apply, Finset.filter_filter]
    _ = ∑ u ∈ S, c u := Finset.sum_fiberwise_of_maps_to hf c
    _ = C Z := by
      change (∑ u ∈ S, c u) = Z.val
      conv_rhs => rw [← (monomialBasis n).sum_repr Z.val]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro u hu hnot
      have hne : ¬ Even u.card := fun h => hnot (Finset.mem_filter.mpr ⟨hu,h⟩)
      have hz : GrassmannEven Z.val := Z.property
      simp [c, Module.Basis.coord_apply, hz u hne]

/-- An exterior degree above the dimension of the carrier is zero. -/
theorem referenceUV_evenExteriorDegree_eq_zero_of_carrier_lt
    {n f : ℕ} (Z : Algebra.even n) (hf : 2*n < f) :
    referenceUV_evenExteriorDegree Z f = 0 := by
  classical
  apply Subtype.ext
  have h : (Finset.univ : Finset (Finset (Fin (2*n)))).filter
      (fun u => Even u.card ∧ u.card = f) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have he := (Finset.mem_filter.mp hu).2.2
    have hu' : u.card ≤ 2*n := by simpa using Finset.card_le_univ u
    omega
  simp [referenceUV_evenExteriorDegree, h]

/-- When a polynomial has a degree bound independent of the Fourier
carrier, its incoming block sum can use that same bound on every
larger carrier. -/
theorem referenceUV_sum_evenExteriorDegree_of_vanishing {n : ℕ}
    (Z : Algebra.even n) (D : ℕ)
    (hD : ∀ f, D < f → referenceUV_evenExteriorDegree Z f = 0) :
    (∑ f ∈ Finset.range (D+1), referenceUV_evenExteriorDegree Z f) = Z := by
  calc
    _ = ∑ f ∈ Finset.range (max D (2*n)+1), referenceUV_evenExteriorDegree Z f := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro f _ hf
      apply hD f
      simp only [Finset.mem_range] at hf
      omega
    _ = ∑ f ∈ Finset.range (2*n+1), referenceUV_evenExteriorDegree Z f := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro f _ hf
      apply referenceUV_evenExteriorDegree_eq_zero_of_carrier_lt
      simp only [Finset.mem_range] at hf
      omega
    _ = Z := referenceUV_sum_evenExteriorDegree Z

/-- Regrouping the actual intermediate formal log by incoming exterior
degree gives the direct shell coefficient at the lower scale. All
fermion degrees in each occupied block use the same finite carrier. -/
theorem referenceUV_torusFormalLog_fullLabel_shellStep_by_exteriorDegree
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) :
    let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL k N M LinearMap.id X heven)
    let U := referenceUV_labeledIncrement (fun S =>
      ∑ f ∈ Finset.range (2*n+1), referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f)
    let E := referenceUV_evenTorusExpectation L hL h k M P
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceShellStep E.toAddMonoidHom U) =
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)) := by
  intro n W U E
  refine referenceUV_torusFormalLog_fullLabel_shellStep_of_blockReadout L hL h k N M
    P X heven (fun _ => Finset.range (2*n+1))
    (fun S f => referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f) ?_
  intro S _
  rw [referenceUV_sum_evenExteriorDegree]
  exact referenceUV_torusFormalLog_coeff_labels_eq_cumulant L hL k N M S LinearMap.id X heven

end TiltedIsing.Impl.RG
