-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChartOrdering
public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-! # Original occurrences of a canonical prepared parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The retained selection for the canonical chart is the range of the
printed embedding in each original child, before ordering the output. -/
noncomputable def preparedParentRetained {s m : ℕ} (A : PlaneWickDatum s m)
    (i : Fin s) : Finset (Fin (2 * (A.degree i + 1))) := by
  classical
  exact Finset.univ.filter fun x => (⟨i, x⟩ : PlaneSlot A.degree) ∈ Set.range A.external

private theorem preparedParentRetained_mem {s m : ℕ} (A : PlaneWickDatum s m)
    (i : Fin s) (x : Fin (2 * (A.degree i + 1))) :
    x ∈ preparedParentRetained A i ↔ (⟨i, x⟩ : PlaneSlot A.degree) ∈ Set.range A.external := by
  simp [preparedParentRetained]

/-- The chart and printed valences give the same complete input degree. -/
theorem preparedParentDegree_length {s m : ℕ} (A : PlaneWickDatum s m) (i : Fin s) :
    2 * A.degree i + 2 = 2 * (A.degree i + 1) := by omega

/-- The canonical selected subsets, cast back to the original child slot
numbers. The cast changes the degree convention only. -/
noncomputable def preparedParentSelections {s m : ℕ} (A : PlaneWickDatum s m) :
    JetKernelOneStepSelections (fun i => 2 * A.degree i + 2)
      (fun i => (preparedParentRetained A i).card) :=
  fun i => ⟨(preparedParentRetained A i).map (finCongr (preparedParentDegree_length A i).symm).toEmbedding,
    Finset.card_map _⟩

/-- Restore an original occurrence from the chart's complete input degree. -/
noncomputable def preparedParentSlotEquiv {s m : ℕ} (A : PlaneWickDatum s m) :
    JetKernelOneStepInputSlots (fun i => 2 * A.degree i + 2) ≃ PlaneSlot A.degree :=
  Equiv.sigmaCongrRight fun i => finCongr (preparedParentDegree_length A i)

private theorem preparedParentSelections_mem {s m : ℕ} (A : PlaneWickDatum s m)
    (v : JetKernelOneStepInputSlots (fun i => 2 * A.degree i + 2)) :
    v.2 ∈ (preparedParentSelections A v.1).val ↔
      preparedParentSlotEquiv A v ∈ Set.range A.external := by
  rcases v with ⟨i, v⟩
  change v ∈ (preparedParentRetained A i).map
    (finCongr (preparedParentDegree_length A i).symm).toEmbedding ↔ _
  rw [Finset.mem_map_equiv]
  exact preparedParentRetained_mem A i (Fin.cast (preparedParentDegree_length A i) v)

/-- Each enumerated canonical occurrence has exactly its printed role.
Retaining an occurrence takes precedence over its fast-field colour. -/
theorem preparedParentRole_eq {s m : ℕ} (A : PlaneWickDatum s m)
    (black : PlaneSlot A.degree → Bool)
    (v : JetKernelOneStepInputSlots (fun i => 2 * A.degree i + 2)) :
    let role := jetKernelOneStepInputRole (preparedParentSelections A)
      (fun i x => jetKernelOneStepColorRepresentative (black (preparedParentSlotEquiv A ⟨i, x⟩)))
    let u := preparedParentSlotEquiv A v
    role (jetKernelOneStepInputEnum _ v) = if u ∈ Set.range A.external then .external
      else if black u then .fastBlack else .fastWhite := by
  classical
  rcases v with ⟨i, x⟩
  intro role u
  dsimp only [role, jetKernelOneStepInputRole]
  rw [Equiv.symm_apply_apply]
  dsimp only [u]
  have hmem := preparedParentSelections_mem A
    (⟨i, x⟩ : JetKernelOneStepInputSlots (fun i => 2 * A.degree i + 2))
  have hc (b : Bool) : (jetKernelOneStepColorRepresentative b).1.val % 2 = 0 ↔ b = true := by
    cases b <;> decide
  exact if_congr hmem rfl (if_congr (hc _) rfl rfl)

/-- The retained range corresponds to the external role fibre, and the
original output ordering supplies the exact multiplicity. -/
theorem preparedParentRole_externalCount {s m : ℕ} (A : PlaneWickDatum s m)
    (black : PlaneSlot A.degree → Bool) :
    let role := jetKernelOneStepInputRole (preparedParentSelections A)
      (fun i x => jetKernelOneStepColorRepresentative (black (preparedParentSlotEquiv A ⟨i, x⟩)))
    firstTreeRoleCount role .external = 2 * (m + 1) := by
  classical
  intro role
  let enum := jetKernelOneStepInputEnum (fun i => 2 * A.degree i + 2)
  let e := (preparedParentSlotEquiv A).symm.trans enum
  have he (v : PlaneSlot A.degree) : v ∈ Set.range A.external ↔ role (e v) = .external := by
    have hr := preparedParentRole_eq A black ((preparedParentSlotEquiv A).symm v)
    simp only [Equiv.apply_symm_apply] at hr
    change role (e v) = _ at hr
    rw [hr]
    by_cases hv : v ∈ Set.range A.external
    · simp [hv]
    · cases black v <;> simp [hv]
  let E : Fin (2 * (m + 1)) ≃ {i // role i = .external} :=
    A.external.toEquivRange.trans (e.subtypeEquiv (q := fun i => role i = .external) he)
  exact (Fintype.card_congr E).symm.trans (Fintype.card_fin _)

/-- On either colour, the fast role fibre is the actual filtered
complement of the retained embedding. No coincident sites are merged. -/
theorem preparedParentRole_fastCount {s m : ℕ} (A : PlaneWickDatum s m)
    (black : PlaneSlot A.degree → Bool) (b : Bool) :
    let role := jetKernelOneStepInputRole (preparedParentSelections A)
      (fun i x => jetKernelOneStepColorRepresentative (black (preparedParentSlotEquiv A ⟨i, x⟩)))
    firstTreeRoleCount role (if b then .fastBlack else .fastWhite) =
      ((planeInternalSlots A).filter fun u => black u == b).length := by
  classical
  intro role
  let enum := jetKernelOneStepInputEnum (fun i => 2 * A.degree i + 2)
  let e := (preparedParentSlotEquiv A).symm.trans enum
  let l := (planeInternalSlots A).filter (fun u => black u == b)
  have hl : l.Nodup := (planeInternalSlots_nodup A).filter _
  have he (v : PlaneSlot A.degree) : v ∈ l ↔ role (e v) = (if b then .fastBlack else .fastWhite) := by
    have hr := preparedParentRole_eq A black ((preparedParentSlotEquiv A).symm v)
    simp only [Equiv.apply_symm_apply] at hr
    change role (e v) = _ at hr
    rw [hr]
    simp only [l, List.mem_filter, planeInternalSlots_mem, beq_iff_eq]
    by_cases hv : v ∈ Set.range A.external <;> cases black v <;> cases b <;>
      simp [hv]
  let E : Fin l.length ≃ {i // role i = (if b then .fastBlack else .fastWhite)} :=
    (List.Nodup.getEquiv l hl).trans
      (e.subtypeEquiv (q := fun i => role i = (if b then .fastBlack else .fastWhite)) he)
  exact (Fintype.card_congr E).symm.trans (Fintype.card_fin _)

/-- A balanced printed selection gives one canonical chart datum with the
same retained subsets and original complete-word colours. -/
noncomputable def preparedParentCanonicalDatum {s m : ℕ} (A : PlaneWickDatum s m)
    (hs : 0 < s) (black : PlaneSlot A.degree → Bool)
    (hb : ((planeInternalSlots A).filter fun u => black u == false).length =
      ((planeInternalSlots A).filter fun u => black u == true).length) :
    JetKernelOneStepColorDatum s where
  arity_pos := hs
  degree i := 2 * A.degree i
  retained i := (preparedParentRetained A i).card
  selection := preparedParentSelections A
  color i x := black (preparedParentSlotEquiv A ⟨i, x⟩)
  balanced := (preparedParentRole_fastCount A black false).trans
    (hb.trans (preparedParentRole_fastCount A black true).symm)
  nonconstant := (preparedParentRole_externalCount A black).symm ▸ (by omega)
  even i := ⟨A.degree i + 1, by omega⟩

/-- Counts of contracted pairs and external slots are unchanged under
the passage to the canonical datum. -/
theorem preparedParentCanonicalDatum_counts {s m : ℕ} (A : PlaneWickDatum s m)
    (hs : 0 < s) (black : PlaneSlot A.degree → Bool)
    (hb : ((planeInternalSlots A).filter fun u => black u == false).length =
      ((planeInternalSlots A).filter fun u => black u == true).length) :
    let d := preparedParentCanonicalDatum A hs black hb
    d.pairs = ((planeInternalSlots A).filter fun u => black u == true).length ∧
      d.external = 2 * (m + 1) :=
  ⟨preparedParentRole_fastCount A black true, preparedParentRole_externalCount A black⟩

/-- Two orderings of a retained subset differ by one unique permutation.
This is the permutation summed by the exterior alternating average. -/
theorem preparedParentRetainedOrder_existsUnique {n : ℕ} {ι : Type*} [Fintype ι]
    (a b : Fin n ↪ ι) (hr : Set.range b = Set.range a) :
    ∃! σ : Equiv.Perm (Fin n), ∀ i, a (σ i) = b i := by
  classical
  let σ := b.toEquivRange.trans ((Set.equivOfEq hr).trans a.toEquivRange.symm)
  have hσ (i : Fin n) : a (σ i) = b i := by
    change a (a.toEquivRange.symm (Set.equivOfEq hr (b.toEquivRange i))) = b i
    exact congrArg Subtype.val
      (a.toEquivRange.apply_symm_apply (Set.equivOfEq hr (b.toEquivRange i)))
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  apply Equiv.ext
  intro i
  exact a.injective ((hτ i).trans (hσ i).symm)

end TiltedIsing.Impl.Reference.GMT17Printed
