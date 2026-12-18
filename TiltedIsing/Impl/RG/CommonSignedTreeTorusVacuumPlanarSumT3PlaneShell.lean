-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneVertex

/-! # Independent finite plane field and scalar shell evaluators -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- The empty finite coefficient family. -/
@[expose] noncomputable def PhysicalT3PlaneRows.empty : PhysicalT3PlaneRows :=
  ⟨PEmpty, inferInstance, PEmpty.elim⟩

@[simp] theorem PhysicalT3PlaneRows.total_empty : empty.total = 0 := by
  change (∑ i : PEmpty, (PEmpty.elim i : ℂ)) = 0
  exact Finset.sum_of_isEmpty _

/-- A prescribed local or primitive contribution at one coordinate. -/
@[expose] noncomputable def PhysicalT3PlaneRows.single (z : ℂ) : PhysicalT3PlaneRows :=
  ⟨Unit, inferInstance, fun _ => z⟩

@[simp] theorem PhysicalT3PlaneRows.total_single (z : ℂ) : (single z).total = z := by
  change (∑ _ : Unit, z) = z
  exact Fintype.sum_unique _

/-- Keep the outer address of a finite union of row families. -/
@[expose] noncomputable def PhysicalT3PlaneRows.bind {I : Type} [Fintype I]
    (R : I → PhysicalT3PlaneRows) : PhysicalT3PlaneRows :=
  letI (i : I) : Fintype (R i).Index := (R i).finite
  ⟨Σ i, (R i).Index, inferInstance, fun h => (R h.1).amplitude h.2⟩

@[simp] theorem PhysicalT3PlaneRows.total_bind {I : Type} [Fintype I]
    (R : I → PhysicalT3PlaneRows) : (bind R).total = ∑ i, (R i).total := by
  letI (i : I) : Fintype (R i).Index := (R i).finite
  exact Fintype.sum_sigma _

/-- Preserve the addresses when multiplying by a signed linear factor. -/
@[expose] noncomputable def PhysicalT3PlaneRows.scale (z : ℂ) (R : PhysicalT3PlaneRows) :
    PhysicalT3PlaneRows :=
  ⟨R.Index, R.finite, fun h => z * R.amplitude h⟩

@[simp] theorem PhysicalT3PlaneRows.total_scale (z : ℂ) (R : PhysicalT3PlaneRows) :
    (scale z R).total = z * R.total := by
  exact (Finset.mul_sum _ _ _).symm

/-- Disjoint addition retains the branch of each row. -/
@[expose] noncomputable def PhysicalT3PlaneRows.add (R S : PhysicalT3PlaneRows) :
    PhysicalT3PlaneRows := by
  letI : Fintype R.Index := R.finite
  letI : Fintype S.Index := S.finite
  exact ⟨R.Index ⊕ S.Index, inferInstance, Sum.elim R.amplitude S.amplitude⟩

@[simp] theorem PhysicalT3PlaneRows.total_add (R S : PhysicalT3PlaneRows) :
    (add R S).total = R.total + S.total := by
  letI : Fintype R.Index := R.finite
  letI : Fintype S.Index := S.finite
  exact Fintype.sum_sum_type _

/-- A common finite window selects the literal canonical data and the
complete internal words, each at its original degree. -/
structure PhysicalT3PlaneShellCutoff where
  self : Finset JetKernelOneStepCanonicalSelfIndex
  branch : Finset (Σ k : ℕ, JetKernelOneStepColorDatum (k + 2))
  scalar : Finset (Σ k : ℕ, SourceRGVacuumColorDatum (k + 1))
  internal : (q : ℕ) → Finset (Fin (q + q) → JetLeg × Pt)

namespace PhysicalT3PlaneShellCutoff

/-- Truncate one positive-degree datum in the native contraction, and
use the native degree sector. -/
@[expose] noncomputable def fieldDatum {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) {s : ℕ} (d : JetKernelOneStepColorDatum (s + 1))
    (U : SourceWord → Raw) (w : SourceWord) : Raw :=
  fun n α x => if h : n = d.external then
    let b : Fin d.external → JetLeg := h ▸ α
    let y : Fin d.external → Pt := h ▸ x
    @physicalT3FiniteNativeContraction s d.pairs d.external d.family w (F.internal d.pairs)
      d.mask g.value U b y
  else 0

/-- The independent field truncation of `orderedField`: carry, canonical
self data and positive branching orders. The unary source factorial in
`fieldDatum` cancels against the unique allocation. -/
@[expose] noncomputable def field {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (w : SourceWord) : Raw :=
  fun n α x => (U w n α x + ∑ d : F.self, F.fieldDatum g d.val.datum U w n α x) +
    ∑ d : F.branch, F.fieldDatum g d.val.2 U w n α x

/-- The finite field-free root cuts the same internal word sum as the
connected scalar root. The source-free case pins the first child. -/
@[expose] noncomputable def scalarDatum {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) {s : ℕ} (d : SourceRGVacuumColorDatum (s + 1))
    (U : SourceWord → Raw) (w : SourceWord) : ℂ :=
  physicalT3PlaneFiniteVertex d.family w (F.internal _) d.mask g.value
    (fun i v => if w = [] ∧ i.val = 0 then pin (U v) else U v)
    (fun i => (Fin.cast d.vacuum i).elim0) (fun i => (Fin.cast d.vacuum i).elim0)

/-- The independent finite sum over original connected scalar roots. -/
@[expose] noncomputable def scalarRead {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (w : SourceWord) : ℂ :=
  ∑ d : F.scalar, F.scalarDatum g d.val.2 U w

/-- A shell vertex retains all the available lower histories on its
native output sector. -/
@[expose] noncomputable def fieldDatumRows {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) {s : ℕ} (d : JetKernelOneStepColorDatum (s + 1))
    (R : PhysicalT3PlaneCoefficientRows) (w : SourceWord)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) : PhysicalT3PlaneRows :=
  if h : n = d.external then
    let b : Fin d.external → JetLeg := h ▸ α
    let y : Fin d.external → Pt := h ▸ x
    @physicalT3PlaneVertexRows s d.pairs d.external d.family w (F.internal d.pairs)
      d.mask g.value (fun _ => R) b y
  else PhysicalT3PlaneRows.empty

/-- The field sum is a disjoint union including the original carry. -/
@[expose] noncomputable def fieldRows {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) (R : PhysicalT3PlaneCoefficientRows) :
    PhysicalT3PlaneCoefficientRows :=
  fun w n α x => ((R w n α x).add
    (PhysicalT3PlaneRows.bind fun d : F.self => F.fieldDatumRows g d.val.datum R w n α x)).add
    (PhysicalT3PlaneRows.bind fun d : F.branch => F.fieldDatumRows g d.val.2 R w n α x)

/-- Attach the original first-child constraint to the empty scalar word.
The condition is on the full plane tuple of that child. -/
@[expose] noncomputable def scalarChildRows (R : PhysicalT3PlaneCoefficientRows)
    (w : SourceWord) {s : ℕ} (i : Fin (s + 1)) : PhysicalT3PlaneCoefficientRows :=
  fun v n α x => if (w = [] ∧ i.val = 0) ∧ ¬ (∀ j : Fin n, j.val = 0 → x j = 0)
    then PhysicalT3PlaneRows.empty else R v n α x

/-- The scalar contraction retains the ordered lower occurrences in
every slot, including the pinned slot of a source-free vacuum. -/
@[expose] noncomputable def scalarDatumRows {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) {s : ℕ} (d : SourceRGVacuumColorDatum (s + 1))
    (R : PhysicalT3PlaneCoefficientRows) (w : SourceWord) : PhysicalT3PlaneRows :=
  physicalT3PlaneVertexRows d.family w (F.internal _) d.mask g.value
    (scalarChildRows R w)
    (fun i => (Fin.cast d.vacuum i).elim0) (fun i => (Fin.cast d.vacuum i).elim0)

/-- The finite scalar row family indexed by connected root and its
ordered children. -/
@[expose] noncomputable def scalarRows {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) (R : PhysicalT3PlaneCoefficientRows)
    (w : SourceWord) : PhysicalT3PlaneRows :=
  PhysicalT3PlaneRows.bind fun d : F.scalar => F.scalarDatumRows g d.val.2 R w

private theorem fieldDatumRows_total {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) {s : ℕ} (d : JetKernelOneStepColorDatum (s+1))
    (R : PhysicalT3PlaneCoefficientRows) (U : SourceWord → Raw)
    (h : ∀ w n α x, (R w n α x).total = U w n α x)
    (w : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    (F.fieldDatumRows g d R w n α x).total = F.fieldDatum g d U w n α x := by
  by_cases hD : n = d.external
  · subst n
    unfold fieldDatumRows fieldDatum
    simp only [dite_true]
    let a : GaussianOccurrenceFamily (Fin (s + 1)) (d.pairs + d.pairs + d.external) := d.family
    have heven (i : Fin (s + 1)) : Even (a.words i).length :=
      (d.length i).symm ▸ d.even i
    exact (@physicalT3PlaneVertexRows_total_of_childTotals s d.pairs d.external
      a heven w (F.internal d.pairs) d.mask g.value (fun _ => U) (fun _ => R)
      (fun _ => h) α x).trans
      (@physicalT3PlaneFiniteVertex_const s d.pairs d.external a w
        (F.internal d.pairs) d.mask g.value U α x)
  · unfold fieldDatumRows fieldDatum
    simp only [dite_eq_right hD]
    exact PhysicalT3PlaneRows.total_empty

/-- Grouping the child fibres at fixed cutoff recovers the field
operator, with its carry and all native coefficients. -/
theorem fieldRows_total_of_childTotals {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) (R : PhysicalT3PlaneCoefficientRows) (U : SourceWord → Raw)
    (h : ∀ w n α x, (R w n α x).total = U w n α x)
    (w : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    (F.fieldRows g R w n α x).total = F.field g U w n α x := by
  simp only [fieldRows, field, PhysicalT3PlaneRows.total_add, PhysicalT3PlaneRows.total_bind,
    h, F.fieldDatumRows_total g _ R U h]

/-- Grouping the child fibres at fixed cutoff recovers the scalar
operator with its original empty-word pin. -/
theorem scalarRows_total_of_childTotals {p} (F : PhysicalT3PlaneShellCutoff)
    (g : JetKernelOneStepPairingData p) (R : PhysicalT3PlaneCoefficientRows) (U : SourceWord → Raw)
    (h : ∀ w n α x, (R w n α x).total = U w n α x)
    (w : SourceWord) : (F.scalarRows g R w).total = F.scalarRead g U w := by
  unfold scalarRows scalarRead
  rw [PhysicalT3PlaneRows.total_bind]
  apply Finset.sum_congr rfl
  intro d _
  unfold scalarDatumRows scalarDatum
  refine physicalT3PlaneVertexRows_total_of_childTotals d.val.2.family
    (fun i => (d.val.2.length i).symm ▸ d.val.2.even i) _ _ _ _ _ _ ?_ _ _
  intro i v n α x
  unfold scalarChildRows
  by_cases hp : w = [] ∧ i.val = 0
  · by_cases hx : ∀ j : Fin n, j.val = 0 → x j = 0
    · rw [ite_eq_right (fun hpin => hpin.2 hx), ite_eq_left hp]
      exact (h v n α x).trans ((if_pos hx).symm)
    · rw [ite_eq_left ⟨hp, hx⟩, ite_eq_left hp]
      exact PhysicalT3PlaneRows.total_empty.trans ((if_neg hx).symm)
  · rw [ite_eq_right (fun hpin => hp hpin.1), ite_eq_right hp]
    exact h v n α x

end PhysicalT3PlaneShellCutoff

end TiltedIsing.Impl.RG.Packet3
