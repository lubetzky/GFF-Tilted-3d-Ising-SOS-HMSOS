-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums
import Mathlib.Data.Finset.Sort

/-! # Canonical ordered occurrence shape of a balanced scalar tuple -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG

/-- Sort the black and white fibres of a balanced tuple in original
field order, and sort the sources at each endpoint in source order.
The allocation sends each of the two ordered sources to its vertex. -/
@[expose] noncomputable def selectedP180ScalarShapeOfWords
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (hpos : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg) (allocate : Fin 2 → Fin (r+1))
    (hBalance :
      let enum := jetKernelOneStepInputEnum f
      let black (k : Fin (Fintype.card (Σ i, Fin (f i)))) : Prop :=
        (legs (enum.symm k).1 (enum.symm k).2).1.2 = true
      Fintype.card {k // ¬ black k} = Fintype.card {k // black k}) :
    SelectedP180ScalarShape := by
  classical
  let enum := jetKernelOneStepInputEnum f
  let black (k : Fin (Fintype.card (Σ i, Fin (f i)))) : Prop :=
    (legs (enum.symm k).1 (enum.symm k).2).1.2 = true
  let q := Fintype.card {k // black k}
  let b := Fintype.orderIsoFinOfCardEq {k // black k} (rfl : Fintype.card {k // black k} = q)
  let w := Fintype.orderIsoFinOfCardEq {k // ¬ black k} (show Fintype.card {k // ¬ black k} = q from hBalance)
  let drop : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Fin q ⊕ Fin q :=
    (Equiv.refl _).sumCongr (Equiv.sumEmpty _ _)
  let pick := (drop.trans (b.toEquiv.sumCongr w.toEquiv)).trans ((Equiv.sumCompl black).trans enum.symm)
  let src (i : Fin (r+1)) := Fintype.card {l : Fin 2 // allocate l = i}
  let n (i : Fin (r+1)) := Fintype.orderIsoFinOfCardEq {l : Fin 2 // allocate l = i}
    (rfl : Fintype.card {l : Fin 2 // allocate l = i} = src i)
  let srcEnum : (Σ i, Fin (src i)) ≃ Fin 2 :=
    (Equiv.sigmaCongrRight fun i => (n i).toEquiv).trans (Equiv.sigmaFiberEquiv allocate)
  exact
    { r := r
      fields := f
      fields_even := hf
      fields_positive := hpos
      sources := src
      legs := legs
      q := q
      pick := pick
      sourceSlots := srcEnum.symm
      sourceSlots_ordered := fun i => (Subtype.strictMono_coe _).comp (n i).strictMono
      black := fun k => (b k).property
      white := fun k => Bool.eq_false_of_not_eq_true (w k).property
      black_ordered := by
        intro i j hij
        have he (k : Fin q) : enum (pick (.inl k)) = (b k).val := enum.apply_symm_apply _
        change enum (pick (.inl i)) < enum (pick (.inl j))
        rw [he,he]
        exact (b.strictMono hij : (b i).val < (b j).val)
      white_ordered := by
        intro i j hij
        have he (k : Fin q) : enum (pick (.inr (.inl k))) = (w k).val := enum.apply_symm_apply _
        change enum (pick (.inr (.inl i))) < enum (pick (.inr (.inl j)))
        rw [he,he]
        exact (w.strictMono hij : (w i).val < (w j).val)
      output := fun k => k.elim0 }

/-- The canonical source slots retain the vertex assigned to each
original source. Sorting the source fibre preserves this allocation. -/
theorem selectedP180ScalarShapeOfWords_sourceVertex
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (hpos : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg) (allocate : Fin 2 → Fin (r+1))
    (hBalance : _) (l : Fin 2) :
    ((selectedP180ScalarShapeOfWords hf hpos legs allocate hBalance).sourceSlots l).1.val =
      (allocate l).val := rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
