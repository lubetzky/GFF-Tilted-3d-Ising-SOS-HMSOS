-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStep

/-! # Charge and character laws before removing finite windows -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Nonzero finite rows preserve every additive charge canceled by the
pairing. Apply this to color and to the signed Fermi momentum. -/
theorem finiteStep_charge_support {L X I A : Type*} [AddCommGroup A] {n : ℕ}
    (g : (L × X) → (L × X) → ℂ) (rows : Finset I) (datum : I → FiniteDatum L X n)
    (charge : L → A) (hg : ∀ l m, g l m ≠ 0 → charge l.1 + charge m.1 = 0)
    (hK : ∀ d ∈ rows, ∀ i α x, (datum d).input i α x ≠ 0 → ∑ j, charge (α j) = 0)
    (α : Fin n → L) (x : Fin n → X) (hα : ∑ j, charge (α j) ≠ 0) :
    finiteStep g rows datum α x = 0 := by
  rw [finiteStep_eq_cumulant]
  apply jetKernelOneStepAlternating_charge_support _ charge _ α x hα
  intro β y hβ
  apply Finset.sum_eq_zero
  intro i hi
  let d := datum i
  change d.weight * jetKernelOneStepFiniteContraction d.family g d.window d.input β y = 0
  rw [jetKernelOneStepFiniteContraction_apply]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro z _
  by_contra hz
  let Y := jetKernelOneStepOccurrences z β y
  obtain ⟨hp, hc⟩ := mul_ne_zero_iff.mp hz
  have hall : ∑ j, charge (Y j).1 = 0 := by
    rw [← jetKernelOneStep_sum_occurrences d.family]
    apply Finset.sum_eq_zero
    intro j _
    apply hK i hi
    exact (Finset.prod_ne_zero_iff.mp hp) j (Finset.mem_univ j)
  have hcontract := jetKernelOneStep_cumulant_charge d.family d.even g (fun l => charge l.1) hg
    (fun j => z (Fin.castAdd d.pairs j)) (fun j => z (Fin.natAdd d.pairs j)) hc
  simp only [Y, jetKernelOneStepOccurrences, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right] at hall
  exact hβ (by simpa only [hcontract, zero_add] using hall)

/-- Translation of the finite summation window along with the external
positions. Each complete occurrence keeps its labels and position shift. -/
@[expose] noncomputable def FiniteDatum.translateWindow {L X : Type*} [AddCommGroup X] {n : ℕ}
    (d : FiniteDatum L X n) (t : X) : FiniteDatum L X n :=
  {d with window := d.window.map (Equiv.piCongrRight
    (fun _ => Equiv.prodCongr (Equiv.refl L) (Equiv.addRight t))).toEmbedding}

/-- Covariance holds on translated cutoffs. The output character is the
product over retained occurrences, including any repeated labels. -/
theorem finiteStep_translate {L X I : Type*} [AddCommGroup X] {n : ℕ}
    (g : (L × X) → (L × X) → ℂ) (rows : Finset I) (datum : I → FiniteDatum L X n)
    (t : X) (phase : L → ℂ)
    (hg : ∀ l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (hphase : ∀ l m, g l m ≠ 0 → phase l.1 * phase m.1 = 1)
    (hK : ∀ d ∈ rows, ∀ i α x,
      (datum d).input i α (fun j => x j + t) = (datum d).input i α x * ∏ j, phase (α j))
    (α : Fin n → L) (x : Fin n → X) :
    finiteStep g rows (fun i => (datum i).translateWindow t) α (fun j => x j + t) =
      finiteStep g rows datum α x * ∏ j, phase (α j) := by
  rw [finiteStep_eq_cumulant, finiteStep_eq_cumulant]
  unfold jetKernelOneStepAlternating
  simp only [mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hπ : (∏ j, phase (α j)) = ∏ j, phase ((α ∘ π) j) :=
    (Equiv.prod_comp π (fun j => phase (α j))).symm
  rw [hπ]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  let d := datum i
  let e : (Fin (d.pairs + d.pairs) → L × X) ≃ (Fin (d.pairs + d.pairs) → L × X) :=
    Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.refl L) (Equiv.addRight t)
  let β := α ∘ π
  let y := x ∘ π
  change d.weight * jetKernelOneStepFiniteContraction d.family g (d.window.map e.toEmbedding)
      d.input β (fun j => y j + t) =
    d.weight * (jetKernelOneStepFiniteContraction d.family g d.window d.input β y *
      ∏ j, phase (β j))
  simp only [jetKernelOneStepFiniteContraction_apply, Finset.sum_map, Equiv.coe_toEmbedding,
    mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  have hc : jetKernelOneStepCovariance g (e z) = jetKernelOneStepCovariance g z := by
    ext a b
    exact hg _ _
  rw [hc]
  have hy (j : Fin (d.pairs + d.pairs + n)) :
      jetKernelOneStepOccurrences (e z) β (fun j => y j + t) j =
        ((jetKernelOneStepOccurrences z β y j).1,
          (jetKernelOneStepOccurrences z β y j).2 + t) := by
    refine Fin.addCases ?_ ?_ j
    · intro j
      simp [jetKernelOneStepOccurrences, e, Prod.map]
    · intro j
      simp [jetKernelOneStepOccurrences]
  have hdK : ∀ k α x, d.input k α (fun j => x j + t) =
      d.input k α x * ∏ j, phase (α j) := hK i hi
  have hp : jetKernelOneStepInputProduct d.family d.input
      (jetKernelOneStepOccurrences (e z) β (fun j => y j + t)) =
      jetKernelOneStepInputProduct d.family d.input (jetKernelOneStepOccurrences z β y) *
        ((∏ j, phase (z (Fin.castAdd d.pairs j)).1) *
          (∏ j, phase (z (Fin.natAdd d.pairs j)).1) * ∏ j, phase (β j)) := by
    unfold jetKernelOneStepInputProduct
    simp_rw [hy, hdK]
    rw [Finset.prod_mul_distrib, jetKernelOneStep_prod_occurrences d.family
      (fun j => phase (jetKernelOneStepOccurrences z β y j).1)]
    simp only [jetKernelOneStepOccurrences, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [hp]
  by_cases hz : renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g z) = 0
  · simp only [hz, mul_zero, zero_mul]
  · have hh := jetKernelOneStep_cumulant_phase d.family d.even g (fun l => phase l.1)
      hphase (fun j => z (Fin.castAdd d.pairs j)) (fun j => z (Fin.natAdd d.pairs j)) hz
    rw [hh, one_mul]
    ring

end TiltedIsing.Impl.RG.Packet3

