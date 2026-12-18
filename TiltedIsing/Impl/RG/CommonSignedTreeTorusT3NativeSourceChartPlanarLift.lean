-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarRawTransport
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedColorFibre

/-! # Signed transport on the absolute retained-word fibre -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The absolute retained-image sum commutes with the exterior projection.
Each permutation reindexes the lifts of its own ordered quotient tuple. -/
theorem sourcedLift_tsum_alternating_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ}
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (a : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (h : ∀ π : Equiv.Perm (Fin n), Summable
      (fun y : Transfer.HmsosSampledShellPositionLifts Γ (x ∘ π) => F (a ∘ π) y.val)) :
    jetKernelOneStepAlternating
      (fun b z => ∑' y : Transfer.HmsosSampledShellPositionLifts Γ z, F b y.val) a x =
      ∑' y : Transfer.HmsosSampledShellPositionLifts Γ x,
        jetKernelOneStepAlternating F a y.val := by
  let e := Transfer.hmsosSampledShell_positionLifts_perm Γ x
  have hπ (π : Equiv.Perm (Fin n)) : Summable
      (fun y : Transfer.HmsosSampledShellPositionLifts Γ x =>
        (π.sign : ℂ) * F (a ∘ π) (e π y).val) :=
    ((e π).summable_iff.mpr (h π)).mul_left _
  have hs (π : Equiv.Perm (Fin n)) : Summable
      (fun y : Transfer.HmsosSampledShellPositionLifts Γ x =>
        (π.sign : ℂ) * F (a ∘ π) (y.val ∘ π)) := hπ π
  unfold jetKernelOneStepAlternating
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun π _ => hs π)]
  apply congrArg ((n.factorial : ℂ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro π _
  rw [tsum_mul_left]
  exact congrArg ((π.sign : ℂ) * ·) ((e π).tsum_eq (fun y => F (a ∘ π) y.val)).symm

/-- A product of per-leg phases can pass through the alternating projection. -/
theorem sourcedLift_alternating_phase
    {n : ℕ} (χ : JetLeg → (ℤ × ℤ) → ℂ)
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepAlternating (fun b y => (∏ j, χ (b j) (y j)) * F b y) a x =
      (∏ j, χ (a j) (x j)) * jetKernelOneStepAlternating F a x := by
  have hπ (π : Equiv.Perm (Fin n)) :
      (∏ j, χ ((a ∘ π) j) ((x ∘ π) j)) = ∏ j, χ (a j) (x j) :=
    Equiv.prod_comp π (fun j => χ (a j) (x j))
  simp only [jetKernelOneStepAlternating, hπ]
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun π _ => mul_left_comm _ _ _

/-- A bulk child is the absolute phased row of its own raw kernel. -/
theorem JetKernelOneStepColorDatum.liftedInput_eq_liftedSourcedInput
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : Fin r → JetKernel p) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ)
    (i : Fin r) (a : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) :
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    d.liftedInput V τ ρ s i a x =
      d.liftedSourcedInput (fun n => (V i).value (n + 2)) χ ρ s i a x := by
  intro χ
  let E := finCongr (d.length i).symm
  have hOrder := Equiv.prod_comp E (fun j => (s : ℂ) ^ (a j).2.order)
  have hPhase := Equiv.prod_comp E (fun j => χ (a j) (x j))
  let a' := a ∘ E
  let x' := x ∘ E
  let f := (V i).value (d.degree i + 2) a' x'
  let C (n : ℕ) : ℂ := ((ρ ^ n * Real.sqrt s ^ n : ℝ) : ℂ)
  change (C (d.family.words i).length * (∏ j, (s : ℂ) ^ (a j).2.order)) *
      (if jetKernelOneStepWordColorMask (d.color i) a' then f * (∏ j, χ (a j) (x j)) else 0) =
    if jetKernelOneStepWordColorMask (d.color i) a' then
      C (d.degree i + 2) * (∏ j, (s : ℂ) ^ (a' j).2.order) *
        ((∏ j, χ (a' j) (x' j)) * f) else 0
  rw [congrArg C (d.length i)]
  change (∏ j, (s : ℂ) ^ (a' j).2.order) = _ at hOrder
  change (∏ j, χ (a' j) (x' j)) = _ at hPhase
  rw [hOrder, hPhase]
  split_ifs <;> simp only [mul_zero, mul_comm f]

end TiltedIsing.Impl.RG
