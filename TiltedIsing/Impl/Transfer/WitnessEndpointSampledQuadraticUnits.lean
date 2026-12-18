-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
public import TiltedIsing.Impl.RG.RenormalizedTreeContraction
import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport
import Mathlib.Tactic

/-! # Signed transport between physical and unit-Gram sampled covariances -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. With fixed contracted labels, restoring the
physical sampled covariance multiplies the signed cumulant by a
single scalar. The scalar is independent of all positions and
commutes with the character phases of moving the marked slots. -/
theorem witnessEndpoint_sampledCumulant_eq_unit_mul
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (s c : ℝ) (hs : 0 < s) (hc : 0 < c)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (left right : Fin q → JetLeg)
    (hl : ∀ i, (left i).1.val % 2 = 0) (hr : ∀ i, (right i).1.val % 2 = 1)
    (l w : Fin q → Q[Γ]) (u v : Fin q → ℂ) :
    let M : Matrix (Fin q) (Fin q) ℂ := fun i k => u i * v k *
      finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (left i, l i))
        (finiteVolumeBBFSiteLeg Γ (right k, w k))
    let U : Matrix (Fin q) (Fin q) ℂ := fun i k => u i * v k *
      finiteVolumeJetBBFUnitPairing Γ τ g s c (left i, l i) (right k, w k)
    renormalizedVertexCumulant a M =
      ((c : ℂ) ^ q * (s : ℂ) ^ ((∑ i, (left i).2.order) + ∑ i, (right i).2.order)) *
        renormalizedVertexCumulant a U := by
  intro M U
  let x (i : Fin q) := (c : ℂ) * (s : ℂ) ^ (left i).2.order
  let y (i : Fin q) := (s : ℂ) ^ (right i).2.order
  have hmat : M = fun i k => x i * y k * U i k := by
    funext i k
    dsimp only [M, U, x, y]
    rw [finiteVolumeBBFGridPairing_eq_scaled_unit Γ τ g s c hs hc _ _ (hl i) (hr k)]
    push_cast
    rw [pow_add]
    ring
  rw [hmat, jetKernelOneStep_cumulant_row_column a heven U x y]
  have hprod : (∏ i, x i) * (∏ i, y i) =
      (c : ℂ) ^ q * (s : ℂ) ^ ((∑ i, (left i).2.order) + ∑ i, (right i).2.order) := by
    simp only [x, y, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, pow_add, mul_assoc]
  rw [hprod]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The same factors apply to the difference of
the actual signed physical readouts before summing over anchors.
This keeps the displacement estimate valid at singular boundary
characters. -/
theorem witnessEndpoint_sampledCumulantReadout_sub_eq_unit_mul
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (s c : ℝ) (hs : 0 < s) (hc : 0 < c)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (left right : Fin q → JetLeg)
    (hl : ∀ i, (left i).1.val % 2 = 0) (hr : ∀ i, (right i).1.val % 2 = 1)
    (l w l' w' : Fin q → Q[Γ]) (u v : Fin q → ℂ) (E E' : ℂ) :
    let M : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (left i, l i))
        (finiteVolumeBBFSiteLeg Γ (right k, w k))
    let M' : Matrix (Fin q) (Fin q) ℂ := fun i k => u i * v k *
      finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (left i, l' i))
        (finiteVolumeBBFSiteLeg Γ (right k, w' k))
    let U : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      finiteVolumeJetBBFUnitPairing Γ τ g s c (left i, l i) (right k, w k)
    let U' : Matrix (Fin q) (Fin q) ℂ := fun i k => u i * v k *
      finiteVolumeJetBBFUnitPairing Γ τ g s c (left i, l' i) (right k, w' k)
    E' * renormalizedVertexCumulant a M' - E * renormalizedVertexCumulant a M =
      ((c : ℂ) ^ q * (s : ℂ) ^ ((∑ i, (left i).2.order) + ∑ i, (right i).2.order)) *
        (E' * renormalizedVertexCumulant a U' - E * renormalizedVertexCumulant a U) := by
  intro M M' U U'
  have h := witnessEndpoint_sampledCumulant_eq_unit_mul Γ τ g s c hs hc a heven left right
    hl hr l w (fun _ => 1) (fun _ => 1)
  dsimp only at h
  simp only [one_mul] at h
  rw [show renormalizedVertexCumulant a M = _ from h,
    witnessEndpoint_sampledCumulant_eq_unit_mul Γ τ g s c hs hc a heven left right
      hl hr l' w' u v]
  change E' * (_ * renormalizedVertexCumulant a U') - E * (_ * renormalizedVertexCumulant a U) = _
  ring

end TiltedIsing.Impl.Transfer
