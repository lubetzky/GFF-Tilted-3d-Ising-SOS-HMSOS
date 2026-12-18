-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumCount
import Mathlib.Tactic

/-! # Connected-order summation with the original source allocations -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- The original allocation remains visible in every row, including
the exceptional and omitted branches. -/
@[expose] def PhysicalVacuumFirstChangeIndex.owner
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {hT : T ∈ D.tori} {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E} :
    PhysicalVacuumFirstChangeIndex D hT e k → (Fin (m+1) → Fin (k+1))
  | .regular _ a _ _ => a.1
  | .exceptional _ owner _ _ _ => owner
  | .omitted owner _ => owner

private theorem vacuumAllocatedOrder_norm_le
    {I : Type*} {m k : ℕ} (owner : I → Fin (m+1) → Fin (k+1)) (f₀ : I → ℂ)
    {B L a : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (h : ∀ o, let c (z : {z : I // owner z = o}) := ‖f₀ z.val‖
      Summable c ∧ (∑' z, c z) ≤ B * L^(m+1) * a^k * sourceAllocationFactor o) :
    Summable (fun z => ‖f₀ z‖) ∧ (∑' z, ‖f₀ z‖) ≤ B*(2*L)^(m+1)*(2*a)^k := by
  classical
  let F (o : Fin (m+1) → Fin (k+1)) := {z : I // owner z = o}
  let f (z : Σ o, F o) := ‖f₀ z.2.val‖
  let eqv := Equiv.sigmaFiberEquiv owner
  have hf (o : Fin (m+1) → Fin (k+1)) : Summable (fun z : F o => f ⟨o,z⟩) :=
    (h o).1
  have hs : Summable f :=
    (summable_sigma_of_nonneg (fun z => norm_nonneg _)).2 ⟨hf, Summable.of_finite⟩
  refine ⟨eqv.summable_iff.mp hs,?_⟩
  rw [← eqv.tsum_eq (fun z => ‖f₀ z‖)]
  change (∑' z, f z) ≤ _
  rw [hs.tsum_sigma' hf, tsum_fintype]
  refine (Finset.sum_le_sum (fun o _ => (h o).2)).trans ?_
  rw [← Finset.mul_sum]
  calc
    _ ≤ (B * L^(m+1) * a^k) * (2 : ℝ)^((m+1)+k) :=
      mul_le_mul_of_nonneg_left (sourceAllocationFactor_sum_le (m+1) k) (by positivity)
    _ = B*(2*L)^(m+1)*(2*a)^k := by rw [pow_add (2 : ℝ) (m+1) k]; simp only [mul_pow]; ring

private theorem vacuumConnectedOrders_norm_le
    {I : ℕ → Type*} {m : ℕ} (owner : (k : ℕ) → I k → Fin (m+1) → Fin (k+1))
    (row : (Σ k, I k) → ℂ)
    {B L a : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (ha : 0 ≤ a) (hasmall : a ≤ 1/4)
    (h : ∀ k o, let c (z : {z : I k // owner k z = o}) := ‖row ⟨k,z.val⟩‖
      Summable c ∧ (∑' z, c z) ≤ B * L^(m+1) * a^k * sourceAllocationFactor o) :
    Summable (fun z => ‖row z‖) ∧ (∑' z, ‖row z‖) ≤ 2*B*(2*L)^(m+1) := by
  let N k := B*(2*L)^(m+1)*(2*a)^k
  have hA : 2*a < 1 := by linarith
  have hN : Summable N := (summable_geometric_of_lt_one (by positivity) hA).mul_left _
  have hParts (k : ℕ) :
      Summable (fun z : I k => ‖row ⟨k,z⟩‖) ∧ (∑' z : I k, ‖row ⟨k,z⟩‖) ≤ N k :=
    vacuumAllocatedOrder_norm_le (owner k) (fun z => row ⟨k,z⟩) hB hL ha (h k)
  have hk := hN.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun k => (hParts k).2)
  have hs : Summable (fun z => ‖row z‖) :=
    (summable_sigma_of_nonneg (fun z => norm_nonneg _)).2 ⟨fun k => (hParts k).1,hk⟩
  refine ⟨hs,?_⟩
  rw [hs.tsum_sigma' (fun k => (hParts k).1)]
  refine (hk.tsum_le_tsum (fun k => (hParts k).2) hN).trans ?_
  change (∑' k, (B*(2*L)^(m+1))*(2*a)^k) ≤ _
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hA]
  have hden : (1 - 2*a)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - 2*a)]
    linarith
  exact (mul_le_mul_of_nonneg_left hden (by positivity)).trans_eq (by ring)

/-- The genuine source factorial controls all labelled allocations and
all connected orders on the named rows. A branching ratio at most
one quarter gives the source-order envelope for analytic summation.
The fibre estimate includes the unary order and any spatial factor in
`B`. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_jointMajorant_of_allocatedOrderBounds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    {B L a : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (ha : 0 ≤ a) (hasmall : a ≤ 1/4) :
    let I (k : ℕ) := PhysicalVacuumFirstChangeIndex D hT e k
    let row (z : Σ k, I k) := physicalVacuumFirstChangeRow D β ξ hT G cut S O r e z.2
    (∀ k (o : Fin (m+1) → Fin (k+1)),
      let F := {z : I k // z.owner = o}
      let c (z : F) := ‖row ⟨k,z.val⟩‖
      Summable c ∧ (∑' z, c z) ≤ B * L^(m+1) * a^k * sourceAllocationFactor o) →
    Summable (fun z => ‖row z‖) ∧ (∑' z, ‖row z‖) ≤ 2*B*(2*L)^(m+1) := by
  intro I row h
  exact vacuumConnectedOrders_norm_le
    (fun _ z => z.owner) row hB hL ha hasmall h

end TiltedIsing.Impl.RG.Packet3

