-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedAnchorMass
import TiltedIsing.Impl.RG.DiracParityWickGraphs
import Mathlib.Tactic

/-! # Absolute anchor mass of the signed mixed branch at fixed valences -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The absolute anchor mass of the signed replica row is bounded by
a constant depending on the fixed packet profiles and fast and retained
incidences, uniformly over all offsets. The finite matching sum here
is inside a fixed valence sector. -/
theorem printedPreparedReplicaAnchor_mass_le
    {I : Type} [Fintype I] [LinearOrder I] {j m n : ℕ}
    (black white : Fin m → I) (retained : Fin (n + 1) → I)
    (fastOffset : Fin m → Fin m → Position) (slowOffset : Fin (n + 1) → Position)
    (fast : Fin m → Fin m → Packet j) (slow : Fin (n + 1) → Packet j)
    (A : (I → Position) → ℂ) {B : ℝ} (hB : ∀ x, ‖A x‖ ≤ B) :
    let M (x : I → Position) := Matrix.of fun i k =>
      packetAt (fast i k) (fastOffset i k + x (black i) - x (white k))
    let C (x : I → Position) := A x * gaussianReplicaConnectedMoment black white (M x) *
      ∏ i, packetAt (slow i) (slowOffset i + x (retained i))
    let P (σ : Equiv.Perm (Fin m)) : Fin m ⊕ Fin (n + 1) → Packet j :=
      Sum.elim (fun i => fast (σ i) i) slow
    Summable (fun x => ‖C x‖) ∧
      (∑' x, ‖C x‖) ≤ B * ∑ σ : Equiv.Perm (Fin m),
        ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ *
          ∑' u : (Fin m ⊕ Fin (n + 1)) → Position, ∏ i, ‖packetAt (P σ i) (u i)‖ := by
  classical
  intro M C P
  let p (σ : Equiv.Perm (Fin m)) := printedPreparedWickAnchorPackets black white σ retained
    (fun i => fastOffset (σ i) i) slowOffset (fun i => fast (σ i) i) slow
  let R (σ : Equiv.Perm (Fin m)) (x : I → Position) :=
    if (diracWickContractionGraph black white σ).reachableSetoid = ⊤ then
      (A x * ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, (p σ i).value x
    else 0
  let K (σ : Equiv.Perm (Fin m)) := ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ *
    ∑' u : (Fin m ⊕ Fin (n + 1)) → Position, ∏ i, ‖packetAt (P σ i) (u i)‖
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB (fun _ => 0))
  have hR (σ : Equiv.Perm (Fin m)) : Summable (fun x => ‖R σ x‖) ∧
      (∑' x, ‖R σ x‖) ≤ B * K σ := by
    by_cases h : (diracWickContractionGraph black white σ).reachableSetoid = ⊤
    · have he (x : I → Position) :
          ‖A x * ((Equiv.Perm.sign σ : ℤ) : ℂ)‖ ≤ B * ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
      simpa only [R, ite_eq_left h, K, ← mul_assoc] using
        printedPreparedWickAnchorProduct_mass_le black white σ retained h
          (fun i => fastOffset (σ i) i) slowOffset (fun i => fast (σ i) i) slow _ he
    · simp only [R, ite_eq_right h, norm_zero, summable_zero, tsum_zero, true_and]
      exact mul_nonneg hB₀ (mul_nonneg (norm_nonneg _)
        (tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hC (x : I → Position) : C x = ∑ σ, R σ x := by
    unfold C
    rw [diracReplicaConnectedMoment_wick_graph_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : (diracWickContractionGraph black white σ).reachableSetoid = ⊤
    · simp only [R, ite_eq_left h, Fintype.prod_sum_type, p, printedPreparedWickAnchorPackets,
        PrintedBranchAnchorPacket.value, Option.map_some, Option.getD_some, Option.map_none,
        Option.getD_none, sub_zero, gaussianMomentCoefficient, M, Matrix.of_apply]
      ac_rfl
    · simp [R, h]
  have hsum : Summable (fun x => ∑ σ, ‖R σ x‖) :=
    summable_sum fun σ _ => (hR σ).1
  have hle (x : I → Position) : ‖C x‖ ≤ ∑ σ, ‖R σ x‖ := by
    rw [hC]
    exact norm_sum_le _ _
  have hs := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' x, ∑ σ, ‖R σ x‖ := hs.tsum_le_tsum hle hsum
    _ = ∑ σ, ∑' x, ‖R σ x‖ := Summable.tsum_finsetSum (fun σ _ => (hR σ).1)
    _ ≤ ∑ σ, B * K σ := Finset.sum_le_sum fun σ _ => (hR σ).2
    _ = _ := (Finset.mul_sum _ _ _).symm

end TiltedIsing.Impl.Reference.GMT17Printed
