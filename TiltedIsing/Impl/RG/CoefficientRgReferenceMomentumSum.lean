-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickContractedSupport
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import Mathlib.Tactic

/-! # Signed symbol sums with absolute control of the pinned rows -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A joint absolutely summable family of ordered pinned rows can be
summed before or after the full symbol test. This tests the actual
signed sum of kernels, including all derivative labels. -/
theorem JetKernel.symbol_tsum_of_pinnedSummable
    {I : Type*} {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p)
    {n : ℕ} (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (h : ∀ m : Fin (n + 1) → JetMultiIndex,
      Summable (fun ix : I × RGAnchoredPositionTuple n =>
        ‖(K ix.1).value (n + 1) (fun j => (α j, m j)) ix.2.val‖)) :
    (JetKernel.tsum K).symbol n α q = ∑' i, (K i).symbol n α q := by
  let a (m : Fin (n + 1) → JetMultiIndex) (j : Fin (n + 1)) : JetLeg := (α j, m j)
  let W (m : Fin (n + 1) → JetMultiIndex) (ix : I × RGAnchoredPositionTuple n) :=
    (K ix.1).value (n + 1) (a m) ix.2.val *
      (jetSymbolPhase α q ix.2.val * jetWordMultiplier α m q)
  have hW (m : Fin (n + 1) → JetMultiIndex) : Summable (W m) := by
    apply Summable.of_norm
    have hφ (x : RGAnchoredPositionTuple n) : ‖jetSymbolPhase α q x.val‖ = 1 := by
      simp [jetSymbolPhase, Complex.norm_exp]
    simpa only [W, a, norm_mul, hφ, one_mul] using
      (h m).mul_right ‖jetWordMultiplier α m q‖
  have hswap (m : Fin (n + 1) → JetMultiIndex) :
      (∑' x : RGAnchoredPositionTuple n, ∑' i, W m (i, x)) =
        ∑' i, ∑' x : RGAnchoredPositionTuple n, W m (i, x) := by
    let E := Equiv.prodComm (RGAnchoredPositionTuple n) I
    calc
      _ = ∑' xi : RGAnchoredPositionTuple n × I, W m (E xi) :=
        ((hW m).comp_injective E.injective).tsum_prod.symm
      _ = ∑' ix, W m ix := E.tsum_eq _
      _ = _ := (hW m).tsum_prod
  have hsym (i : I) : (K i).symbol n α q = ∑ m, ∑' x, W m (i, x) := by
    simp only [JetKernel.symbol, W, a, jetSymbolPhase, ← mul_assoc, tsum_mul_right]
  calc
    _ = ∑ m, ∑' x : RGAnchoredPositionTuple n, ∑' i, W m (i, x) := by
      simp only [JetKernel.symbol, JetKernel.tsum, W, a, jetSymbolPhase, ← mul_assoc, tsum_mul_right]
    _ = ∑ m, ∑' i, ∑' x : RGAnchoredPositionTuple n, W m (i, x) :=
      Finset.sum_congr rfl fun m _ => hswap m
    _ = _ := by
      simp only [hsym, Summable.tsum_finsetSum (fun m _ => (hW m).prod)]

/-- Exact momentum support passes to the signed sum under joint
absolute summability of the pinned rows. No bound on the norm of an
individual unprojected representative enters the conclusion. -/
theorem JetKernel.ExactMomentumSupport.tsum_of_pinnedSummable
    {I : Type*} {p : Fin 2 → ℝ × ℝ} {R : ℝ} (K : I → JetKernel p)
    (hK : ∀ i, (K i).ExactMomentumSupport R)
    (h : ∀ n (a : Fin (n + 1) → JetLeg),
      Summable (fun ix : I × RGAnchoredPositionTuple n =>
        ‖(K ix.1).value (n + 1) a ix.2.val‖)) :
    (JetKernel.tsum K).ExactMomentumSupport R := by
  intro n α q hq hne
  by_contra ht
  apply hne
  rw [JetKernel.symbol_tsum_of_pinnedSummable K α q (fun _ => h n _)]
  have hz (i : I) : (K i).symbol n α q = 0 := by
    by_contra hn
    exact ht (hK i n α q hq hn)
  simp only [hz, tsum_zero]

end TiltedIsing.Impl.RG
