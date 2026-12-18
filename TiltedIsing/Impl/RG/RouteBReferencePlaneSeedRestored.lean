-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactCarry
public import TiltedIsing.Impl.RG.RouteBReferenceMatchedDiagonal
public import TiltedIsing.Impl.RG.RouteBReferencePinnedEveryTop
public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
import all TiltedIsing.Impl.RG.RouteBReferenceSharedSeed
import TiltedIsing.Impl.RG.RouteBSelectedBoundedSourceSeedIdentity
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits

/-! # Restored UV orders on the L4 initial table -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The literal initial table used by L4 carries the restored seed contract
at its transported cutoff, with the pinned UV family as its order limits. -/
theorem packet9RouteB_planeSeed_restoredSeed_of_pinnedViaUV
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤) :
    RestoredSeed D g (packet9ChiralityTransport D c)
      (packet9RouteBReferencePlaneSeed D g c V hfin) := by
  classical
  obtain ⟨_, k, _, top, hTop⟩ := packet7C3_selectedTopCarrier D
  refine ⟨k, top, hTop, ?_⟩
  intro f m he hf _ β col o
  have hf₂ : 2 ≤ f := by obtain ⟨n, hn⟩ := he; omega
  by_cases hj : ∀ l, (β l).2 = JetMultiIndex.zero
  · let α : Fin f → Bool × Bool := Prod.fst ∘ β
    let s := packet7InitialRadius D / 2
    let P := packet7C3Parameters D
    let w (χ : Fin m → Bool) : ℂ := ∏ l, packet9ChiralityTransport D c (col l) (χ l) /
      ((s : ℂ) * P.sqrtDisc * packet9InitialDensity D g (if χ l then 1 else -1))
    let B (χ : Fin m → Bool) (r : ℕ) := ((g : ℂ) / P.discriminant)^r • V f m hf₂ χ α r
    let A (r : ℕ) := ∑ χ, ((m.factorial : ℂ) * w χ) • B χ r
    have hB (χ : Fin m → Bool) : (∑' r, (B χ r).variation univ) ≠ ⊤ := hfin f m hf₂ χ α
    refine ⟨A, ?_, ?_⟩
    · calc
        (∑' r, (A r).variation univ) ≤
            ∑' r, ∑ χ, ‖(m.factorial : ℂ) * w χ‖ₑ * (B χ r).variation univ := by
          apply ENNReal.tsum_le_tsum
          intro r
          simpa only [A, Measure.finsetSum_apply, VectorMeasure.variation_smul, Measure.smul_apply,
            NNReal.smul_def, ENNReal.smul_def, smul_eq_mul, enorm_eq_nnnorm]
            using VectorMeasure.variation_finsetSum_le Finset.univ
              (fun χ => ((m.factorial : ℂ) * w χ) • B χ r) univ
        _ < ⊤ := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact ENNReal.sum_lt_top.mpr fun χ _ => by
            rw [ENNReal.tsum_mul_left]
            exact ENNReal.mul_lt_top enorm_lt_top (lt_top_iff_ne_top.mpr (hB χ))
    · intro E _
      have hRead (r : ℕ) : A r E =
          ∑ χ, (((m.factorial : ℂ) * ((g : ℂ) / P.discriminant)^r) * w χ) *
            V f m hf₂ χ α r E := by
        simp only [A, B, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hUV (r : ℕ) : ViaUV D 0
          (seedOrder D g (packet9ChiralityTransport D c) top β col o r E) (A r E) := by
        let term (χ : Fin m → Bool) (L : ℝ) (hL : 0 < L) (M : ℕ) :=
          let hT := mul_pos (packet7C3PositionScale_pos D) hL
          letI : Fact (0 < s * L) := ⟨hT⟩
          nativeUVC3TopCoefficient (s*L) s hT (packet7C3PositionScale_pos D) top 0 M r χ α o E
        let fac := (m.factorial : ℂ) * ((g : ℂ) / P.discriminant)^r
        have h := routeB_viaUV_weightedFinsetSum D Finset.univ term
          (fun χ => V f m hf₂ χ α r E) (fun χ => fac * w χ)
          (fun χ _ => (hV.everyTop f m hf₂ χ α r).2 top E)
        have hFn : (fun L hL M => ∑ χ, (fac * w χ) * term χ L hL M) =
            seedOrder D g (packet9ChiralityTransport D c) top β col o r E := by
          funext L hL M
          rw [seedOrder, ite_eq_left hj]
          change (∑ χ, (fac * w χ) * term χ L hL M) = fac * ∑ χ, w χ * term χ L hL M
          simp only [Finset.mul_sum, mul_assoc]
        rwa [hFn, ← hRead r] at h
      obtain ⟨a, ha, hLimit⟩ :=
        routeB_planeSeed_hasSum_and_viaUV_of_pinnedOrders D g c V hfin top hf₂ he β col hj E
          (fun χ r => (hV.everyTop f m hf₂ χ (fun l => (β l).1) r).2 top E)
      exact ⟨hUV, ha.congr_fun fun r => tendsto_nhds_unique (hUV r).2 (hLimit r).2⟩
  · refine ⟨fun _ => 0, by simp, ?_⟩
    intro E _
    rw [packet9RouteBReferencePlaneSeed_apply D g c V hfin hf₂ he, ite_eq_right hj, zero_apply]
    refine ⟨?_, hasSum_zero⟩
    intro r
    have hZero : (fun L : ℝ => if hL : 0 < L then
        seedOrder D g (packet9ChiralityTransport D c) top β col o r E L hL
        else fun _ => 0) = fun _ _ => 0 := by
      funext L M
      by_cases hL : 0 < L <;> simp [hL, seedOrder, hj]
    unfold ViaUV
    rw [hZero]
    simp only [Filter.Tendsto.limUnder_eq tendsto_const_nhds]
    exact ⟨fun _ _ => tendsto_const_nhds, tendsto_const_nhds⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
