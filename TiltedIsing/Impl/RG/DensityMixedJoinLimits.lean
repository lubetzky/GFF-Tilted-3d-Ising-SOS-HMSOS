-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMixedTransferExpansion

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Finset TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock
open scoped Topology

/-- At a fixed receiving scale the actual mixed column consists of the
terminal two-label join, the propagated joint seed and the propagated
intermediate joins. The first label evolves with the calibrated trim. -/
theorem nativeReceivingMixed_evolution_scalar_eq_join_sum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Y : ℕ → Alg (irDim (packet7InitialRadius D) L)) (k j : ℕ)
    (X H : Alg (irDim (packet7InitialRadius D) L)) :
    let R := trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y t))
      (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _))
      (fun t => (nativeSourceUnit D g w L t, 0))
    let U := nativeReceivingRemainder D g w L
    let T := nativeReceivingTransfer D g L
    let emit := scalarPart.comp (nativeReceivingMixed D g L j (Y j))
    emit (sourceRemainderEvolution R k j (X, H)) =
      emit (sourceRemainderEvolution U k j X, 0) +
        emit (0, sourceRemainderEvolution T k j H) +
        ∑ t ∈ Ico k j, emit (0, sourceRemainderEvolution T (t+1) j
          ((R t (sourceRemainderEvolution U k t X, 0)).2)) := by
  intro R U T emit
  have hFirst (n : ℕ) :
      (sourceRemainderEvolution R k n (X, H)).1 = sourceRemainderEvolution U k n X := by
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases hn : k ≤ n
      · simp only [sourceRemainderEvolution, ite_eq_left hn, LinearMap.comp_apply]
        rw [show (R n (sourceRemainderEvolution R k n (X, H))).1 =
          U n (sourceRemainderEvolution R k n (X, H)).1 from
          nativeReceivingPairTrim_fst D g w L Y n _, ih]
      · simp [sourceRemainderEvolution, hn]
  have hSecond := nativeReceivingPairTrim_evolution_snd D g w L Y k j X H
  have hPair : sourceRemainderEvolution R k j (X, H) =
      (sourceRemainderEvolution U k j X, 0) + (0, sourceRemainderEvolution T k j H) +
        (LinearMap.inr ℂ _ _)
          (∑ t ∈ Ico k j, sourceRemainderEvolution T (t+1) j
            ((R t (sourceRemainderEvolution U k t X, 0)).2)) := by
    apply Prod.ext
    · change (sourceRemainderEvolution R k j (X, H)).1 =
        sourceRemainderEvolution U k j X + 0 + 0
      simpa only [add_zero] using hFirst j
    · change (sourceRemainderEvolution R k j (X, H)).2 =
        0 + sourceRemainderEvolution T k j H +
          ∑ t ∈ Ico k j, sourceRemainderEvolution T (t+1) j
            ((R t (sourceRemainderEvolution U k t X, 0)).2)
      simpa only [zero_add] using hSecond
  rw [hPair, map_add, map_add, map_sum, map_sum]
  rfl

/-- Pass the actual mixed evolution to the plane when the terminal
join, propagated seed and each intermediate join have their plane
readouts. The intermediate sum is finite at the fixed receiving depth. -/
theorem nativeReceivingMixed_evolution_scalar_tendsto_of_join_limits
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (k j : ℕ)
    (Y : (L : ℝ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X H : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (terminal seed : ℂ) (join : ℕ → ℂ) :
    let R L := trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y L t))
      (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _))
      (fun t => (nativeSourceUnit D g w L t, 0))
    let U L := nativeReceivingRemainder D g w L
    let T L := nativeReceivingTransfer D g L
    let emit L := scalarPart.comp (nativeReceivingMixed D g L j (Y L j))
    (Tendsto (fun L => emit L (sourceRemainderEvolution (U L) k j (X L), 0))
      atTop (𝓝 terminal)) →
    (Tendsto (fun L => emit L (0, sourceRemainderEvolution (T L) k j (H L)))
      atTop (𝓝 seed)) →
    (∀ t ∈ Ico k j, Tendsto (fun L => emit L (0, sourceRemainderEvolution (T L) (t+1) j
      (((R L) t (sourceRemainderEvolution (U L) k t (X L), 0)).2)))
      atTop (𝓝 (join t))) →
    Tendsto (fun L => emit L (sourceRemainderEvolution (R L) k j (X L, H L)))
      atTop (𝓝 (terminal + seed + ∑ t ∈ Ico k j, join t)) := by
  intro R U T emit hTerminal hSeed hJoin
  exact ((hTerminal.add hSeed).add (tendsto_finsetSum (Ico k j) hJoin)).congr
    fun L => (nativeReceivingMixed_evolution_scalar_eq_join_sum D g w L (Y L) k j (X L) (H L)).symm

end TiltedIsing.Impl.Reference.Packet7R1
