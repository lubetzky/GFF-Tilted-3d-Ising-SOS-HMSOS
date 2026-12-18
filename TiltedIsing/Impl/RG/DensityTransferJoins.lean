-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferMixedColumns
import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open Finset Filter GMT20Parameters TwoBlock
open scoped Topology

private theorem mixedEvolution_scalar_eq_join_sum
    {I E : Type*} [AddCommGroup E] [Module ℂ E]
    (R : ℕ → (I → E × E) →ₗ[ℂ] (I → E × E))
    (T : ℕ → E →ₗ[ℂ] E) (G : ℕ → E → E)
    (n : I) (emit : E × E →ₗ[ℂ] ℂ)
    (hStep : ∀ t (h : I → E), R t (fun m => (0, h m)) = fun m => (0, T t (h m)))
    (hSnd : ∀ t x, (R t x n).2 = T t (x n).2 + G t (x n).1)
    (X H : I → E) (k j : ℕ) :
    let row t := sourceRemainderEvolution R k t (fun m => (X m, 0))
    emit (sourceRemainderEvolution R k j (fun m => (X m, H m)) n) =
      emit ((row j n).1, 0) + emit (0, sourceRemainderEvolution T k j (H n)) +
        ∑ t ∈ Ico k j, emit (0, sourceRemainderEvolution T (t+1) j (G t (row t n).1)) := by
  intro row
  have hJoint (b t : ℕ) (h : I → E) :
      sourceRemainderEvolution R b t (fun m => (0, h m)) =
        fun m => (0, sourceRemainderEvolution T b t (h m)) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      by_cases ht : b ≤ t
      · simp only [sourceRemainderEvolution, ite_eq_left ht, LinearMap.comp_apply, ih, hStep]
      · simp [sourceRemainderEvolution, ht]
  have hSecond (t : ℕ) : (row t n).2 =
      ∑ a ∈ Ico k t, sourceRemainderEvolution T (a+1) t (G a (row a n).1) := by
    induction t with
    | zero => simp [row, sourceRemainderEvolution]
    | succ t ih =>
      by_cases ht : k ≤ t
      · have hRowStep : row (t+1) = R t (row t) := by
          simp only [row, sourceRemainderEvolution, ite_eq_left ht, LinearMap.comp_apply]
        rw [hRowStep, hSnd, ih, map_sum, sum_Ico_succ_top ht, sourceRemainderEvolution_self,
          LinearMap.id_apply]
        apply congrArg₂ (· + ·) _ rfl
        apply sum_congr rfl
        intro a ha
        have ha' : a+1 ≤ t := (mem_Ico.mp ha).2
        simp only [sourceRemainderEvolution, ite_eq_left ha', LinearMap.comp_apply]
      · have hEmpty : Ico k (t+1) = ∅ := Ico_eq_empty_of_le (by omega)
        simp [row, sourceRemainderEvolution, ht, hEmpty]
  have hSplit : (fun m => (X m, H m)) =
      (fun m => (X m, 0)) + (fun m => (0, H m)) := by
    funext m
    simp
  rw [hSplit, map_add, hJoint]
  change emit (row j n + (0, sourceRemainderEvolution T k j (H n))) = _
  have hRow : row j n = ((row j n).1, 0) +
      (LinearMap.inr ℂ E E)
        (∑ a ∈ Ico k j, sourceRemainderEvolution T (a+1) j (G a (row a n).1)) := by
    apply Prod.ext
    · change (row j n).1 = (row j n).1 + 0
      exact (add_zero _).symm
    · change (row j n).2 = 0 + ∑ a ∈ Ico k j, sourceRemainderEvolution T (a+1) j (G a (row a n).1)
      simpa only [zero_add] using hSecond j
  conv_lhs => rw [hRow]
  simp only [map_add, map_sum, LinearMap.inr_apply]
  rw [add_right_comm]

/-- At the sampled transfer, the signed mixed scalar splits into the
terminal join, the incoming joint input, and one term for each earlier
join. The propagated first label is trimmed by the zero-transfer probe
even when the receiving transfer is nonzero. -/
theorem nativeReceivingMixed_transferEvolution_scalar_eq_join_sum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Y : (ℤ × ℤ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X H : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L))
    (k j : ℕ) (n : ℤ × ℤ) :
    let E := Alg (irDim (packet7InitialRadius D) L)
    let pair (t : ℕ) := LinearMap.pi fun m =>
      (nativeReceivingPairStep D g L t (Y m t)).comp (LinearMap.proj m)
    let read (t : ℕ) := ((nativeOutgoingProbe D g w L t).comp
      (LinearMap.fst ℂ E E)).comp (LinearMap.proj (0 : ℤ × ℤ))
    let unit (t : ℕ) (m : ℤ × ℤ) := (nativeSourceUnitAtTransfer D g w L t m, (0 : E))
    let R := trimSourceTransfer pair read unit
    let first (t : ℕ) (m : ℤ × ℤ) :=
      (sourceRemainderEvolution R k t (fun l => (X l, 0)) m).1
    let T := nativeReceivingTransfer D g L
    let emit := scalarPart.comp (nativeReceivingMixed D g L j (Y n j))
    let join t := (nativeReceivingPairStep D g L t (Y n t) (first t n, 0)).2
    emit (sourceRemainderEvolution R k j (fun l => (X l, H l)) n) =
      emit (first j n, 0) + emit (0, sourceRemainderEvolution T k j (H n)) +
        ∑ t ∈ Ico k j, emit (0, sourceRemainderEvolution T (t+1) j (join t)) := by
  intro E pair read unit R first T emit join
  refine mixedEvolution_scalar_eq_join_sum R T
    (fun t z => (nativeReceivingPairStep D g L t (Y n t) (z, 0)).2) n emit ?_ ?_ X H k j
  · intro t h
    have hPair : pair t (fun m => (0, h m)) = fun m => (0, T t (h m)) := by
      funext m
      exact nativeReceivingPairStep_joint D g L t (Y m t) (h m)
    have hRead : read (t+1) (pair t (fun m => (0, h m))) = 0 := by
      rw [hPair]
      exact map_zero (nativeOutgoingProbe D g w L (t+1))
    simp only [R, trimSourceTransfer, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, hRead, zero_smul, sub_zero]
    exact hPair
  · intro t x
    have hTrim : (R t x n).2 = (pair t x n).2 := by
      simp only [R, trimSourceTransfer, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smulRight_apply, Pi.sub_apply, Pi.smul_apply, Prod.snd_sub,
        unit]
      change (pair t x n).2 - read (t+1) (pair t x) • (0 : E) = (pair t x n).2
      rw [smul_zero, sub_zero]
    rw [hTrim]
    change (nativeReceivingPairStep D g L t (Y n t) (x n)).2 =
      T t (x n).2 + (nativeReceivingPairStep D g L t (Y n t) ((x n).1, 0)).2
    have hSplit : x n = ((x n).1, 0) + (0, (x n).2) := by simp
    conv_lhs => rw [hSplit, map_add, nativeReceivingPairStep_joint]
    rw [Prod.snd_add, add_comm]

/-- Limits of the signed join readouts give a plane limit at the same
moving transfer. The two pre-join components retain their physical seed
and the entire zero-transfer subtraction history. -/
theorem nativeReceivingMixed_transferEvolution_tendsto_of_join_limits
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (k j : ℕ)
    (n : ℝ → ℤ × ℤ)
    (Y : (L : ℝ) → (ℤ × ℤ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X H : (L : ℝ) → (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L))
    (terminal seed : ℂ) (joinLimit : ℕ → ℂ) :
    let E L := Alg (irDim (packet7InitialRadius D) L)
    let pair (L : ℝ) (t : ℕ) := LinearMap.pi fun m =>
      (nativeReceivingPairStep D g L t (Y L m t)).comp (LinearMap.proj m)
    let read (L : ℝ) (t : ℕ) := ((nativeOutgoingProbe D g w L t).comp
      (LinearMap.fst ℂ (E L) (E L))).comp (LinearMap.proj (0 : ℤ × ℤ))
    let unit (L : ℝ) (t : ℕ) (m : ℤ × ℤ) := (nativeSourceUnitAtTransfer D g w L t m, (0 : E L))
    let R L := trimSourceTransfer (pair L) (read L) (unit L)
    let first L t := (sourceRemainderEvolution (R L) k t (fun m => (X L m, 0)) (n L)).1
    let T L := nativeReceivingTransfer D g L
    let emit L := scalarPart.comp (nativeReceivingMixed D g L j (Y L (n L) j))
    let join L t := (nativeReceivingPairStep D g L t (Y L (n L) t) (first L t, 0)).2
    Tendsto (fun L => emit L (first L j, 0)) atTop (𝓝 terminal) →
    Tendsto (fun L => emit L (0, sourceRemainderEvolution (T L) k j (H L (n L)))) atTop (𝓝 seed) →
    (∀ t ∈ Ico k j, Tendsto
      (fun L => emit L (0, sourceRemainderEvolution (T L) (t+1) j (join L t))) atTop (𝓝 (joinLimit t))) →
    Tendsto (fun L => emit L (sourceRemainderEvolution (R L) k j
      (fun m => (X L m, H L m)) (n L))) atTop (𝓝 (terminal + seed + ∑ t ∈ Ico k j, joinLimit t)) := by
  intro E pair read unit R first T emit join hTerminal hSeed hJoin
  exact ((hTerminal.add hSeed).add (tendsto_finsetSum (Ico k j) hJoin)).congr
    fun L => (nativeReceivingMixed_transferEvolution_scalar_eq_join_sum D g w L
      (Y L) (X L) (H L) k j (n L)).symm

/-- The quarter-rate survives the sum over transfer joins when the joint
part propagates at the faster rate. The scalar estimates all refer to the
same sample of the receiving transfer. -/
theorem nativeReceivingMixed_transferEvolution_eventually_le_of_join_bounds
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {k j : ℕ} (hkj : k ≤ j)
    (n : ℝ → ℤ × ℤ)
    (Y : (L : ℝ) → (ℤ × ℤ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X H : (L : ℝ) → (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L))
    {s A B C : ℝ} (hs : 0 ≤ s) (hsq : s < decay (1 / 4)) (hC : 0 ≤ C) :
    let q := decay (1 / 4)
    let E L := Alg (irDim (packet7InitialRadius D) L)
    let pair (L : ℝ) (t : ℕ) := LinearMap.pi fun m =>
      (nativeReceivingPairStep D g L t (Y L m t)).comp (LinearMap.proj m)
    let read (L : ℝ) (t : ℕ) := ((nativeOutgoingProbe D g w L t).comp
      (LinearMap.fst ℂ (E L) (E L))).comp (LinearMap.proj (0 : ℤ × ℤ))
    let unit (L : ℝ) (t : ℕ) (m : ℤ × ℤ) := (nativeSourceUnitAtTransfer D g w L t m, (0 : E L))
    let R L := trimSourceTransfer (pair L) (read L) (unit L)
    let first L t := (sourceRemainderEvolution (R L) k t (fun m => (X L m, 0)) (n L)).1
    let T L := nativeReceivingTransfer D g L
    let emit L := scalarPart.comp (nativeReceivingMixed D g L j (Y L (n L) j))
    let join L t := (nativeReceivingPairStep D g L t (Y L (n L) t) (first L t, 0)).2
    (∀ᶠ L in atTop, ‖emit L (first L j, 0)‖ ≤ A * q^(j-k)) →
    (∀ᶠ L in atTop, ‖emit L (0, sourceRemainderEvolution (T L) k j (H L (n L)))‖ ≤ B * q^(j-k)) →
    (∀ t ∈ Ico k j, ∀ᶠ L in atTop, ‖emit L
      (0, sourceRemainderEvolution (T L) (t+1) j (join L t))‖ ≤ C * (s^(j-(t+1)) * q^(t-k))) →
    ∀ᶠ L in atTop, ‖emit L (sourceRemainderEvolution (R L) k j
      (fun m => (X L m, H L m)) (n L))‖ ≤ (A + B + C / (q * (1 - s/q))) * q^(j-k) := by
  intro q E pair read unit R first T emit join hTerminal hSeed hJoin
  have hq : 0 < q := decay_pos _
  have hGap : 0 < 1 - s/q := sub_pos.mpr ((div_lt_one hq).mpr hsq)
  have hSum : (∑ t ∈ Ico k j, s^(j-(t+1)) * q^(t-k)) ≤ q^(j-k) / (q * (1-s/q)) := by
    rcases hkj.eq_or_lt with rfl | hlt
    · simpa only [Ico_self, sum_empty, Nat.sub_self, pow_zero] using
        (div_nonneg zero_le_one (mul_nonneg hq.le hGap.le))
    let m := j - (k+1)
    have hm : j-k = m+1 := by omega
    rw [sum_Ico_eq_sum_range, hm, show q^(m+1) / (q * (1-s/q)) =
        q^m / (1-s/q) by rw [pow_succ]; field_simp]
    refine (le_of_eq ?_).trans (geometric_convolution_le hq hs hsq m)
    apply sum_congr rfl
    intro t ht
    have ht' := mem_range.mp ht
    rw [show j-(k+t+1) = m-t by omega, show k+t-k = t by omega]
  filter_upwards [hTerminal, hSeed, (eventually_all_finset (Ico k j)).mpr hJoin] with L hA hB hEach
  rw [nativeReceivingMixed_transferEvolution_scalar_eq_join_sum D g w L (Y L) (X L) (H L) k j (n L)]
  let F t := emit L (0, sourceRemainderEvolution (T L) (t+1) j (join L t))
  change ‖emit L (first L j, 0) + emit L (0, sourceRemainderEvolution (T L) k j (H L (n L))) +
    ∑ t ∈ Ico k j, F t‖ ≤ _
  have hF : ‖∑ t ∈ Ico k j, F t‖ ≤ C * (q^(j-k) / (q * (1-s/q))) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hEach).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hSum hC
  calc
    _ ≤ (‖emit L (first L j, 0)‖ + ‖emit L (0, sourceRemainderEvolution (T L) k j (H L (n L)))‖) +
        ‖∑ t ∈ Ico k j, F t‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (A * q^(j-k) + B * q^(j-k)) + C * (q^(j-k) / (q * (1-s/q))) :=
      add_le_add (add_le_add hA hB) hF
    _ = _ := by ring

end TiltedIsing.Impl.Reference.Packet7R1
