-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimLinearity
public import TiltedIsing.Impl.RG.JetKernelTrimLocal
import Mathlib.Tactic

/-! # Additivity of trimming on finite-norm kernels

Absolute convergence of the
Taylor input sums, rather than a formal linearity assumption on tsum,
justifies the decomposition used by the scale induction.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The actual masked quartic telescope summand is absolutely summable. -/
theorem JetKernel.FiniteAt.quartic_taylor_input_summable {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 4 → JetLeg) (j : Fin 3) (e : Fin 2) (x : Fin 4 → ℤ × ℤ) :
    Summable (fun z : RGAnchoredPositionTuple 3 =>
      if jetQuarticTelescopeSupport j x z then
        K.value 4 a z.val * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
          jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0) := by
  have he : (JetMultiIndex.unit e).order = 1 := by
    fin_cases e <;> simp [JetMultiIndex.unit, JetMultiIndex.order]
  have hh := hK.taylor_input_summable hκ hρ hs D k hd 2 a j.succ
    (JetMultiIndex.unit e) 1 (x j.succ)
  simp only [he, mul_one] at hh
  apply hh.norm.of_norm_bounded
  intro z
  split_ifs <;> simp only [norm_zero, le_refl, norm_nonneg]

/-- Addition passes through the full quartic telescope formula. -/
theorem JetKernel.quarticTrimCoefficient_add_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
    (K.add L).quarticTrimCoefficient D k a x =
      K.quarticTrimCoefficient D k a x + L.quarticTrimCoefficient D k a x := by
  unfold quarticTrimCoefficient
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs
  · have hval (z : RGAnchoredPositionTuple 3) :
        (if jetQuarticTelescopeSupport j x z then
          (K.add L).value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val *
            jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0) =
        (if jetQuarticTelescopeSupport j x z then
          K.value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val *
            jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0) +
        (if jetQuarticTelescopeSupport j x z then
          L.value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val *
            jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0) := by
      split_ifs <;> simp [JetKernel.add, add_mul]
    simp_rw [hval]
    exact (hK.quartic_taylor_input_summable hκ hρ hs D k hd _ j e x).tsum_add
      (hL.quartic_taylor_input_summable hκ hρ hs D k hd _ j e x)
  · exact (add_zero _).symm

/-- Restoring the full character and exterior projection commutes
with addition of ordered relative coefficient families. -/
theorem JetKernel.ofRelative_add (p : Fin 2 → ℝ × ℝ)
    (f g : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ) :
    JetKernel.ofRelative p (fun n a x => f n a x + g n a x) =
      (JetKernel.ofRelative p f).add (JetKernel.ofRelative p g) := by
  apply JetKernel.ext_value
  funext n a x
  change jetAntisymmetrize (jetRestoreRelative p (fun n a x => f n a x + g n a x)) n a x =
    jetAntisymmetrize (jetRestoreRelative p f) n a x +
      jetAntisymmetrize (jetRestoreRelative p g) n a x
  have hh (b : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :
      jetRestoreRelative p (fun n a x => f n a x + g n a x) n b y =
        jetRestoreRelative p f n b y + jetRestoreRelative p g n b y := by
    cases n with
    | zero => simp [jetRestoreRelative]
    | succ n => simp only [jetRestoreRelative]; split_ifs <;> ring
  simp only [jetAntisymmetrize, hh, mul_add, Finset.sum_add_distrib]

/-- The complete sampled trimming map is additive on the actual
finite-norm carrier. No linearity property of R is supplied as a premise. -/
theorem JetKernel.trim_add_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k) :
    (K.add L).trim D k = (K.trim D k).add (L.trim D k) := by
  have hh : (K.add L).trimRelativeCoefficients D k =
      fun n a x => K.trimRelativeCoefficients D k n a x +
        L.trimRelativeCoefficients D k n a x := by
    funext n a x
    rcases n with _ | _ | _ | _ | n <;> simp only [trimRelativeCoefficients]
    all_goals try simp only [add_zero]
    all_goals split_ifs
    · exact quadraticTrimCoefficient_add_of_finiteAt hK hL hκ hρ hs D k hd a _
    · simp
    · exact quarticTrimCoefficient_add_of_finiteAt hK hL hκ hρ hs D k hd a _
    · simp
  unfold JetKernel.trim
  rw [hh, JetKernel.ofRelative_add, JetKernel.retainIrrelevant_add]
  apply JetKernel.ext_value
  funext n a x
  change (_ + _) + (_ + _) = (_ + _) + (_ + _)
  ring

end TiltedIsing.Impl.RG
