-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AbsorbedAnnularMarks
public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.GMT20UVFourierMesh

/-! # Kinetic readouts and subtraction at a fixed absorbed stop

The proof of Proposition 5.50 [`thm:sharp-source-flow`] compares finite torus prefixes with the ratios of the
lifted plane action. The signed four-mode mesh readout and the lifted
first moment determine the same plane ratio under the moment bounds.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Marking one absorbed line by the difference of two scalar ratios
leaves the same shell support. Both signed denominators are retained. -/
theorem packet7C3_absorbedShell_sub_of_nonzero
    (P : GMT20Parameters) (c : ℝ) (j : ℕ) (q : ℝ × ℝ) (z z' : ℂ)
    (hz : 1 + z * (P.irCutoff c j q : ℂ) ≠ 0)
    (hz' : 1 + z' * (P.irCutoff c j q : ℂ) ≠ 0) :
    P.absorbedShell c j z q - P.absorbedShell c j z' q =
      (P.irShell c j q : ℂ) * (1 - (P.irCutoff c j q : ℂ)) * (z - z') /
        ((1 + z * (P.irCutoff c j q : ℂ)) * (1 + z' * (P.irCutoff c j q : ℂ))) := by
  unfold absorbedShell
  rw [div_sub_div _ _ hz hz']
  congr 1
  ring

/-- At a fixed stop depth the native mesh ratio agrees in the plane limit
with the lifted kinetic ratio if their signed quadratic kernels have the
same limiting first moment. Only the native mesh uses the four Fourier
tests. Its error is paid by the uniform second moment. -/
theorem packet7C3KineticRatios_tendsto_of_fourierMoments
    (G : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (μ ν : ℝ → VectorMeasure (ℝ × ℝ) ℂ) (K : ℝ) (v : ℂ)
    (hFourier : ∀ᶠ L in atTop, ∀ n ∈
      ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)),
      twoPointKernel (packet7InitialRadius G) L (packet7C3Ordinary G g j L) n 1 =
        twoPointFourier (μ L) (adaptedMode L n))
    (hMass : ∀ᶠ L in atTop, IsFiniteMeasure (μ L).variation ∧
      Integrable (fun x : ℝ × ℝ => ‖x‖ ^ 2) (μ L).variation ∧
      (∫ x, ‖x‖ ^ 2 ∂(μ L).variation) ≤ K)
    (hNative : Tendsto (fun L => twoPointFourierFirstMomentTwo (μ L)) atTop (𝓝 v))
    (hLift : Tendsto (fun L => twoPointFourierFirstMomentTwo (ν L)) atTop (𝓝 v)) :
    Tendsto (fun L => -twoPointFourierFirstMomentTwo (ν L) / ((packet7C3Parameters G).sqrtDisc : ℂ))
      atTop (𝓝 (packet7C3KineticRatio G g j)) := by
  have hmesh := finiteLocalValues_grad_two_tendsto_of_fourierMoments
    (packet7InitialRadius G) (packet7C3Ordinary G g j) 1 μ K v hFourier hMass hNative
  have hv : ((limitLocalValues (packet7InitialRadius G) (packet7C3Ordinary G g j)).grad 1).2 = v :=
    hmesh.limUnder_eq
  rw [packet7C3KineticRatio, scalarRatio, hv]
  exact hLift.neg.div_const _

/-- A fixed prefix with a volume-uniform sensitivity bound has the same
plane limit when each of the finitely many lifted ratios tends to the
corresponding native ratio. -/
theorem packet7C3_fixedPrefix_tendsto_of_ratioComparison
    {ι : Type*} (stops : Finset ι)
    (readPrefix : ℝ → (ι → ℂ) → ℂ) (native : ι → ℂ)
    (lifted : ℝ → ι → ℂ) (B : ℝ) {P : ℂ}
    (hRatios : ∀ j ∈ stops, Tendsto (fun L => lifted L j) atTop (𝓝 (native j)))
    (hBound : ∀ᶠ L in atTop,
      ‖readPrefix L native - readPrefix L (lifted L)‖ ≤ B * ∑ j ∈ stops, ‖native j - lifted L j‖)
    (hLift : Tendsto (fun L => readPrefix L (lifted L)) atTop (𝓝 P)) :
    Tendsto (fun L => readPrefix L native) atTop (𝓝 P) := by
  have hsmall (j : ι) (hj : j ∈ stops) :
      Tendsto (fun L => ‖native j - lifted L j‖) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => native j) atTop (𝓝 (native j)) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hconst.sub (hRatios j hj)).norm
  have hsum : Tendsto (fun L => B * ∑ j ∈ stops, ‖native j - lifted L j‖) atTop (𝓝 0) := by
    have h := (tendsto_finsetSum stops hsmall).const_mul B
    simpa only [Finset.sum_const_zero, mul_zero] using h
  have hdiff : Tendsto (fun L => readPrefix L native - readPrefix L (lifted L)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hBound hsum)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hLift

/-- Recover the native terminal integral from the full guarded integral at a
fixed stop. The prefix has the lifted plane limit, while the full integral
and UV scalar have their own plane limits. -/
theorem packet7C3_fixedTerminal_tendsto_of_guardedSplit
    (full uv nativePrefix nativeTerminal : ℝ → ℂ) (S U P : ℂ)
    (hfull : Tendsto full atTop (𝓝 S)) (huv : Tendsto uv atTop (𝓝 U))
    (hprefix : Tendsto nativePrefix atTop (𝓝 P))
    (hsplit : ∀ᶠ L in atTop, full L = uv L + nativePrefix L + nativeTerminal L) :
    Tendsto nativeTerminal atTop (𝓝 (S - U - P)) := by
  refine ((hfull.sub huv).sub hprefix).congr' ?_
  filter_upwards [hsplit] with L hL
  rw [hL]
  abel

/-- The terminal plane limit transfers from the lifted prescription using
its fixed-stop decomposition. -/
theorem packet7C3_fixedTerminal_tendsto_of_liftedSplit
    (full uv nativePrefix nativeTerminal : ℝ → ℂ) (S U P T : ℂ)
    (hfull : Tendsto full atTop (𝓝 S)) (huv : Tendsto uv atTop (𝓝 U))
    (hprefix : Tendsto nativePrefix atTop (𝓝 P))
    (hnative : ∀ᶠ L in atTop, full L = uv L + nativePrefix L + nativeTerminal L)
    (hlifted : S = U + P + T) :
    Tendsto nativeTerminal atTop (𝓝 T) := by
  have heq : S - U - P = T := by rw [hlifted]; abel
  rw [← heq]
  exact packet7C3_fixedTerminal_tendsto_of_guardedSplit _ _ _ _ _ _ _ hfull huv hprefix hnative

end TiltedIsing.Impl.Reference
