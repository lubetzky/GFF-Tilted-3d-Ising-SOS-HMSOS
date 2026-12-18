-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeLatticeInputs
public import TiltedIsing.Impl.Height.HeightLatticeMultiplierRegularity
public import TiltedIsing.Impl.Height.HeightTestedParseval
public import TiltedIsing.Impl.Height.HeightEdgeSpectralDensity
import Mathlib.Tactic

/-!
# The lattice side of the tested identity (L1--L3, B2, B3)

For the edge spectral density `Fs` of a law `ν` and the native trajectory `T` of a selected member
(`Packet8NativeSelectedMemberAt ν T`) with the lattice inputs L1--L3
(`NativeLatticeInputs.lean`), the pairing `∫ ψ Fs_{it}` of a test `ψ ∈ C_c^∞(B_r)`,
`r ≤ π`, is the pairing of the lattice ultraviolet multiplier plus the series of the pairings of the
lattice shell multipliers (`packet8_latticeSide_tested`): Parseval on the torus (B2), the
identification of the lattice coefficients with `T.responsePair` (`hF.fourier`,
`second_cumulant`), the shell expansion (L1) and the tested lattice expansion (B3).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

noncomputable section

local notation "Plane" => HeightTestPlane

/-- **The lattice side of the tested identity.** -/
theorem packet8_latticeSide_tested
    {ν : StationaryErgodicLozengeLaw} {Fs : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hF : EdgeSpectralDensity ν Fs)
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    {T : Packet8NativeTrajectoryAt hb hx w d} (Mem : Packet8NativeSelectedMemberAt ν T)
    (hL1 : T.ShellSeries) (hL2 : T.ShellPointwise) (hL3 : T.UVPointwise)
    {r : ℝ} (hr : r ≤ Real.pi) (i t : Fin 3) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball (0 : Plane) r) :
    Summable (fun j => ‖∫ p : Plane, (ψ p : ℂ) *
        latticeMultiplier (fun z : ℤ × ℤ => T.shellPair j ![(z, i), (0, t)]) p‖) ∧
    ∫ p : Plane, (ψ p : ℂ) * Fs i t (momentumTorusPoint p) =
      (∫ p : Plane, (ψ p : ℂ) *
        latticeMultiplier (fun z : ℤ × ℤ => T.uvPair ![(z, i), (0, t)]) p) +
      ∑' j, (∫ p : Plane, (ψ p : ℂ) *
        latticeMultiplier (fun z : ℤ × ℤ => T.shellPair j ![(z, i), (0, t)]) p) := by
  obtain ⟨B, hB, hell⟩ := hL2.uniform
  have hq0 : 0 ≤ coefficientRgSourceRatio := coefficientRgSourceRatio_pos.le
  have hq1 : coefficientRgSourceRatio < 1 := coefficientRgSourceRatio_lt_one
  have hA : Summable fun j : ℕ => B * coefficientRgSourceRatio ^ j :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left B
  set uv : ℤ × ℤ → ℂ := fun z => T.uvPair ![(z, i), (0, t)] with huv
  set ell : ℕ → ℤ × ℤ → ℂ := fun j z => T.shellPair j ![(z, i), (0, t)] with hell'
  have hκ : ∀ z : ℤ × ℤ, torusLatticeCoeff (Fs i t) z = uv z + ∑' j, ell j z := by
    intro z
    have h1 := hF.fourier (z, i) (0, t)
    have h2 := Mem.second_cumulant ![(z, i), (0, t)]
    have h3 := hL1 ![(z, i), (0, t)]
    have h4 : torusLatticeCoeff (Fs i t) z =
        ((coefficientRgEdgeCumulant ν 2 ![(z, i), (0, t)] : ℝ) : ℂ) := by
      rw [h1]
      simp [torusLatticeCoeff]
    rw [h4, h2, h3]
  have hψc : Continuous ψ := hψ.continuous
  have hψ0 : ∀ p : Plane, Real.pi ≤ ‖p‖ → ψ p = 0 := fun p hp =>
    image_eq_zero_of_notMem_tsupport (fun h => by
      have := hs h
      rw [mem_ball_zero_iff] at this
      linarith)
  have hB2 := hasSum_torusLatticeCoeff_mul_transform (hF.memLp i t) hψc hψ0
  have hsq : ∫ p in heightSpectralSquare, (ψ p : ℂ) * Fs i t (momentumTorusPoint p) =
      ∫ p : Plane, (ψ p : ℂ) * Fs i t (momentumTorusPoint p) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
    have : ψ p = 0 := by
      refine image_eq_zero_of_notMem_tsupport (fun h => hp ?_)
      have h' := hs h
      rw [mem_ball_zero_iff] at h'
      intro k
      exact (PiLp.norm_apply_le p k).trans (h'.le.trans hr)
    simp [this]
  have hB3 := tested_lattice_expansion hψ hc (fun z => torusLatticeCoeff (Fs i t) z) uv ell
    (fun j => B * coefficientRgSourceRatio ^ j) hκ hA (fun j z => hell j _)
    (hL3.summable i t).1 (fun j => hL2.summable j i t)
  refine ⟨hB3.1, ?_⟩
  rw [← hsq]
  exact hB2.unique hB3.2

end

end TiltedIsing.Impl.RG.Weak51

