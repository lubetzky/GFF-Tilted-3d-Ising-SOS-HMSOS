-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVSpatialShell
public import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
public import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Uniform Gevrey jets for the real-offset shell symbol -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open TiltedIsing.Impl.RG
open scoped ContDiff Topology

private abbrev Packet8OffsetScale := {scl : ℝ // scl ∈ Set.Icc (1 / 2 : ℝ) 1}

private noncomputable def packet8OffsetDilation (scl : Packet8OffsetScale) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := scl.1 • ContinuousLinearMap.id ℝ (ℝ × ℝ)

private theorem packet8OffsetDilation_apply (scl : Packet8OffsetScale) (p : ℝ × ℝ) :
    packet8OffsetDilation scl p = scl.1 • p := by
  simp [packet8OffsetDilation]

private theorem packet8OffsetDilation_norm (scl : Packet8OffsetScale) :
    ‖packet8OffsetDilation scl‖ ≤ 1 := by
  calc
    ‖packet8OffsetDilation scl‖ = |scl.1| := by
      simp [packet8OffsetDilation, norm_smul]
    _ = scl.1 := abs_of_nonneg (by linarith [scl.2.1])
    _ ≤ 1 := scl.2.2

/-- The unscaled cutoff difference indexed directly by its radial dilation. -/
noncomputable def packet8GaussianPartialShellOffsetCutoff
    (D : AdaptedInfraredCutoffData) (scl : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((packet7C3Parameters D).chi (scl * momentumNorm p) : ℂ) -
    ((packet7C3Parameters D).chi (momentumNorm p) : ℂ)

private noncomputable def packet8ComplexUnitProfile : (ℝ × ℝ) → ℂ :=
  fun p => (GMT17NativeShell.unitProfile p : ℂ)

private theorem packet8GaussianPartialShellOffsetCutoff_eq_profile
    (D : AdaptedInfraredCutoffData) (scl : Packet8OffsetScale) (p : ℝ × ℝ) :
    packet8GaussianPartialShellOffsetCutoff D scl.1 p =
      packet8ComplexUnitProfile (packet8OffsetDilation scl p) -
        packet8ComplexUnitProfile p := by
  have hprof (q : ℝ × ℝ) :
      ((packet7C3Parameters D).chi (momentumNorm q) : ℂ) =
        packet8ComplexUnitProfile q := by
    rw [packet7C3Parameters]
    have hreal := GMT17Native.chartProfile_eq_theta (momentumNorm_nonneg q)
    change ((GMT17Native.chartProfile (momentumNorm q) : ℝ) : ℂ) = _
    exact congrArg (fun x : ℝ => (x : ℂ)) hreal
  have hscale := momentumNorm_scale p scl.1 (lt_of_lt_of_le (by norm_num) scl.2.1)
  have hdil : momentumNorm (packet8OffsetDilation scl p) = scl.1 * momentumNorm p := by
    change momentumNorm (scl.1 • p) = _
    exact hscale
  rw [packet8GaussianPartialShellOffsetCutoff, ← hdil,
    ← hprof (packet8OffsetDilation scl p), ← hprof p]

/-- Uniform coordinate Gevrey-two bounds for every partial radial shell
cutoff with dilation in `[1/2,1]`. -/
theorem packet8GaussianPartialShellOffsetCutoff_uniform_jets
    (D : AdaptedInfraredCutoffData) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (scl : ℝ), 1 / 2 ≤ scl → scl ≤ 1 → ContDiff ℝ ∞
        (packet8GaussianPartialShellOffsetCutoff D scl) ∧
        ∀ p a b, ‖shellMultiPartial
          (packet8GaussianPartialShellOffsetCutoff D scl) (a, b) p‖ ≤
          A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  have hprofile : IsGevreyTwo packet8ComplexUnitProfile :=
    isGevreyTwo_ofReal GMT17Native.unitProfile_gevrey
  obtain ⟨A₀, B₀, hA₀, hB₀, hjet₀⟩ :=
    uniformGevreyTwo_comp_linearMap packet8ComplexUnitProfile
      hprofile packet8OffsetDilation 1 (by norm_num)
      packet8OffsetDilation_norm
  let A := 2 * A₀
  let B := B₀
  refine ⟨A, B, by positivity, hB₀, ?_⟩
  intro scl hscl₀ hscl₁
  let scl' : Packet8OffsetScale := ⟨scl, ⟨hscl₀, hscl₁⟩⟩
  have hcomp : ContDiff ℝ ∞ (fun p => packet8ComplexUnitProfile (packet8OffsetDilation scl' p)) :=
    hjet₀.1 scl'
  have hbase : ContDiff ℝ ∞ packet8ComplexUnitProfile := hprofile.1
  have hdiff := hcomp.sub hbase
  have hEq : packet8GaussianPartialShellOffsetCutoff D scl =
        fun p => packet8ComplexUnitProfile (packet8OffsetDilation scl' p) -
          packet8ComplexUnitProfile p := by
    funext p
    exact packet8GaussianPartialShellOffsetCutoff_eq_profile D scl' p
  let one : Packet8OffsetScale := ⟨1, by norm_num⟩
  have hbaseEq : (fun p => packet8ComplexUnitProfile (packet8OffsetDilation one p)) =
      packet8ComplexUnitProfile := by
    funext p
    rw [packet8OffsetDilation_apply]
    have hone : (one : ℝ) = 1 := by simp [one]
    rw [hone, one_smul]
  have hbasePartial (a b : ℕ) :
      shellMultiPartial (fun p => packet8ComplexUnitProfile (packet8OffsetDilation one p))
        (a, b) = shellMultiPartial packet8ComplexUnitProfile (a, b) :=
    congrArg (fun f => shellMultiPartial f (a, b)) hbaseEq
  have hbasejet (p : ℝ × ℝ) (a b : ℕ) :
      ‖shellMultiPartial packet8ComplexUnitProfile (a, b) p‖ ≤
        A₀ * B₀ ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
    rw [← hbasePartial]
    exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
      (hjet₀.1 one).contDiffOn p (Set.mem_univ p) a b).trans
        (hjet₀.2 one (a+b) p)
  constructor
  · exact hEq ▸ hdiff
  · intro p a b
    have hcompjet := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
      hcomp.contDiffOn p (Set.mem_univ p) a b).trans (hjet₀.2 scl' (a+b) p)
    have hdiffFun :
        (fun q => packet8ComplexUnitProfile (packet8OffsetDilation scl' q) -
          packet8ComplexUnitProfile q) =
        (fun q => packet8ComplexUnitProfile (packet8OffsetDilation scl' q) +
          (-1 : ℂ) * packet8ComplexUnitProfile q) := by
      funext q
      ring
    have hdiffPartial :
        shellMultiPartial
            (fun q => packet8ComplexUnitProfile (packet8OffsetDilation scl' q) -
              packet8ComplexUnitProfile q) (a, b) p =
          shellMultiPartial
              (fun q => packet8ComplexUnitProfile (packet8OffsetDilation scl' q)) (a, b) p -
            shellMultiPartial packet8ComplexUnitProfile (a, b) p := by
      rw [hdiffFun, shellMultiPartial_add_const_mul hcomp hbase (-1) a b p]
      ring
    rw [hEq, hdiffPartial]
    calc
      _ ≤ ‖shellMultiPartial
            (fun q => packet8ComplexUnitProfile (packet8OffsetDilation scl' q)) (a, b) p‖ +
          ‖shellMultiPartial packet8ComplexUnitProfile (a, b) p‖ := norm_sub_le _ _
      _ ≤ 2 * (A₀ * B₀ ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2) := by
        have h₁ := hcompjet
        have h₂ := hbasejet p a b
        nlinarith
      _ = A * B ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
        simp only [A, B]
        ring

end TiltedIsing.Impl.RG.Weak51

end
