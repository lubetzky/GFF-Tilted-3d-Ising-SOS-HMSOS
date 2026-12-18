-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeComparisonNorm
public import Mathlib.Analysis.Complex.Basic
import TiltedIsing.Impl.Reference.LabelledShellLimit
import TiltedIsing.Impl.Reference.JointPrefix

/-! # The coupled ordinary and one-source lattice comparison -/

public section

open Filter Metric
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

section

variable {I J : Fin 2 → Type*}
variable (f : ∀ m, I m → ℕ) (f' : ∀ m, J m → ℕ)
variable (dirs : ∀ m i, Fin (f m i) → List (Fin 2))
variable (dirs' : ∀ m i, Fin (f' m i) → List (Fin 2))
variable (T : ℝ → ℝ) (site : ℝ → ℤ × ℤ → ℝ × ℝ) (κ ρ r r' : ℝ)

local notation "Input" => fun m L =>
  nativeJetLatticeFamilies (Fin.val m) (f m) (T L) κ ρ r r (dirs m) (site L)
local notation "Output" => fun m L =>
  nativeJetLatticeFamilies (Fin.val m) (f' m) (T L) κ ρ r' r' (dirs' m) (site L)
local notation "inputMass" => fun m L =>
  nativeJetLatticeRealNorm (Fin.val m) (f m) (T L) κ ρ r r (dirs m) (site L)
local notation "outputMass" => fun m L =>
  nativeJetLatticeRealNorm (Fin.val m) (f' m) (T L) κ ρ r' r' (dirs' m) (site L)

/-- At a fixed depth, the ordinary and one-source limits propagate together.
The shell may use both inputs to compute the one-source output. The native
coefficients are obtained after composing the external legs with `P`.
The sampled coefficients include the antiperiodization signs and use the
same chart as the native coefficients at each period. -/
theorem nativeJetLatticePairedShellLimit_of_shellIdentity_and_estimates
    (native sampled : ∀ (L : ℝ) (m : Fin 2), Input m L)
    (nextNative nextSampled : ∀ (L : ℝ) (m : Fin 2), Output m L)
    (shell : ∀ L : ℝ, (∀ m : Fin 2, Input m L) → ∀ m : Fin 2, Output m L)
    (hIn : ∀ m, Tendsto (fun L => inputMass m L (native L m - sampled L m)) atTop (𝓝 0))
    (hStep : ∀ m, ∃ K : ℝ,
      (∀ᶠ L : ℝ in atTop, nextNative L m = shell L (native L) m) ∧
      (∀ᶠ L : ℝ in atTop,
        outputMass m L (shell L (native L) m - shell L (sampled L) m) ≤
          K * ∑ n : Fin 2, inputMass n L (native L n - sampled L n)) ∧
      Tendsto (fun L => outputMass m L (shell L (sampled L) m - nextSampled L m))
        atTop (𝓝 0)) :
    ∀ m, Tendsto (fun L => outputMass m L (nextNative L m - nextSampled L m)) atTop (𝓝 0) := by
  intro m
  obtain ⟨K, hnative, hlip, hconsistent⟩ := hStep m
  have hin : Tendsto (fun L => ∑ n : Fin 2, inputMass n L (native L n - sampled L n))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun n _ => hIn n)
  have h := nativeJetShellLimit_of_lipschitz_and_consistency
    (X := fun L => ∀ n : Fin 2, Input n L) (Y := fun L => Output m L)
    (fun L U => ∑ n, inputMass n L (U n)) (outputMass m) native sampled
    (fun L => nextSampled L m) (fun L U => shell L U m) K
    (fun L => nativeJetLatticeRealNorm_nonneg m.val (f' m) (T L) κ ρ r' r'
      (dirs' m) (site L))
    (fun L => nativeJetLatticeRealNorm_sub_le m.val (f' m) (T L) κ ρ r' r'
      (dirs' m) (site L))
    hlip hin hconsistent
  apply h.congr'
  filter_upwards [hnative] with L hL
  rw [hL]

end

/-- Both source degrees are compared at the same depth in the same chart. -/
@[expose] def NativeLatticePrefixComparisons
    {Label : Fin 2 → Type*} (f : ∀ m, Label m → ℕ)
    (dirs : ∀ m l, Fin (f m l) → List (Fin 2))
    (T : ℝ → ℝ) (site : ℝ → ℤ × ℤ → ℝ × ℝ) (κ ρ r : ℝ)
    (native sampled : ∀ (m : Fin 2) (L : ℝ),
      nativeJetLatticeFamilies m.val (f m) (T L) κ ρ r r (dirs m) (site L)) : Prop :=
  ∀ m : Fin 2, Tendsto (fun L =>
    nativeJetLatticeRealNorm m.val (f m) (T L) κ ρ r r (dirs m) (site L)
      (native m L - sampled m L)) atTop (𝓝 0)

section

variable {ι : Type*} {Label : Fin 2 → Type*}
variable (f : ∀ m, Label m → ℕ)
variable (dirs : ∀ m, ι → ℕ → ∀ l, Fin (f m l) → List (Fin 2))
variable (T : ι → ℝ → ℝ) (site : ι → ℝ → ℤ × ℤ → ℝ × ℝ)
variable (κ ρ : ℝ) (r : ι → ℕ → ℝ)

/-- A lattice input in each source degree along the chart's depth and volume parameters. -/
abbrev NativeLatticeTrack
    (f : ∀ m, Label m → ℕ) (dirs : ∀ m, ι → ℕ → ∀ l, Fin (f m l) → List (Fin 2))
    (T : ι → ℝ → ℝ) (site : ι → ℝ → ℤ × ℤ → ℝ × ℝ) (κ ρ : ℝ) (r : ι → ℕ → ℝ) :=
  ∀ (m : Fin 2) (i : ι), ℂ → ∀ (j : ℕ) (L : ℝ),
    nativeJetLatticeFamilies m.val (f m) (T i L) κ ρ (r i j) (r i j) (dirs m i j) (site i L)

local notation "Track" => NativeLatticeTrack f dirs T site κ ρ r

local notation "Comparisons" => fun (U V : Track) (i : ι) (g : ℂ) (j : ℕ) =>
  NativeLatticePrefixComparisons f (fun m => dirs m i j) (T i) (site i) κ ρ (r i j)
    (fun m L => U m i g j L) (fun m L => V m i g j L)

local notation "Lattice" => fun (i : ι) (j : ℕ) (L : ℝ) (m : Fin 2) =>
  nativeJetLatticeFamilies (Fin.val m) (f m) (T i L) κ ρ (r i j) (r i j) (dirs m i j) (site i L)

local notation "mass" => fun (i : ι) (j : ℕ) (L : ℝ) (m : Fin 2) =>
  nativeJetLatticeRealNorm (Fin.val m) (f m) (T i L) κ ρ (r i j) (r i j) (dirs m i j) (site i L)

/-- Induct on a single quartic prefix with both lattice comparisons in the
state. The sector is the number of source occurrences, zero or one. The
native inputs are the signed coefficient lifts after composing the legs with
`P`. The sampled inputs are the antiperiodized signed lifts, on the same
chart at each period. Both successor comparisons follow from the native
shell identity, the coupled Lipschitz estimate and sampled consistency.
`State` carries the remaining invariants,
including the local-value and restart data used for the quartic recurrence. -/
theorem packet7R1_jointLatticePrefix_of_seed_and_shellEstimates
    (q : ι → ℂ → ℕ → ℂ) (State : ι → ℂ → ℕ → Prop)
    (native sampled : Track)
    (shell : ∀ (i : ι), ℂ → ∀ (j : ℕ) (L : ℝ),
      (∀ m : Fin 2, Lattice i j L m) → ∀ m : Fin 2, Lattice i (j + 1) L m)
    {R ε a b A C : ℝ} (hε : 0 < ε)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 ≤ b) (hba : b < a)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * R ≤ ε)
    (hseed : ∀ i g, g ∈ ball (0 : ℂ) R →
      ‖q i g 0‖ ≤ A * ‖g‖ ∧ State i g 0 ∧ Comparisons native sampled i g 0)
    (hstep :
      let Q := A + 2 * C * (1 + ε * A) / (1 - a)
      ∀ i g, g ∈ ball (0 : ℂ) R → ∀ j,
        (∀ k ≤ j, ‖q i g k‖ ≤ ε) → (∀ k ≤ j, ‖q i g k‖ ≤ Q * ‖g‖) →
        State i g j → Comparisons native sampled i g j → Comparisons native sampled i g (j + 1) →
        State i g (j + 1) ∧
          ‖q i g (j + 1) - q i g j‖ ≤ C * (‖g‖ + ‖q i g j‖ ^ 2) * a ^ j +
            C * ε * ∑ k ∈ Finset.range j, b ^ (j - k) * ‖q i g (k + 1) - q i g k‖)
    (hshell :
      let Q := A + 2 * C * (1 + ε * A) / (1 - a)
      ∀ i g, g ∈ ball (0 : ℂ) R → ∀ j,
        (∀ k ≤ j, ‖q i g k‖ ≤ ε) → (∀ k ≤ j, ‖q i g k‖ ≤ Q * ‖g‖) →
        State i g j → Comparisons native sampled i g j →
        ∀ m, ∃ K : ℝ,
          (∀ᶠ L : ℝ in atTop,
            native m i g (j + 1) L = shell i g j L (fun n => native n i g j L) m) ∧
          (∀ᶠ L : ℝ in atTop, mass i (j + 1) L m
            (shell i g j L (fun n => native n i g j L) m -
              shell i g j L (fun n => sampled n i g j L) m) ≤
            K * ∑ n : Fin 2, mass i j L n (native n i g j L - sampled n i g j L)) ∧
          Tendsto (fun L => mass i (j + 1) L m
            (shell i g j L (fun n => sampled n i g j L) m - sampled m i g (j + 1) L))
            atTop (𝓝 0)) :
    ∀ i g, g ∈ ball (0 : ℂ) R → ∀ j,
      (State i g j ∧ Comparisons native sampled i g j) ∧
      ‖q i g j‖ ≤ (A + 2 * C * (1 + ε * A) / (1 - a)) * ‖g‖ ∧
      ‖q i g j‖ ≤ ε ∧
      ‖q i g (j + 1) - q i g j‖ ≤ 2 * C * (1 + ε * A) * ‖g‖ * a ^ j := by
  refine packet7R1_jointPrefix_of_seed_and_shellStep q
    (fun i g j => State i g j ∧ Comparisons native sampled i g j)
    hε ha ha' hb hba hA hC hfeedback hsmall hseed ?_
  dsimp only
  intro i g hg j hguard hamp hstate
  have hcompare : Comparisons native sampled i g (j + 1) :=
    nativeJetLatticePairedShellLimit_of_shellIdentity_and_estimates f f
      (fun m => dirs m i j) (fun m => dirs m i (j + 1)) (T i) (site i)
      κ ρ (r i j) (r i (j + 1))
      (fun L m => native m i g j L) (fun L m => sampled m i g j L)
      (fun L m => native m i g (j + 1) L) (fun L m => sampled m i g (j + 1) L)
      (shell i g j) hstate.2 (hshell i g hg j hguard hamp hstate.1 hstate.2)
  obtain ⟨hnext, hinc⟩ := hstep i g hg j hguard hamp hstate.1 hstate.2 hcompare
  exact ⟨⟨hnext, hcompare⟩, hinc⟩

end

end TiltedIsing.Impl.Reference.Packet7R1
