-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeSampledLattice
public import TiltedIsing.Impl.Reference.JointLatticePrefix
public import TiltedIsing.Impl.Reference.CoupledLatticeShell
import Mathlib.Tactic

/-! # Coupled component estimates for the lattice prefix -/

public section

open Filter Metric MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG Packet7R1

section

variable (G : AdaptedInfraredCutoffData)
variable {Label : Fin 2 → Type*} (f : ∀ m, Label m → ℕ)
variable (dirs : ∀ m, ℕ → ∀ l, Fin (f m l) → List (Fin 2))
variable (κ ρ : ℝ) (r : ℕ → ℝ) (site : ℝ → ℤ × ℤ → ℝ × ℝ)

local notation "c" => packet7InitialRadius G
local notation "period" => fun L : ℝ => (c / 2) * L
local notation "Family" => fun (m : Fin 2) j L => nativeJetLatticeFamilies (Fin.val m) (f m)
  (period L) κ ρ (r j) (r j) (dirs m j) (site L)
local notation "Track" => NativeLatticeTrack f (fun m (_ : ℤˣ) => dirs m)
  (fun _ => period) (fun _ => site) κ ρ (fun _ => r)
local notation "Pair" => fun j L => NativeJetLatticePair f (fun m => dirs m j)
  (period L) κ ρ (r j) (r j) (site L)
local notation "mass" => fun j L => nativeJetCoupledLatticeNorm f (fun m => dirs m j)
  (period L) κ ρ (r j) (r j) (site L)

local notation "Comparison" => fun (U V : Track) w g j =>
  NativeLatticePrefixComparisons f (fun m => dirs m j) period site κ ρ (r j)
    (fun m L => U m w g j L) (fun m L => V m w g j L)

/-- Native and sampled tracks recurse under their respective shell maps.
At each fixed depth the native shell is Lipschitz on the two inputs and
the defect of using the native instead of the plane shell tends to zero. -/
@[expose] def Packet7R1LatticeShellComponentsAt
    (j : ℕ) (U V : ∀ k L, Pair k L)
    (shellT shellP : ∀ L, Pair j L → Pair (j + 1) L) : Prop :=
  (∀ᶠ L in atTop, U (j + 1) L = shellT L (U j L)) ∧
  (∀ᶠ L in atTop, V (j + 1) L = shellP L (V j L)) ∧
  (∃ K : ℝ, ∀ᶠ L in atTop, mass (j + 1) L (shellT L (U j L) - shellT L (V j L)) ≤
      K * mass j L (U j L - V j L)) ∧
  Tendsto (fun L => mass (j + 1) L (shellT L (V j L) - shellP L (V j L))) atTop (𝓝 0)

local notation "components" => Packet7R1LatticeShellComponentsAt G f dirs κ ρ r site
local notation "sectorMass" => fun (m : Fin 2) j L =>
  nativeJetLatticeRealNorm (Fin.val m) (f m) (period L) κ ρ
    (r j) (r j) (dirs m j) (site L)

private theorem packet7R1SelectedShellEstimates_of_components
    (j : ℕ) (U V : ∀ k L, Pair k L)
    (shellT shellP : ∀ L, Pair j L → Pair (j + 1) L)
    (hparts : components j U V shellT shellP) :
    ∀ m : Fin 2, ∃ K : ℝ,
      (∀ᶠ L in atTop, U (j + 1) L m = shellT L (U j L) m) ∧
      (∀ᶠ L in atTop, sectorMass m (j + 1) L
        (shellT L (U j L) m - shellT L (V j L) m) ≤
          K * ∑ n : Fin 2, sectorMass n j L (U j L n - V j L n)) ∧
      Tendsto (fun L => sectorMass m (j + 1) L
        (shellT L (V j L) m - V (j + 1) L m)) atTop (𝓝 0) := by
  intro m
  obtain ⟨hNative, hPlane, ⟨K, hStep⟩, hConsistency⟩ := hparts
  refine ⟨K, hNative.mono fun L h => congrFun h m, ?_, ?_⟩
  · filter_upwards [hStep] with L hL
    exact (nativeJetLatticeRealNorm_le_coupled f (fun m => dirs m (j + 1))
      (period L) κ ρ (r (j + 1)) (r (j + 1)) (site L)
      (shellT L (U j L) - shellT L (V j L)) m).trans hL
  · refine squeeze_zero' (Eventually.of_forall fun L =>
      nativeJetLatticeRealNorm_nonneg m.val (f m) (period L) κ ρ (r (j + 1)) (r (j + 1))
        (dirs m (j + 1)) (site L) _) ?_ hConsistency
    filter_upwards [hPlane] with L hL
    rw [hL]
    exact nativeJetLatticeRealNorm_le_coupled f (fun m => dirs m (j + 1))
      (period L) κ ρ (r (j + 1)) (r (j + 1)) (site L)
      (shellT L (V j L) - shellP L (V j L)) m

/-- The seed, restart recurrence and signed shell components needed by
a common quartic prefix in the two source degrees. -/
structure Packet7R1LatticePrefixInputs (U V : Track) (quartic : ℤˣ → ℂ → ℕ → ℂ)
    (State : ℤˣ → ℂ → ℕ → Prop)
    (shellT shellP : ∀ (w : ℤˣ), ℂ → ∀ (j : ℕ) (L : ℝ), Pair j L → Pair (j + 1) L)
    (R ε a b A C : ℝ) : Prop where
  seed : ∀ w g, g ∈ ball (0 : ℂ) R →
    ‖quartic w g 0‖ ≤ A * ‖g‖ ∧ State w g 0 ∧ Comparison U V w g 0
  restart :
    let Q := A + 2 * C * (1 + ε * A) / (1 - a)
    ∀ w g, g ∈ ball (0 : ℂ) R → ∀ j,
      (∀ k ≤ j, ‖quartic w g k‖ ≤ ε) → (∀ k ≤ j, ‖quartic w g k‖ ≤ Q * ‖g‖) →
      State w g j → Comparison U V w g j → Comparison U V w g (j + 1) →
      State w g (j + 1) ∧
        ‖quartic w g (j + 1) - quartic w g j‖ ≤ C * (‖g‖ + ‖quartic w g j‖ ^ 2) * a ^ j +
          C * ε * ∑ k ∈ Finset.range j, b ^ (j - k) * ‖quartic w g (k + 1) - quartic w g k‖
  shellComponents :
    let Q := A + 2 * C * (1 + ε * A) / (1 - a)
    ∀ w g, g ∈ ball (0 : ℂ) R → ∀ j,
      (∀ k ≤ j, ‖quartic w g k‖ ≤ ε) → (∀ k ≤ j, ‖quartic w g k‖ ≤ Q * ‖g‖) →
      State w g j → Comparison U V w g j →
      components j (fun k L m => U m w g k L) (fun k L m => V m w g k L)
        (shellT w g j) (shellP w g j)

local notation "Inputs" => Packet7R1LatticePrefixInputs G f dirs κ ρ r site

/-- The coupled component estimates give the shell hypothesis of the
common quartic-prefix induction. -/
theorem packet7R1LatticePrefix_of_seed_and_componentEstimates
    (U V : Track) (quartic : ℤˣ → ℂ → ℕ → ℂ) (State : ℤˣ → ℂ → ℕ → Prop)
    (shellT shellP : ∀ (w : ℤˣ), ℂ → ∀ (j : ℕ) (L : ℝ), Pair j L → Pair (j + 1) L)
    {R ε a b A C : ℝ} (hε : 0 < ε)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 ≤ b) (hba : b < a)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * R ≤ ε)
    (hInputs : Inputs U V quartic State shellT shellP R ε a b A C) :
    ∀ w g, g ∈ ball (0 : ℂ) R → ∀ j,
      (State w g j ∧ Comparison U V w g j) ∧
      ‖quartic w g j‖ ≤ (A + 2 * C * (1 + ε * A) / (1 - a)) * ‖g‖ ∧
      ‖quartic w g j‖ ≤ ε ∧
      ‖quartic w g (j + 1) - quartic w g j‖ ≤ 2 * C * (1 + ε * A) * ‖g‖ * a ^ j := by
  refine packet7R1_jointLatticePrefix_of_seed_and_shellEstimates
    f (fun m (_ : ℤˣ) => dirs m) (fun _ => period) (fun _ => site) κ ρ (fun _ => r)
    quartic State U V shellT hε ha ha' hb hba hA hC hfeedback hsmall
    hInputs.seed hInputs.restart ?_
  dsimp only
  intro w g hg j hguard hamplitude hstate hcompare
  exact packet7R1SelectedShellEstimates_of_components G f dirs κ ρ r site j
    (fun k L m => U m w g k L) (fun k L m => V m w g k L)
    (shellT w g j) (shellP w g j)
    (hInputs.shellComponents w g hg j hguard hamplitude hstate hcompare)

end

end TiltedIsing.Impl.Reference
