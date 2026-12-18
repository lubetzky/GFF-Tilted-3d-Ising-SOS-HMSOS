-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTestedJetTame
public import TiltedIsing.Impl.RG.FiniteCutoffDecomposition
public import TiltedIsing.Impl.RG.FiniteWindowEventualViaUV
public import TiltedIsing.Impl.RG.UVPhysicalPeriodBall
public import TiltedIsing.Impl.RG.NativeFixedPeriodFullWardQuantifiers
public import TiltedIsing.Impl.RG.TerminalShellAnalyticEventual
import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDF
import TiltedIsing.Impl.RG.FiniteWindowJointStopRate
import Mathlib.Tactic

/-! # The constant-shape reference telescope at the matched leaf -/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open scoped Topology SchwartzMap NNReal

namespace TiltedIsing.Impl.RG.Weak51

open FiniteWindow

/-- The plane shell limits and the two successive finite-window limits on the reflected
transported profiles. The minimum annular scale precedes the profile list. -/
def Packet9StagedTransportedShellLimits
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∃ k₁ : ℕ+,
    ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
    ∀ k : ℕ+, k₁ ≤ k →
      let J := fun i ω => packet9TransportedSourceR c (a i) k ω
      Packet9PlaneShellLimits D u J ∧
      ∀ j : ℕ, ViaUVEventually
        (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
          (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
        (packet9PlaneShell D u J j)

/-- From the staged estimates at the given matched coupling and the fixed-period Ward
cancellation, produce the reference telescope for the leaf's constant torus sequence. -/
theorem packet9ReferenceTestedTelescope_of_stagedJetEstimates
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (D : AdaptedInfraredCutoffData) (u : ℝ) (G : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (c : Fin 3 → Bool → ℂ)
    {w δ : ℝ} (hG : ReferenceLatticeWardHasGaussianWidth G w) (hδ : 0 < δ) (hw : δ ≤ w)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (V₀ : ℝ) (hS₀ : S₀ ∈ K) (hV₀ : 1 ≤ V₀)
    (hB₀ : (Real.sqrt V₀ • S₀).det ≠ 0)
    (hD : packet7InitialRadius D / 2 ≤ 1)
    {σ : ℝ≥0} (hu : ‖(u : ℂ)‖₊ < σ)
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (word : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L word p σ)
    {ρ : ℝ} (hTerminalAnalytic : Packet9TerminalShellAnalyticEventual D ρ) (hρ : |u| < ρ)
    (hWard : Packet9NativeFixedPeriodCancellationAllPeriodOn D u c)
    (hShell : Packet9StagedTransportedShellLimits D u c)
    (hGuard : ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet9JointStopGuards D u J)
    (hVac : ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet9JointStopVacua D u J)
    (hTerm : ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet9JointStopTerminalVacuum D u J)
    (hJet : ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet9StagedJetEstimates q D u J) :
    ∀ᶠ g : ℂ in 𝓝 (0 : ℂ), Packet9ReferenceTestedTelescope D u G χ
      (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g := by
  apply packet9ReferenceTestedTelescope_of_nativeCancellationCoreDF
    G hG hδ hw χ K hK hvol _ _ (fun _ => ⟨(S₀, V₀), hS₀, hV₀, rfl⟩) D u c
  refine ⟨σ, hu, hBall, ?_⟩
  obtain ⟨_, _, _, hCancel⟩ := hWard
  intro m hm ε R S
  obtain ⟨kWard, hWardAt⟩ := hCancel m hm ε R S
  obtain ⟨kShell, hShellAt⟩ := hShell m hm ε R S
  refine ⟨max kWard kShell, ?_⟩
  intro a ha k hk
  let J := fun i ω => packet9TransportedSourceR c (a i) k ω
  have hkWard : kWard ≤ k := (le_max_left _ _).trans hk
  have hkShell : kShell ≤ k := (le_max_right _ _).trans hk
  have hSupport : Packet9FourierSupportedIn (R / ((k : ℕ) : ℝ) + 1) J := by
    apply packet9TransportedSourceR_supported_of_lt ha
    have hp : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
    rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_one]
    exact lt_add_of_pos_right _ hp
  have hZero := hWardAt k hkWard a ha
  have hFixed := packet9_fixed_limits_of_ward_and_ball hSupport hD hu hBall hZero
  obtain ⟨hPlane, hUV⟩ := hShellAt a ha k hkShell
  have hJoint := packet9JointStopBoundAt_of_stagedJetEstimates hq1 D u (by omega : 0 < m) J
    (hGuard J) (hVac J) (hTerm J) (hJet J)
  obtain ⟨hUV', b, hb, hTail⟩ := packet9_fixedStopTail_of_jointStopBoundAt_eventual
    hq hq1 D u J hUV hJoint
  refine ⟨packet9InfraredSumDFAt_of_ward_and_eventualWindows hFixed hPlane hUV' hb hTail,
    hTerminalAnalytic u hρ m J hm, ?_⟩
  exact (eventually_ge_atTop (1 : ℝ)).mono hZero

end TiltedIsing.Impl.RG.Weak51
