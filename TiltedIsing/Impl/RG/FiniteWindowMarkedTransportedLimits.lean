-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestLimit
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedLimits

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Height
open scoped SchwartzMap Topology
open GMT20Parameters Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun.PlaneContract

private theorem transportedProfiles_exists_fourierSupport {m : ℕ} {ε R : ℝ}
    {S : ℕ × ℕ → ℝ} {a : Fin m → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (c : Fin 3 → Bool → ℂ) (k : ℕ+) :
    ∃ r : ℝ, Packet9FourierSupportedIn r (fun i ω => packet9TransportedSourceR c (a i) k ω) := by
  have hkpos : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  refine ⟨R / ((k : ℕ) : ℝ) + 1, packet9TransportedSourceR_supported_of_lt ha c k ?_⟩
  rw [mul_add, mul_div_cancel₀ _ hkpos.ne', mul_one]
  exact lt_add_of_pos_right _ hkpos

/-- The uniform ratio ball for Fourier-supported profiles applies at each positive annular
scale to the same chirality-transported profiles used in the staged shell limits. -/
theorem packet9TransportedRatioBall_of_fourierSupported
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hBall : ∀ {m : ℕ}, 0 < m → ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℝ),
      Packet9FourierSupportedIn r J → ∀ j, ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D u J j δ B)
    {m : ℕ} (hm : 0 < m) {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin m → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+) :
    ∀ j, ∃ δ B : ℝ,
      Packet9SignedShellUniformRatioBall D u (fun i ω => packet9TransportedSourceR c (a i) k ω) j δ B := by
  obtain ⟨r, hr⟩ := transportedProfiles_exists_fourierSupport ha c k
  exact hBall hm _ r hr

/-- The same cutoff-free ratios and uniform tested ball give both halves of the transported
limit, provided the signed occurrence rows are constructed at those ratios. -/
theorem packet9StagedTransportedShellLimits_of_occurrenceRowsM
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) (Z : ℕ → ℝ → ℂ)
    (hZ : ∀ j, Tendsto (Z j) atTop (𝓝 (nativeStepRatio D (u : ℂ) j)))
    (hRows : P267OccurrenceRowsM D u Z)
    (hBallUV : ∀ {m : ℕ}, 0 < m →
      ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℝ),
        Packet9FourierSupportedIn r J →
        (∀ j, ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D u J j δ B) ∧
          (Packet9PlaneShellLimits D u J → ∀ j : ℕ, ViaUVEventually
            (fun L h M => gmt20MixedDerivative
              (shell ⟨D, L, h, M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
            (packet9PlaneShell D u J j))) :
    Packet9StagedTransportedShellLimits D u c := by
  intro m hm ε R S
  refine ⟨1, fun a ha k _ => ?_⟩
  intro J
  obtain ⟨r, hSupport⟩ := transportedProfiles_exists_fourierSupport ha c k
  obtain ⟨hBall, hUV⟩ := hBallUV (by omega) J r hSupport
  have hPlane := packet9PlaneShellLimits_of_occurrenceRowsM D u Z (by omega)
    J hSupport hZ hBall hRows
  exact ⟨hPlane, hUV hPlane⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
