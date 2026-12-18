-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCovarianceTraced
public import TiltedIsing.Impl.RG.LabelledPlaneShellFourier

/-! # Stopped plane shell readout from the shell part of the terminal estimates -/

public section

open Filter MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- The shell part of the plane bilinearity argument needs only four-source shell regularity and
the labelled shell volume limits. -/
theorem packet8PlaneShellMultiplier_of_labelledShellLimits
    {D : AdaptedInfraredCutoffData} {g r : ℝ}
    (hFourSource : ∀ j J₁ J₂, (J₁, J₂) ∈ packet8TestPairs r →
      ∀ᶠ L : ℝ in atTop, ContDiffAt ℂ 2
        (fun t : Fin 4 → ℂ => packet8SignedShellScalar D g (packet8FourProfiles J₁ J₂) j L t) 0)
    (c : Fin 3 → Bool → ℂ) {Dl : ℕ → Bool → Bool → ℝ × ℝ → ℂ}
    (hLabel : Packet8PlaneShellMultiplierLabelled D g (packet8NativeBall r) Dl)
    (hLimit : ∀ j a b J₁ J₂, (J₁, J₂) ∈ packet8TestPairs r →
      Tendsto (fun L : ℝ => gmt20MixedDerivative fun t =>
        packet8SignedShellScalar D g
          (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j L t) atTop
        (𝓝 (packet9PlaneShell D g
          (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j))) :
    Packet8PlaneShellMultiplier D g (packet8NativeBall r) c
      (fun j i k p => ∑ a, ∑ b, c i a * c k b * Dl j a b p) := by
  refine ⟨fun j i k => ?_, fun j i k ψ J₁ J₂ ht => ?_⟩
  · exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (hLabel.1 j a b)
  · have hPairs : (J₁, J₂) ∈ packet8TestPairs r := ⟨ψ, ht⟩
    have hsum := limUnder_coupled
      (G := fun L t => packet8SignedShellScalar D g (packet8FourProfiles J₁ J₂) j L t)
      (hFourSource j J₁ J₂ hPairs) _
      (fun a b => by
        simpa only [packet8SignedShellScalar_coupled] using hLimit j a b J₁ J₂ hPairs)
      (c i) (c k)
    have hint (a b : Bool) : Integrable fun p => (ψ p : ℂ) * Dl j a b p := by
      have hψ : HasCompactSupport fun p => (ψ p : ℂ) := ht.2.1.comp_left Complex.ofReal_zero
      exact ((Complex.continuous_ofReal.comp ht.1.continuous).mul (hLabel.1 j a b)
        ).integrable_of_hasCompactSupport hψ.mul_right
    rw [packet9PlaneShell_eq_limUnder_fourSource]
    simp only [packet8SignedShellScalar_coupled]
    rw [hsum, packet8PlanePairing_sum ψ (fun a b => Dl j a b) (c i) (c k) hint]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hLabel.2 j a b ψ J₁ J₂ ht]

/-- On the stopped trace the anchored volume limits supply both the labelled Fourier identity and
the limit needed to contract the labels. The remaining regularity concerns the four-source shell
on the same trace. -/
theorem packet8_traced_plane_of_fourSourceShell_and_labelledAnchoredLimits
    {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {A : Packet10SectorLawTraceAt P hb hx} {m C ρ σ r : ℝ}
    (M : Packet8TracedCovarianceMember A m C ρ σ)
    (hFourSource : ∀ j J₁ J₂, (J₁, J₂) ∈ packet8TestPairs r →
      ∀ᶠ L : ℝ in atTop, ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
        packet8SignedShellScalar A.trajectory.native M.coupling (packet8FourProfiles J₁ J₂) j L t) 0)
    (μ : ℕ → Bool → Bool → Measure ReferenceSamplingPlane)
    [∀ j a b, SigmaFinite (μ j a b)]
    (f : ℕ → Bool → Bool → ReferenceSamplingPlane → ℂ)
    (hf : ∀ j a b, Integrable (f j a b) (μ j a b))
    (hAnchoredLimit : ∀ j a b ψ J₁ J₂,
      Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
      Tendsto (fun L : ℝ => gmt20MixedDerivative fun t =>
        packet8SignedShellScalar A.trajectory.native M.coupling
          (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j L t) atTop
        (𝓝 (∫ u, f j a b u * (∫ z, J₁ (z + u) * J₂ z) ∂(μ j a b)))) :
    let Dl := fun j a b (k : ℝ × ℝ) =>
      VectorFourier.fourierIntegral Real.fourierChar (μ j a b)
        (innerₗ ReferenceSamplingPlane) (f j a b) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 ![k.1, k.2])
    Packet8PlaneShellMultiplierLabelled A.trajectory.native M.coupling
      (packet8NativeBall r) Dl ∧
      let c := packet9ChiralityTransport A.trajectory.native M.density.c
      Packet8PlaneShellMultiplier A.trajectory.native M.coupling (packet8NativeBall r) c
        (fun j i k p => ∑ a, ∑ b, c i a * c k b * Dl j a b p) := by
  have hSpatial j a b ψ J₁ J₂ ht := (hAnchoredLimit j a b ψ J₁ J₂ ht).limUnder_eq
  have hDl := packet8PlaneShellMultiplierLabelled_of_anchored μ f hf
    (D := A.trajectory.native) (g := M.coupling) (U := packet8NativeBall r) (fun j a b ψ J₁ J₂ ht => by
      rw [packet9PlaneShell_eq_limUnder_fourSource]
      exact hSpatial j a b ψ J₁ J₂ ht)
  refine ⟨hDl, packet8PlaneShellMultiplier_of_labelledShellLimits hFourSource _ hDl ?_⟩
  rintro j a b J₁ J₂ ⟨ψ, ht⟩
  rw [packet9PlaneShell_eq_limUnder_fourSource, hSpatial j a b ψ J₁ J₂ ht]
  exact hAnchoredLimit j a b ψ J₁ J₂ ht

end TiltedIsing.Impl.RG.Weak51
