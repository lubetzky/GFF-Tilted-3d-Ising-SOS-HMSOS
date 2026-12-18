-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicMemberAnchoredLimitsOn
public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import TiltedIsing.Impl.Reference.PlaneVectorFubini
import TiltedIsing.Impl.RG.LabelledPlaneShellFourier
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Signed plane rows and the ordered test integrals -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped SchwartzMap Topology

/-- Push a finite signed row to the ordered displacement, then use its
variation and Radon–Nikodym density for every pair of Schwartz tests. -/
theorem packet8_signedRow_anchoredIntegral
    {X : Type*} [MeasurableSpace X]
    (ν : VectorMeasure X ℂ) [IsFiniteMeasure ν.variation]
    (d : X → ReferenceSamplingPlane) (hd : Measurable d)
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) :
    let η := ν.map d
    (∫ᵛ x, (∫ z, J₁ (z + d x) * J₂ z) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
      ∫ u, ComplexMeasure.rnDeriv η η.variation u *
        (∫ z, J₁ (z + u) * J₂ z) ∂η.variation := by
  intro η
  let Jneg := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane) J₁
  let H := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) J₂ Jneg
  let T (u : ReferenceSamplingPlane) := ∫ z, J₁ (z + u) * J₂ z
  have hT (u : ReferenceSamplingPlane) : H (-u) = T u := by
    rw [SchwartzMap.convolution_apply]
    apply integral_congr_ae
    filter_upwards with z
    have hz : -(-u - z) = z + u := by abel
    change J₂ z * J₁ (-(-u - z)) = _
    rw [hz, mul_comm]
  have hm : Measurable T := by
    have hEq : T = fun u => H (-u) := funext fun u => (hT u).symm
    rw [hEq]
    exact H.continuous.measurable.comp measurable_neg
  have hbound (u : ReferenceSamplingPlane) : ‖T u‖ ≤ SchwartzMap.seminorm ℝ 0 0 H := by
    rw [← hT]
    exact H.norm_le_seminorm ℝ (-u)
  have hi : ν.Integrable (T ∘ d) :=
    (integrable_const (SchwartzMap.seminorm ℝ 0 0 H)).mono'
      (hm.comp hd).aestronglyMeasurable (ae_of_all _ fun x => hbound (d x))
  let : IsFiniteMeasure η.variation :=
    ⟨(VectorMeasure.variation_map_le (μ := ν) (φ := d) Set.univ).trans_lt
      (measure_lt_top _ _)⟩
  have hi' : η.Integrable T :=
    (integrable_const (SchwartzMap.seminorm ℝ 0 0 H)).mono'
      hm.aestronglyMeasurable (ae_of_all _ hbound)
  change (∫ᵛ x, T (d x) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) = _
  rw [← VectorMeasure.integral_map hd hm.aestronglyMeasurable hi,
    vectorIntegral_eq_integral_rnDeriv η T hm hi']
  simp only [mul_comm (T _), T]

/-- The signed finite-period shell converges to its plane row tested at the
ordered displacement. The row fixes the measure and density before testing. -/
theorem packet8_atomicAnchored_of_signedRowLimits
    {D : AdaptedInfraredCutoffData} {g r : ℝ}
    {X : Type*} [MeasurableSpace X]
    (ν : ℕ → Bool → Bool → VectorMeasure X ℂ)
    (hFinite : ∀ j a b, IsFiniteMeasure (ν j a b).variation)
    (d : X → ReferenceSamplingPlane) (hd : Measurable d)
    (hRows : ∀ j a b ψ J₁ J₂, Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
      Tendsto
        (packet9ShellScalarAt D g
          (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j) atTop
        (𝓝 (∫ᵛ x, (∫ z, J₁ (z + d x) * J₂ z)
          ∂[ContinuousLinearMap.mul ℝ ℂ; ν j a b]))) :
    ∃ μ f, Packet8AtomicAnchored D g r μ f := by
  let η j a b := (ν j a b).map d
  let hη (j : ℕ) (a b : Bool) : IsFiniteMeasure (η j a b).variation := by
    let := hFinite j a b
    exact ⟨(VectorMeasure.variation_map_le (μ := ν j a b) (φ := d) Set.univ).trans_lt
      (measure_lt_top _ _)⟩
  refine ⟨fun j a b => (η j a b).variation,
    fun j a b => ComplexMeasure.rnDeriv (η j a b) (η j a b).variation,
    (fun j a b => inferInstance), (fun j a b => ComplexMeasure.integrable_rnDeriv _ _), ?_⟩
  intro j a b ψ J₁ J₂ hTest
  let := hFinite j a b
  have h := hRows j a b ψ J₁ J₂ hTest
  rw [packet8_signedRow_anchoredIntegral (ν j a b) d hd J₁ J₂] at h
  exact h

/-- Sum the signed fixed-shell rows before identifying the plane scalar.
The majorant covers the finite-period rows on one eventual period range. -/
theorem packet9_planeShell_eq_of_signedRowSums
    {D : AdaptedInfraredCutoffData} {g : ℝ} {j : ℕ}
    {J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    {ι : Type*} {A : ℝ → ι → ℂ} {B : ι → ℂ} {M : ι → ℝ} {v : ℂ}
    (hTorus : ∀ᶠ L : ℝ in atTop, HasSum (A L) (packet9ShellScalarAt D g J j L))
    (hPlane : HasSum B v) (hEach : ∀ k, Tendsto (fun L => A L k) atTop (𝓝 (B k)))
    (hM : Summable M) (hBound : ∀ᶠ L : ℝ in atTop, ∀ k, ‖A L k‖ ≤ M k) :
    Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 v) ∧ packet9PlaneShell D g J j = v := by
  have hlim : Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 v) := by
    rw [← hPlane.tsum_eq]
    exact (tendsto_tsum_of_dominated_convergence hM hEach hBound).congr'
      (hTorus.mono fun _ h => h.tsum_eq)
  exact ⟨hlim, (packet9PlaneShell_eq_limUnder D g J j).trans hlim.limUnder_eq⟩

/-- Supply the selected-member premise for once the signed rows converge
against the labelled tests. Both radii precede the selected chart. -/
theorem packet8_memberAnchoredLimitsOn_of_signedRowLimits
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {X : Type*} [MeasurableSpace X] {R cap : ℝ} (hR : 0 < R) (hcap : 0 < cap)
    (hRows : ∀ i (g : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R →
      ∀ r, 0 < r → r ≤ cap →
      let D := packet7C3SelectedChart P.hRun.selection.P i
      ∃ (ν : ℕ → Bool → Bool → VectorMeasure X ℂ) (d : X → ReferenceSamplingPlane),
        (∀ j a b, IsFiniteMeasure (ν j a b).variation) ∧ Measurable d ∧
        ∀ j a b ψ J₁ J₂, Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
          Tendsto
            (packet9ShellScalarAt D g
              (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j) atTop
            (𝓝 (∫ᵛ x, (∫ z, J₁ (z + d x) * J₂ z)
              ∂[ContinuousLinearMap.mul ℝ ℂ; ν j a b]))) :
    Packet8AtomicMemberAnchoredLimitsOn P := by
  refine ⟨R, hR, cap, hcap, ?_⟩
  intro i g hg r hr hle
  obtain ⟨ν, d, hFinite, hd, hLimits⟩ := hRows i g hg r hr hle
  exact packet8_atomicAnchored_of_signedRowLimits ν hFinite d hd hLimits

end TiltedIsing.Impl.RG.Weak51
