-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceScalarPairing
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import Mathlib.Tactic

/-! # The scalar exit on a pair of labelled Ward profiles -/

public section

open MeasureTheory Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

private theorem ward_single_colour_band {r ρ : ℝ} (hrρ : r ≤ ρ)
    {ψ : ℝ × ℝ → ℝ} {J₁ J₂ : 𝓢(Pl, ℂ)}
    (ht : Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂) (i t : Fin 3) :
    ∀ h, Packet9SourceBandTest ρ
      ((![Pi.single i J₁, Pi.single t J₂] : PlaneContract.Profiles 2) h) := by
  obtain ⟨h₁, h₂⟩ := bandTests_of_wardTest hrρ ht
  have hs (k : Fin 3) (J : 𝓢(Pl, ℂ))
      (hJ : HasCompactSupport (𝓕 (J : Pl → ℂ)) ∧
        tsupport (𝓕 (J : Pl → ℂ)) ⊆ packet9BandBall ρ) :
      Packet9SourceBandTest ρ (Pi.single k J) := by
    intro l
    by_cases hl : l = k
    · simpa [hl] using hJ
    · rw [Pi.single_eq_of_ne hl]
      have hzero : 𝓕 (((0 : 𝓢(Pl, ℂ)) : Pl → ℂ)) = 0 := by
        ext w
        simp [Real.fourier_eq]
      rw [hzero]
      simpa using HasCompactSupport.zero
  intro h
  fin_cases h
  · exact hs i J₁ h₁
  · exact hs t J₂ h₂

private theorem receiver_pairPush_integral (D : AdaptedInfraredCutoffData)
    (μ : VM 0 2) [IsFiniteMeasure μ.variation] (J₁ J₂ : 𝓢(Pl, ℂ)) :
    ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        (∫ᵛ x, (∫ z, J₁ (z + PlaneContract.displacement D x) * J₂ z) ∂[Bmul; μ]) =
      2 * ∫ᵛ y, (∫ z, J₁ (z + y) * J₂ z) ∂[Bmul; p180PairPush D μ] := by
  let f (y : Pl) := ∫ z, J₁ (z + y) * J₂ z
  obtain ⟨hf, C, hC⟩ := pairKernel_bdd J₁ J₂
  have := isFiniteMeasure_map_displacement_variation D μ
  have hPull : μ.Integrable (f ∘ PlaneContract.displacement D) :=
    Integrable.of_bound (C := C) (hf.measurable.comp (measurable_displacement D)).aestronglyMeasurable
      (ae_of_all _ fun x => hC _)
  have hPush : (μ.map (PlaneContract.displacement D)).Integrable f :=
    Integrable.of_bound (C := C) hf.aestronglyMeasurable (ae_of_all _ hC)
  change _ * (∫ᵛ x, f (PlaneContract.displacement D x) ∂[Bmul; μ]) =
    2 * ∫ᵛ y, f y ∂[Bmul; p180PairPush D μ]
  rw [p180PairPush, vectorIntegral_smul_complexMeasure _ _ _ hf.measurable hPush,
    VectorMeasure.integral_map (B := Bmul) (measurable_displacement D)
      hf.aestronglyMeasurable hPull]
  ring

/-- The scalar clause of the selected receiver gives the fixed-shell period
limit on paired Ward profiles. The pushforward reverses the two-source
Taylor factor when the shell is tested as a mixed derivative. -/
theorem packet8PairPeriodLimit_of_receiverScalarExit
    {D : AdaptedInfraredCutoffData} {g ρ r : ℝ}
    {c : Fin 3 → Bool → ℂ} {V : PlaneContract.State} (hrρ : r ≤ ρ)
    (hExit : ∀ a : PlaneContract.Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
      let J := PlaneContract.coupled c a
      Packet9PlaneShellLimits D g J ∧
      ∀ j, let μ := V j 0 2 Fin.elim0
        (∀ col, IsFiniteMeasure (μ col).variation) ∧
        packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
          ∑ col : PlaneContract.Colour, ∫ᵛ x,
            (∫ z : Pl, a 0 (col 0) (z + PlaneContract.displacement D x) * a 1 (col 1) z)
            ∂[Bmul; μ col])
    (j : ℕ) (i t : Fin 3) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(Pl, ℂ))
    (ht : Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂) :
    Tendsto (packet9ShellScalarAt D g (packet8CoupledProfiles (c i) (c t) J₁ J₂) j) atTop
      (𝓝 (2 * ∫ᵛ y, (∫ z, J₁ (z + y) * J₂ z)
        ∂[Bmul; p180PairPush D (V j 0 2 Fin.elim0 ![i,t])])) := by
  let a : PlaneContract.Profiles 2 := ![Pi.single i J₁, Pi.single t J₂]
  obtain ⟨hLimit, hExit⟩ := hExit a (ward_single_colour_band hrρ ht i t)
  obtain ⟨hfin, hshell⟩ := hExit j
  have := hfin ![i,t]
  rw [← coupled_pi_single c i t J₁ J₂]
  have hzero (col : PlaneContract.Colour) (hc : col ≠ ![i,t]) :
      (∫ᵛ x, (∫ z : Pl, a 0 (col 0) (z + PlaneContract.displacement D x) * a 1 (col 1) z)
        ∂[Bmul; V j 0 2 Fin.elim0 col]) = 0 := by
    have hne : col 0 ≠ i ∨ col 1 ≠ t := by
      by_contra! h
      apply hc
      funext k
      fin_cases k
      · exact h.1
      · exact h.2
    have hf : (fun x => ∫ z : Pl,
        a 0 (col 0) (z + PlaneContract.displacement D x) * a 1 (col 1) z) = fun _ => 0 := by
      funext x
      rcases hne with h | h <;> simp [a, Pi.single_apply, h]
    rw [hf]
    exact VectorMeasure.integral_zero
  rw [Finset.sum_eq_single (![i,t] : PlaneContract.Colour) (fun col _ hc => hzero col hc)
    (fun h => (h (Finset.mem_univ _)).elim)] at hshell
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same] at hshell
  rw [receiver_pairPush_integral] at hshell
  rw [← hshell]
  exact hLimit j

/-- Pass from the fixed-period cutoff limit to the large-period tested
pair limit. Positivity and cutoff convergence are required eventually,
which is enough for the iterated limit. -/
theorem packet8PairUVFirstLimit_of_fixedPeriod_and_pairPeriod
    {D : AdaptedInfraredCutoffData} {g : ℝ}
    {J : Fin 2 → Bool → 𝓢(Pl, ℂ)} {j : ℕ} {a : ℂ}
    (hUV : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => gmt20MixedDerivative
        (shell ⟨D,L,hL,N⟩ g (packet9BareProfileFourier J (packet9InitialDensity D g)) j))
        atTop (𝓝 (packet9ShellScalarAt D g J j L)))
    (hPeriod : Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 a)) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      limUnder atTop (fun N : ℕ => gmt20MixedDerivative
        (shell ⟨D,L,hL,N⟩ g (packet9BareProfileFourier J (packet9InitialDensity D g)) j))
      else 0) atTop (𝓝 a) := by
  apply hPeriod.congr'
  filter_upwards [hUV, eventually_gt_atTop (0 : ℝ)] with L h hL
  rw [dite_eq_left hL, (h hL).limUnder_eq]

/-- The receiver's scalar exit and the signed Fourier comparison on its
own pair measure give the Route B scalar test identity. -/
theorem packet8F54PlaneIdentity_of_receiverScalarExit_and_fullReadout
    {D : AdaptedInfraredCutoffData} {g ρ r : ℝ}
    {c : Fin 3 → Bool → ℂ} {V : PlaneContract.State} {K : Packet3.KernelChart}
    (hrρ : r ≤ ρ) (v : ℂ) (X : Packet3.Item5PrescribedExpansion K)
    (hExit : ∀ a : PlaneContract.Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
      let J := PlaneContract.coupled c a
      Packet9PlaneShellLimits D g J ∧
      ∀ j, let μ := V j 0 2 Fin.elim0
        (∀ col, IsFiniteMeasure (μ col).variation) ∧
        packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
          ∑ col : PlaneContract.Colour, ∫ᵛ x,
            (∫ z : Pl, a 0 (col 0) (z + PlaneContract.displacement D x) * a 1 (col 1) z)
            ∂[Bmul; μ col])
    (hRead : P180FullReadout D V r (p180Item5Plane v X)) :
    Packet8F54PlaneIdentity D g r c v X := by
  have hZero : ∀ h, Packet9SourceBandTest ρ ((0 : PlaneContract.Profiles 2) h) := by
    intro h t
    have hz : 𝓕 (((0 : PlaneContract.Profiles 2) h t : 𝓢(Pl, ℂ)) : Pl → ℂ) = 0 := by
      ext x
      simp [Real.fourier_eq]
    rw [hz]
    simpa using HasCompactSupport.zero
  have hfin (j : ℕ) (col : PlaneContract.Colour) :
      IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation :=
    ((hExit 0 hZero).2 j).1 col
  exact packet8F54PlaneIdentity_of_pairPeriodLimit_and_fullReadout v X hfin
    (packet8PairPeriodLimit_of_receiverScalarExit hrρ hExit) hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
