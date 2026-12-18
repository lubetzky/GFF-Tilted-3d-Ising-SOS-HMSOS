-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistory
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import TiltedIsing.Impl.RG.RenormalizedTreeCutoffMatching
import Mathlib.Tactic

/-! # Finite-window UV-first producer interfaces -/

@[expose] public section

open Filter
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The shell clause controls all sufficiently large periods. This conditional adapter
isolates the additional bounded-period analyticity needed by the current all-period
`Packet9ShellAnalytic` field of `Packet9FiniteWindowViaUVAt`. -/
theorem packet9ShellAnalytic_of_eventual_and_boundedPeriod
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hEventual : ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
      AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0)
    (hBounded : ∀ (j : ℕ) (L₀ : ℝ),
      (∀ L, L₀ ≤ L → AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0) →
      ∀ L, L ≤ L₀ → 8 ≤ packet9TorusSize D L 0 →
        AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0) :
    Packet9ShellAnalytic D g J := by
  intro L hL j
  obtain ⟨L₀, hL₀⟩ := (eventually_atTop.1 (hEventual j))
  by_cases hlarge : L₀ ≤ L
  · exact hL₀ L hlarge
  · exact hBounded j L₀ hL₀ L (le_of_not_ge hlarge) hL

/-- If a fixed shell has its UV-first limits, the ratio limit, the shell limit, and a vanishing
comparison error, then its finite-window sequence satisfies the exact two-stage `ViaUV` clause.
The shell index `j+1` suffices for every comparison window `H > j`. -/
theorem viaUV_of_fixedShell {D : AdaptedInfraredCutoffData} {j H : ℕ} (hj : j < H)
    {v : (L : ℝ) → 0 < L → ℕ → ℂ} {p : ℂ} {a : ℝ → ℂ}
    (hM : ∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
      Tendsto (v L h) atTop (𝓝 (a L))) (hL : Tendsto a atTop (𝓝 p)) :
    ViaUV D H v p := by
  let f := fun L : ℝ => if h : 0 < L then v L h else fun _ => 0
  have key (L : ℝ) (h : 0 < L) (hs : 8 ≤ packet9TorusSize D L H) :
      Tendsto (f L) atTop (𝓝 (a L)) := by
    rw [show f L = v L h from dif_pos h]
    exact hM L h (hs.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (renormalizedInfraredScale_antitone D.shell hj) h.le)
      (Real.sqrt_nonneg _)))
  constructor
  · intro L hs
    by_cases h : 0 < L
    · exact (key L h hs).limUnder_eq.symm ▸ key L h hs
    · have ht : Tendsto (f L) atTop (𝓝 0) := by
        rw [show f L = (fun _ => 0) from dif_neg h]
        exact tendsto_const_nhds
      exact ht.limUnder_eq.symm ▸ ht
  · apply hL.congr'
    have hr : 0 < infraredScale D.shell H := div_pos D.shell.dStar.property (by positivity)
    have hd := Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D)
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop
      (8 * Real.sqrt (referenceLatticeOrientedMatrix D).det / infraredScale D.shell H)]
      with L h hs
    exact (key L h ((le_div_iff₀ hd).2 ((div_le_iff₀ hr).1 hs))).limUnder_eq.symm

/-- The fixed-shell comparison data assemble the exact finite-window UV-first target. The
comparison keeps both inner limits explicit and derives the plane-shell limit from the vanishing
difference with the finite-period shell. -/
theorem finiteWindowViaUVAt_of_comparison (D : AdaptedInfraredCutoffData) (g : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (ha : Packet9ShellAnalytic D g J)
    (hc : ∀ j : ℕ, ∃ (Z S : ℝ → ℂ) (p : ℂ),
      (∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
        Tendsto (fun M => zAt ⟨D,L,h,M⟩ g j) atTop (𝓝 (Z L)) ∧
        Tendsto (fun M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ g
          (packet9BareProfileFourier J (packet9InitialDensity D g)) j)) atTop (𝓝 (S L))) ∧
      Tendsto Z atTop (𝓝 (nativeStepRatio D g j)) ∧ Tendsto S atTop (𝓝 p) ∧
      Tendsto (fun L => S L - packet9ShellScalarAt D g J j L) atTop (𝓝 0)) :
    Packet9FiniteWindowViaUVAt D g J := by
  choose Z S p hM hz hs he using hc
  have hp (j : ℕ) : Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (p j)) := by
    simpa only [sub_sub_cancel, sub_zero] using (hs j).sub (he j)
  have eq (j : ℕ) : packet9PlaneShell D g J j = p j :=
    (packet9PlaneShell_eq_limUnder D g J j).trans (hp j).limUnder_eq
  refine ⟨fun H => ⟨?_, ?_⟩, ha, fun j => (eq j).symm ▸ hp j⟩
  · exact fun j hj => viaUV_of_fixedShell hj (fun L h hL => (hM j L h hL).1) (hz j)
  · intro j hj
    rw [eq j]
    exact viaUV_of_fixedShell hj (fun L h hL => (hM j L h hL).2) (hs j)

/-- The existing plane-shell limit directly supplies the outer limit for the shell clause. The
remaining readouts are the fixed-period UV limits of `zAt` and of the finite-window shell. -/
theorem finiteWindowViaUVAt_of_shellReadouts (D : AdaptedInfraredCutoffData) (g : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (ha : Packet9ShellAnalytic D g J)
    (hPlane : Packet9PlaneShellLimits D g J)
    (hZ : ∀ j : ℕ, ∃ Z : ℝ → ℂ,
      (∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
        Tendsto (fun M => zAt ⟨D,L,h,M⟩ g j) atTop (𝓝 (Z L))) ∧
      Tendsto Z atTop (𝓝 (gmt20NativeScalarRatios (packet7C3Parameters D)
        packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian (g : ℂ) j)))
    (hShell : ∀ j : ℕ, ∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
      Tendsto (fun M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ g
        (packet9BareProfileFourier J (packet9InitialDensity D g)) j)) atTop
        (𝓝 (packet9ShellScalarAt D g J j L))) :
    Packet9FiniteWindowViaUVAt D g J := by
  refine ⟨fun H => ⟨?_, ?_⟩, ha, hPlane⟩
  · intro j hj
    obtain ⟨Z, hZM, hZL⟩ := hZ j
    exact viaUV_of_fixedShell hj (fun L h hL => hZM L h hL) hZL
  · intro j hj
    exact viaUV_of_fixedShell hj (hShell j) (hPlane j)

/-- Eventual analyticity plus the exact fixed-shell comparison data gives the finite-window
UV-first target once the bounded-period analytic range is supplied. -/
theorem packet9FiniteWindowViaUVAt_of_eventual_and_comparison
    (D : AdaptedInfraredCutoffData) (g₀ g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hg : |g| < g₀) (hm : 3 ≤ m)
    (hEventual : ∀ g : ℝ, |g| < g₀ → ∀ (m : ℕ)
      (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)), 3 ≤ m →
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
        AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0)
    (hBounded : ∀ (j : ℕ) (L₀ : ℝ),
      (∀ L, L₀ ≤ L → AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0) →
      ∀ L, L ≤ L₀ → 8 ≤ packet9TorusSize D L 0 →
        AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0)
    (hComparison : ∀ j : ℕ, ∃ (Z S : ℝ → ℂ) (p : ℂ),
      (∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
        Tendsto (fun M => zAt ⟨D,L,h,M⟩ g j) atTop (𝓝 (Z L)) ∧
        Tendsto (fun M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ g
          (packet9BareProfileFourier J (packet9InitialDensity D g)) j)) atTop (𝓝 (S L))) ∧
      Tendsto Z atTop (𝓝 (nativeStepRatio D g j)) ∧ Tendsto S atTop (𝓝 p) ∧
      Tendsto (fun L => S L - packet9ShellScalarAt D g J j L) atTop (𝓝 0)) :
    Packet9FiniteWindowViaUVAt D g J := by
  apply finiteWindowViaUVAt_of_comparison D g J
  · exact packet9ShellAnalytic_of_eventual_and_boundedPeriod D g J
      (hEventual g hg m J hm) hBounded
  · exact hComparison

/-- Shell analyticity and the fixed-shell readouts assemble the finite-window target once
analyticity is also known on the bounded set of periods admitted by the target. -/
theorem packet9FiniteWindowViaUVAt_of_eventual_and_shellReadouts
    (D : AdaptedInfraredCutoffData) (g₀ g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hg : |g| < g₀) (hm : 3 ≤ m)
    (hEventual : ∀ g : ℝ, |g| < g₀ → ∀ (m : ℕ)
      (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)), 3 ≤ m →
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
        AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0)
    (hBounded : ∀ (j : ℕ) (L₀ : ℝ),
      (∀ L, L₀ ≤ L → AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0) →
      ∀ L, L ≤ L₀ → 8 ≤ packet9TorusSize D L 0 →
        AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0)
    (hPlane : Packet9PlaneShellLimits D g J)
    (hZ : ∀ j : ℕ, ∃ Z : ℝ → ℂ,
      (∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
        Tendsto (fun M => zAt ⟨D,L,h,M⟩ g j) atTop (𝓝 (Z L))) ∧
      Tendsto Z atTop (𝓝 (gmt20NativeScalarRatios (packet7C3Parameters D)
        packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian (g : ℂ) j)))
    (hShell : ∀ j : ℕ, ∀ L (h : 0 < L), 8 ≤ packet9TorusSize D L (j+1) →
      Tendsto (fun M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ g
        (packet9BareProfileFourier J (packet9InitialDensity D g)) j)) atTop
        (𝓝 (packet9ShellScalarAt D g J j L))) :
    Packet9FiniteWindowViaUVAt D g J := by
  apply finiteWindowViaUVAt_of_shellReadouts D g J
  · exact packet9ShellAnalytic_of_eventual_and_boundedPeriod D g J
      (hEventual g hg m J hm) hBounded
  · exact hPlane
  · exact hZ
  · exact hShell

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
