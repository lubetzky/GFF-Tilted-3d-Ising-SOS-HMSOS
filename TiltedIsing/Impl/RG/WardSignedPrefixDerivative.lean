-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsorbedGerm
public import TiltedIsing.Impl.RG.WardSignedShellParity
public import TiltedIsing.Impl.RG.WardMixedDerivative
public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse

/-! # Signed derivative transport through a fixed Ward prefix -/

public section

open Filter
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock Packet7R1 GMT20Parameters

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

private local instance prefixComplete (m : ℕ) : CompleteSpace (Alg m) :=
  firstSourceFiniteAlgebra_complete (Alg m)

/-- The Ward recursion gives the mixed derivative of the actual signed
scalar shell, starting from the three derivatives of the signed UV action.
The ordinary receiving vacuum is required through the specified shell. -/
theorem packet8Ward_signedShell_eq_of_uvDerivatives
    (D : AdaptedInfraredCutoffData) (g : ℝ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (a b : Bool) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let z := gmt20NativeScalarRatios P packet7C3UVProfile c packet7Gaussian (g : ℂ)
    let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let V k := gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) z F k L
    let f₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
    let f₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
    let A := packet7C3WardAbsorbedMarks D (g : ℂ) L
      (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
    AnalyticAt ℂ (V 0) 0 →
    (∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ), scalarPart (V 0 t) = 0) →
    HasDerivAt (fun s => V 0 ![s, 0]) (A 0).1 0 →
    HasDerivAt (fun t => V 0 ![0, t]) (A 0).2.1 0 →
    HasDerivAt (fun t => deriv (fun s => V 0 ![s, t]) 0) (A 0).2.2 0 →
    (∀ k ≤ j, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
    AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0 →
    packet9ShellScalarAt D g J j L =
      packet7C3WardTestedShellScalar D (g : ℂ) L
        (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂ j := by
  intro P c z J F V f₁ f₂ A hUV hScalar hL₀ hR₀ hM₀ hVac hAnalytic
  let e₁ : Fin 2 → ℂ := Pi.single 0 1
  let e₂ : Fin 2 → ℂ := Pi.single 1 1
  have hvec (s t : ℂ) : s • e₁ + t • e₂ = ![s, t] := by
    ext i
    fin_cases i <;> simp [e₁, e₂]
  have hLine (t : ℂ) : HasDerivAt (fun s : ℂ => s • e₁ + t • e₂) e₁ 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℂ)).smul_const e₁).add_const (t • e₂)
  have hVert : Tendsto (fun t : ℂ => t • e₂) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℂ => t • e₂) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (h.continuousAt (x := (0 : ℂ))).tendsto
  have hStep (k : ℕ) (hk : k ≤ j)
      (hV : AnalyticAt ℂ (V k) 0)
      (hs : ∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ), scalarPart (V k t) = 0)
      (hLk : HasDerivAt (fun s => V k ![s, 0]) (A k).1 0)
      (hRk : HasDerivAt (fun t => V k ![0, t]) (A k).2.1 0)
      (hMk : HasDerivAt (fun t => deriv (fun s => V k ![s, t]) 0) (A k).2.2 0) :
      HasDerivAt (fun s => V (k + 1) ![s, 0]) (A (k + 1)).1 0 ∧
      HasDerivAt (fun t => V (k + 1) ![0, t]) (A (k + 1)).2.1 0 ∧
      HasDerivAt (fun t => deriv (fun s => V (k + 1) ![s, t]) 0) (A (k + 1)).2.2 0 ∧
      deriv (fun t => deriv (fun s => packet9ShellScalarFun D g J k L ![s, t]) 0) 0 =
        packet7C3WardTestedShellScalar D (g : ℂ) L
          (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂ k := by
    let X (s t : ℂ) := V k ![s, t]
    have hEven (s t : ℂ) : Packet9ReferenceEven (X s t) :=
      packet8Ward_signedPotential_even D g hL a b J₁ J₂ ![s, t] k
    have hZero : X 0 0 =
        gmt20NativePotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) k L := by
      have h00 : (![0, 0] : Fin 2 → ℂ) = 0 := by
        ext i
        fin_cases i <;> rfl
      change V k ![0, 0] = _
      rw [h00]
      exact gmt20SignedPotential_zero P packet7C3UVProfile c packet7Gaussian (g : ℂ) F k L
    have hLeft : ∀ᶠ t : ℂ in 𝓝 0,
        HasDerivAt (fun s => X s t) (deriv (fun s => X s t) 0) 0 := by
      filter_upwards [hVert.eventually hV.eventually_analyticAt] with t ht
      have hd := ht.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hLine t) (by simp)
      have hd' : HasDerivAt (fun s => X s t) (fderiv ℂ (V k) (t • e₂) e₁) 0 := by
        have he : ((V k) ∘ (fun s => s • e₁ + t • e₂)) = fun s => X s t :=
          funext fun s => congrArg (V k) (hvec s t)
        rw [he] at hd
        exact hd
      exact hd'.congr_deriv hd'.deriv.symm
    have hs' : ∀ᶠ t : ℂ in 𝓝 0, ∀ᶠ s : ℂ in 𝓝 0, scalarPart (X s t) = 0 := by
      obtain ⟨O, hO, hOpen, h₀⟩ := mem_nhds_iff.mp hs
      filter_upwards [hVert.eventually (hOpen.mem_nhds h₀)] with t ht
      have htline : Tendsto (fun s : ℂ => s • e₁ + t • e₂) (𝓝 0) (𝓝 (t • e₂)) := by
        simpa only [zero_smul, zero_add] using (hLine t).continuousAt.tendsto
      exact (htline.eventually (hOpen.mem_nhds ht)).mono fun s hs' => hO (hvec s t ▸ hs')
    have H := packet8WardAbsorbed_derivatives_of_incoming D (g : ℂ) L k X
      (fun t => deriv (fun s => X s t) 0) (A k).2.1 (A k).2.2 hZero hEven hs' hLeft
      hRk hMk (hVac k hk)
    have hl : deriv (fun s => X s 0) 0 = (A k).1 := hLk.deriv
    have hTriple : ((A k).1, (A k).2.1, (A k).2.2) = A k := by
      cases A k
      rfl
    have hRatio : nativeStepRatio D (g : ℂ) k = z k := rfl
    simp only [hl, hTriple, hRatio] at H
    obtain ⟨H₁, H₂, H₃, H₄⟩ := H
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [V, gmt20SignedPotential, A, packet7C3WardAbsorbedMarks, X] using H₁
    · simpa only [V, gmt20SignedPotential, A, packet7C3WardAbsorbedMarks, X] using H₂
    · simpa only [V, gmt20SignedPotential, A, packet7C3WardAbsorbedMarks, X] using H₃
    · have h00 : (![0, 0] : Fin 2 → ℂ) = 0 := by
        ext i
        fin_cases i <;> rfl
      simpa only [packet9ShellScalarFun, gmt20SignedShellScalar, packet7C3WardTestedShellScalar,
        X, h00, V, A, P, c, z, F] using H₄
  have hPrefix : ∀ k ≤ j,
      AnalyticAt ℂ (V k) 0 ∧ (∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ), scalarPart (V k t) = 0) ∧
      HasDerivAt (fun s => V k ![s, 0]) (A k).1 0 ∧
      HasDerivAt (fun t => V k ![0, t]) (A k).2.1 0 ∧
      HasDerivAt (fun t => deriv (fun s => V k ![s, t]) 0) (A k).2.2 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨hUV, hScalar, hL₀, hR₀, hM₀⟩
    | succ k ih =>
      intro hk
      have hk' : k ≤ j := (Nat.le_succ k).trans hk
      obtain ⟨hV, hs, hLeft, hRight, hMixed⟩ := ih hk'
      have hv := hVac k hk'
      have hOrd := gmt20SignedPotential_zero P packet7C3UVProfile c packet7Gaussian (g : ℂ) F k L
      have hv' : scalarPart (partialWick (P.shellCovariance c L k (z k))
          (expTrunc (substitute (gmt20NativeShellInput P c L (z k) (V k 0))))) ≠ 0 := by
        change scalarPart (partialWick _ (expTrunc (substitute (gmt20NativeShellInput P c L (z k)
          (gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) z F k L 0))))) ≠ 0
        rw [hOrd]
        exact hv
      have hgerm := packet8WardAbsorbed_germ_of_analyticAt P c L (z k)
        (P.shellCovariance c L k (z k)) (V k) hV hv'
      obtain ⟨h₁, h₂, h₁₂, _⟩ := hStep k hk' hV hs hLeft hRight hMixed
      exact ⟨hgerm.1, hgerm.2, h₁, h₂, h₁₂⟩
  obtain ⟨hV, hs, hLeft, hRight, hMixed⟩ := hPrefix j le_rfl
  rw [packet9ShellScalarAt, packet8WardMixedDerivative_eq_of_contDiffAt hAnalytic.contDiffAt]
  exact (hStep j le_rfl hV hs hLeft hRight hMixed).2.2.2

end TiltedIsing.Impl.RG.Weak51
