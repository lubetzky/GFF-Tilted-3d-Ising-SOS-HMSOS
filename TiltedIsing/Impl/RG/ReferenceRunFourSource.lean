-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInputs
public import TiltedIsing.Impl.RG.FourSourceCalculus
import Mathlib.Tactic

/-!
# The coupled sourced run is the four-source run composed with a linear map

Finite-torus identities (all PROVEN from the definitions of `SignedReferenceShells.lean`,
no limit and no analytic input). The sourced weight `gmt20SignedUVWeight` depends on the formal
sources `t` and on the profile data `Jhat` only through `gmt20SignedUVSourceTerm`, and every later
object (`gmt20SignedUVPotential`, `gmt20SignedUVScalar`, `gmt20SignedPotential`,
`gmt20SignedShellScalar`) depends on `(Jhat, t)` only through the weight. Hence a linear change of
sources that preserves the source term preserves all of them (`gmt20Signed*_congr_source`).
For the coupled profile pair `packet8CoupledProfiles a₁ a₂ J₁ J₂` (source `i` carries `a_i(ω) J_i`
in the chirality slot `ω`) the source term is `∑_{(i,ω)} (t_i a_i(ω)) ∑_{a,d} Ĵ_{i,ω} ⋯`, i.e. the
source term of the four-source family `packet8FourProfiles J₁ J₂` (source `(i,ω)` carries `J_i` in
the chirality slot `ω` only) at `packet8FourSourceMap a₁ a₂ t`
(`packet8_sourceTerm_coupled`), so the scalar shells and the ultraviolet scalar of the coupled run
are those of the four-source run composed with `packet8FourSourceMap a₁ a₂`
(`packet8SignedShellScalar_coupled`, `packet8SignedUVScalar_coupled`).
-/

@[expose] public section

open Filter
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference

noncomputable section

/-! ### Dependence on the sources only through the source term -/

section Generic

variable (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) {m m' : ℕ}
  {Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ} {Jhat' : Fin m' → ℤˣ → ℝ × ℝ → ℂ}
  (A : (Fin m → ℂ) → (Fin m' → ℂ)) (hA0 : A 0 = 0)
  (hA : ∀ (L : ℝ) (N : ℤ) (t : Fin m → ℂ),
    gmt20SignedUVSourceTerm P χUV L N Jhat t = gmt20SignedUVSourceTerm P χUV L N Jhat' (A t))

include hA in
theorem gmt20SignedUVWeight_congr_source (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (L : ℝ)
    (N : ℤ) (t : Fin m → ℂ) :
    gmt20SignedUVWeight P χUV c v u Jhat L N t = gmt20SignedUVWeight P χUV c v u Jhat' L N (A t) := by
  unfold gmt20SignedUVWeight
  rw [hA]

include hA in
theorem gmt20SignedUVPotential_congr_source (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (L : ℝ)
    (t : Fin m → ℂ) :
    gmt20SignedUVPotential P χUV c v u Jhat L t = gmt20SignedUVPotential P χUV c v u Jhat' L (A t) := by
  unfold gmt20SignedUVPotential
  simp only [gmt20SignedUVWeight_congr_source P χUV A hA]

include hA hA0 in
theorem gmt20SignedUVScalar_congr_source (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (L : ℝ)
    (t : Fin m → ℂ) :
    gmt20SignedUVScalar P χUV c v u Jhat L t = gmt20SignedUVScalar P χUV c v u Jhat' L (A t) := by
  unfold gmt20SignedUVScalar
  simp only [gmt20SignedUVWeight_congr_source P χUV A hA, hA0]

include hA in
theorem gmt20SignedPotential_congr_source (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (z : ℕ → ℂ)
    (j : ℕ) (L : ℝ) (t : Fin m → ℂ) :
    gmt20SignedPotential P χUV c v u z Jhat j L t =
      gmt20SignedPotential P χUV c v u z Jhat' j L (A t) := by
  induction j generalizing L t with
  | zero => exact gmt20SignedUVPotential_congr_source P χUV A hA c v u L t
  | succ j ih => simp only [gmt20SignedPotential, ih]

include hA hA0 in
theorem gmt20SignedShellScalar_congr_source (c : ℝ) (v : GMT20NativePotential) (u : ℂ)
    (z : ℕ → ℂ) (j : ℕ) (L : ℝ) (t : Fin m → ℂ) :
    gmt20SignedShellScalar P χUV c v u z Jhat j L t =
      gmt20SignedShellScalar P χUV c v u z Jhat' j L (A t) := by
  unfold gmt20SignedShellScalar
  simp only [gmt20SignedPotential_congr_source P χUV A hA, hA0]

end Generic

/-! ### Linearity of the profile insertion in the profile data -/

theorem gmt20NativeProfileInsertion_lin (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) (α β : ℂ) (J₁ J₂ : ℤˣ → ℝ × ℝ → ℂ) :
    gmt20NativeProfileInsertion P χUV L N (fun w k => α * J₁ w k + β * J₂ w k) =
      α • gmt20NativeProfileInsertion P χUV L N J₁ +
        β • gmt20NativeProfileInsertion P χUV L N J₂ := by
  unfold gmt20NativeProfileInsertion
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
  rw [smul_comm ((P.Z : ℂ) * (L : ℂ) ^ 4)⁻¹ α, smul_comm ((P.Z : ℂ) * (L : ℂ) ^ 4)⁻¹ β]

/-! ### The four-source family -/

/-- The four labelled sources: `(i, ω) ↦` the profile `J_i` in the chirality slot `ω` and `0` in
the other slot; the order is `(1,+), (1,−), (2,+), (2,−)` (`Bool`: `true = +`). -/
def packet8FourProfiles (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) :
    Fin 4 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
  ![fun ω => if ω = true then J₁ else 0, fun ω => if ω = false then J₁ else 0,
    fun ω => if ω = true then J₂ else 0, fun ω => if ω = false then J₂ else 0]

/-- The bare Fourier data `n_w⁻¹ Ĵ(k)` of a profile in the chirality slot `w`
(`packet9BareProfileFourier` at one source). -/
def packet8ProfileBase (J : 𝓢(ReferenceSamplingPlane, ℂ)) (n : ℤˣ → ℂ) (w : ℤˣ) (k : ℝ × ℝ) : ℂ :=
  (n w)⁻¹ * 𝓕 (J : ReferenceSamplingPlane → ℂ)
    ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![k.1, k.2] : ReferenceSamplingPlane))

theorem packet8ProfileBase_smul (a : ℂ) (J : 𝓢(ReferenceSamplingPlane, ℂ)) (n : ℤˣ → ℂ) (w : ℤˣ)
    (k : ℝ × ℝ) : packet8ProfileBase (a • J) n w k = a * packet8ProfileBase J n w k := by
  have hcoe : (((a • J : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ)) =
      a • (J : ReferenceSamplingPlane → ℂ) := rfl
  have hF : 𝓕 (a • (J : ReferenceSamplingPlane → ℂ)) = a • 𝓕 (J : ReferenceSamplingPlane → ℂ) := by
    rw [← hcoe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_smul]
    rfl
  simp only [packet8ProfileBase, hcoe, hF, Pi.smul_apply, smul_eq_mul]
  ring

theorem packet8ProfileBase_zero (n : ℤˣ → ℂ) (w : ℤˣ) (k : ℝ × ℝ) :
    packet8ProfileBase 0 n w k = 0 := by
  have hcoe : (((0 : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ)) = 0 := rfl
  have hF : 𝓕 (((0 : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ)) = 0 := by
    rw [← SchwartzMap.fourier_coe]
    have : (𝓕 (0 : 𝓢(ReferenceSamplingPlane, ℂ)) : 𝓢(ReferenceSamplingPlane, ℂ)) = 0 :=
      map_zero (SchwartzMap.fourierTransformCLM ℂ)
    rw [this]
    rfl
  show (n w)⁻¹ * 𝓕 (((0 : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ)) _ = 0
  rw [hF]
  simp

theorem packet9BareProfileFourier_coupled_zero (n : ℤˣ → ℂ) (a₁ a₂ : Bool → ℂ)
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (w : ℤˣ) (k : ℝ × ℝ) :
    packet9BareProfileFourier (packet8CoupledProfiles a₁ a₂ J₁ J₂) n 0 w k =
      a₁ (decide (w = 1)) * packet8ProfileBase J₁ n w k := by
  simp only [packet9BareProfileFourier, packet8CoupledProfiles, Matrix.cons_val_zero]
  exact packet8ProfileBase_smul _ _ _ _ _

theorem packet9BareProfileFourier_coupled_one (n : ℤˣ → ℂ) (a₁ a₂ : Bool → ℂ)
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (w : ℤˣ) (k : ℝ × ℝ) :
    packet9BareProfileFourier (packet8CoupledProfiles a₁ a₂ J₁ J₂) n 1 w k =
      a₂ (decide (w = 1)) * packet8ProfileBase J₂ n w k := by
  simp only [packet9BareProfileFourier, packet8CoupledProfiles, Matrix.cons_val_one]
  exact packet8ProfileBase_smul _ _ _ _ _

theorem packet9BareProfileFourier_four_zero (n : ℤˣ → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ))
    (w : ℤˣ) (k : ℝ × ℝ) :
    packet9BareProfileFourier (packet8FourProfiles J₁ J₂) n 0 w k =
      if decide (w = 1) = true then packet8ProfileBase J₁ n w k else 0 := by
  have e : packet8FourProfiles J₁ J₂ 0 = fun ω => if ω = true then J₁ else 0 := rfl
  simp only [packet9BareProfileFourier, e]
  by_cases h : decide (w = 1) = true
  · simp only [h]
    rfl
  · simp only [h]
    exact packet8ProfileBase_zero n w k

theorem packet9BareProfileFourier_four_one (n : ℤˣ → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ))
    (w : ℤˣ) (k : ℝ × ℝ) :
    packet9BareProfileFourier (packet8FourProfiles J₁ J₂) n 1 w k =
      if decide (w = 1) = false then packet8ProfileBase J₁ n w k else 0 := by
  have e : packet8FourProfiles J₁ J₂ 1 = fun ω => if ω = false then J₁ else 0 := rfl
  simp only [packet9BareProfileFourier, e]
  by_cases h : decide (w = 1) = false
  · simp only [h]
    rfl
  · simp only [h]
    exact packet8ProfileBase_zero n w k

theorem packet9BareProfileFourier_four_two (n : ℤˣ → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ))
    (w : ℤˣ) (k : ℝ × ℝ) :
    packet9BareProfileFourier (packet8FourProfiles J₁ J₂) n 2 w k =
      if decide (w = 1) = true then packet8ProfileBase J₂ n w k else 0 := by
  have e : packet8FourProfiles J₁ J₂ 2 = fun ω => if ω = true then J₂ else 0 := rfl
  simp only [packet9BareProfileFourier, e]
  by_cases h : decide (w = 1) = true
  · simp only [h]
    rfl
  · simp only [h]
    exact packet8ProfileBase_zero n w k

theorem packet9BareProfileFourier_four_three (n : ℤˣ → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ))
    (w : ℤˣ) (k : ℝ × ℝ) :
    packet9BareProfileFourier (packet8FourProfiles J₁ J₂) n 3 w k =
      if decide (w = 1) = false then packet8ProfileBase J₂ n w k else 0 := by
  have e : packet8FourProfiles J₁ J₂ 3 = fun ω => if ω = false then J₂ else 0 := rfl
  simp only [packet9BareProfileFourier, e]
  by_cases h : decide (w = 1) = false
  · simp only [h]
    rfl
  · simp only [h]
    exact packet8ProfileBase_zero n w k

/-- The source term of the coupled run is the source term of the four-source run at
`packet8FourSourceMap a₁ a₂ t`. -/
theorem packet8_sourceTerm_coupled (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (n : ℤˣ → ℂ) (a₁ a₂ : Bool → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) (N : ℤ)
    (t : Fin 2 → ℂ) :
    gmt20SignedUVSourceTerm P χUV L N
        (packet9BareProfileFourier (packet8CoupledProfiles a₁ a₂ J₁ J₂) n) t =
      gmt20SignedUVSourceTerm P χUV L N (packet9BareProfileFourier (packet8FourProfiles J₁ J₂) n)
        (packet8FourSourceMap a₁ a₂ t) := by
  have h0 : packet9BareProfileFourier (packet8CoupledProfiles a₁ a₂ J₁ J₂) n 0 =
      fun w k => a₁ true * packet9BareProfileFourier (packet8FourProfiles J₁ J₂) n 0 w k +
        a₁ false * packet9BareProfileFourier (packet8FourProfiles J₁ J₂) n 1 w k := by
    funext w k
    rw [packet9BareProfileFourier_coupled_zero, packet9BareProfileFourier_four_zero,
      packet9BareProfileFourier_four_one]
    cases decide (w = 1) <;> simp
  have h1 : packet9BareProfileFourier (packet8CoupledProfiles a₁ a₂ J₁ J₂) n 1 =
      fun w k => a₂ true * packet9BareProfileFourier (packet8FourProfiles J₁ J₂) n 2 w k +
        a₂ false * packet9BareProfileFourier (packet8FourProfiles J₁ J₂) n 3 w k := by
    funext w k
    rw [packet9BareProfileFourier_coupled_one, packet9BareProfileFourier_four_two,
      packet9BareProfileFourier_four_three]
    cases decide (w = 1) <;> simp
  have e0 : packet8FourSourceMap a₁ a₂ t 0 = t 0 * a₁ true := rfl
  have e1 : packet8FourSourceMap a₁ a₂ t 1 = t 0 * a₁ false := rfl
  have e2 : packet8FourSourceMap a₁ a₂ t 2 = t 1 * a₂ true := rfl
  have e3 : packet8FourSourceMap a₁ a₂ t 3 = t 1 * a₂ false := rfl
  unfold gmt20SignedUVSourceTerm
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, e0, e1, e2, e3, h0, h1,
    gmt20NativeProfileInsertion_lin]
  module

/-! ### The scalar objects at the native run -/

/-- The finite-torus scalar shell `ΔS_j(t)` of the native signed reference recursion of `D` at the
coupling `g` for the profile list `J` (the function whose mixed derivative and `L → ∞` limit are
`packet9PlaneShell D g J j`). -/
def packet8SignedShellScalar (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (L : ℝ) (t : Fin m → ℂ) : ℂ :=
  gmt20SignedShellScalar (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
    packet7Gaussian (g : ℂ)
    (gmt20NativeScalarRatios (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
      packet7Gaussian (g : ℂ))
    (packet9BareProfileFourier J (packet9InitialDensity D g)) j L t

/-- The finite-torus ultraviolet scalar `S_UV(t)` of the native run (the function whose mixed
derivative and `L → ∞` limit are `packet9PlaneUVScalar D g J`). -/
def packet8SignedUVScalar (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) (t : Fin m → ℂ) : ℂ :=
  gmt20SignedUVScalar (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
    packet7Gaussian (g : ℂ) (packet9BareProfileFourier J (packet9InitialDensity D g)) L t

theorem packet9PlaneShell_eq_limUnder_fourSource
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) :
    packet9PlaneShell D g J j =
      limUnder atTop fun L : ℝ =>
        gmt20MixedDerivative fun t => packet8SignedShellScalar D g J j L t := rfl

theorem packet9PlaneUVScalar_eq_limUnder_fourSource
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    packet9PlaneUVScalar D g J =
      limUnder atTop fun L : ℝ =>
        gmt20MixedDerivative fun t => packet8SignedUVScalar D g J L t := rfl

/-- The coupled scalar shell is the four-source scalar shell composed with the linear map
`packet8FourSourceMap a₁ a₂`. -/
theorem packet8SignedShellScalar_coupled (D : AdaptedInfraredCutoffData) (g : ℝ)
    (a₁ a₂ : Bool → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (L : ℝ) (t : Fin 2 → ℂ) :
    packet8SignedShellScalar D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) j L t =
      packet8SignedShellScalar D g (packet8FourProfiles J₁ J₂) j L
        (packet8FourSourceMap a₁ a₂ t) := by
  unfold packet8SignedShellScalar
  exact gmt20SignedShellScalar_congr_source _ _ (packet8FourSourceMap a₁ a₂) (map_zero _)
    (fun L N t => packet8_sourceTerm_coupled _ _ _ a₁ a₂ J₁ J₂ L N t) _ _ _ _ _ _ _

/-- The coupled ultraviolet scalar is the four-source ultraviolet scalar composed with the linear
map `packet8FourSourceMap a₁ a₂`. -/
theorem packet8SignedUVScalar_coupled (D : AdaptedInfraredCutoffData) (g : ℝ)
    (a₁ a₂ : Bool → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) (t : Fin 2 → ℂ) :
    packet8SignedUVScalar D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) L t =
      packet8SignedUVScalar D g (packet8FourProfiles J₁ J₂) L (packet8FourSourceMap a₁ a₂ t) := by
  unfold packet8SignedUVScalar
  exact gmt20SignedUVScalar_congr_source _ _ (packet8FourSourceMap a₁ a₂) (map_zero _)
    (fun L N t => packet8_sourceTerm_coupled _ _ _ a₁ a₂ J₁ J₂ L N t) _ _ _ _ _

end

end TiltedIsing.Impl.RG.Weak51

