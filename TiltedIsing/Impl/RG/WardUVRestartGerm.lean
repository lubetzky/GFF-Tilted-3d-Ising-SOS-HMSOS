-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardCoordinateDerivatives
public import TiltedIsing.Impl.RG.UVSchwartzGermCompact
public import TiltedIsing.Impl.Reference.C3WardAbsorbed
import TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse

/-! # Normalization of the signed ultraviolet Ward action -/

public section

open Filter Set
open scoped ENNReal NNReal Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock Packet7R1 GMT20Parameters

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

private local instance wardRestartComplete (m : ℕ) : CompleteSpace (Alg m) :=
  firstSourceFiniteAlgebra_complete (Alg m)

private theorem wardCoord_sum_basis {m : ℕ} (f : Finset (Fin (4 * m)) → ℂ)
    (S : Finset (Fin (4 * m))) :
    (basis m).coord S (∑ T, f T • basis m T) = f S := by
  classical
  rw [map_sum, Finset.sum_eq_single S]
  · simp [Module.Basis.coord_apply]
  · intro T _ hT
    simp [Module.Basis.coord_apply, Ne.symm hT]
  · simp

/-- The compact UV disc supplies the full signed action germ, with its
empty coordinate zero near zero source. The coupling radius is fixed
before the width, the period and the list of source profiles. -/
theorem packet8WardUV_retainedGerm_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hSmooth : Packet9UVCompactSmoothedPairBound (Icc lo hi) (fun _ h => hlo.trans_le h.1)) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      let c := packet7InitialRadius D
      let P := packet7C3Parameters D
      ∀ {L : ℝ}, 0 < L → 1 ≤ (c / 2) * L →
      ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
        (cal : ℤˣ → ℂ) (g : ℂ), ‖g‖₊ < R →
      let V := gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g
        (packet9BareProfileFourier J cal) L
      AnalyticAt ℂ V 0 ∧ ∀ᶠ t in 𝓝 (0 : Fin m → ℂ), scalarPart (V t) = 0 := by
  obtain ⟨R, hR, H⟩ :=
    packet9UV_schwartz_retainedJointGerm_on_compact_of_smoothedPairing hlo hd₀ ε hε hsmall hSmooth
  refine ⟨R, hR, ?_⟩
  intro D hWidth hDisc c P L hL hSide m J cal g hg V
  obtain ⟨δ, hδ, hVac, hBall⟩ := H D hWidth hDisc hL hSide J cal
  let E := ℂ × (Fin m → ℂ)
  let x : E := (g, 0)
  let T : (Fin m → ℂ) →L[ℂ] E :=
    (0 : (Fin m → ℂ) →L[ℂ] ℂ).prod ((δ : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)
  let a (t : Fin m → ℂ) := x + T t
  have ha : AnalyticAt ℂ a 0 := analyticAt_const.add (T.analyticAt 0)
  have hax : a 0 ∈ Metric.eball (0 : E) (R : ℝ≥0∞) := by
    change x + T 0 ∈ _
    rw [map_zero, add_zero, mem_eball_zero_iff, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
    change ‖(g, (0 : Fin m → ℂ))‖₊ < R
    rwa [Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
  have ha₁ (t : Fin m → ℂ) : (a t).1 = g := add_zero g
  have ha₂ (t : Fin m → ℂ) : (δ : ℂ) • (a t).2 = t := by
    change (δ : ℂ) • ((0 : Fin m → ℂ) + (δ : ℂ)⁻¹ • t) = t
    rw [zero_add, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hδ.ne'), one_smul]
  have hcoord (S : Finset (Fin (4 * irDim c L))) (t : Fin m → ℂ) :
      (basis _).coord S (V t) = limUnder atTop (fun N : ℤ =>
        (basis _).coord S (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c
          packet7Gaussian g (packet9BareProfileFourier J cal) L N t))) := wardCoord_sum_basis _ S
  have hScalar : ∀ᶠ t in 𝓝 (0 : Fin m → ℂ), scalarPart (V t) = 0 := by
    filter_upwards [ha.continuousAt.eventually_mem (Metric.isOpen_eball.mem_nhds hax)] with t ht
    change (basis _).coord ∅ (V t) = 0
    rw [hcoord]
    apply Tendsto.limUnder_eq
    apply (tendsto_const_nhds (x := (0 : ℂ))).congr'
    filter_upwards [hVac] with N hN
    have h := hN (a t) ht
    change scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
      (a t).1 (packet9BareProfileFourier J cal) L N ((δ : ℂ) • (a t).2)) ≠ 0 at h
    rw [ha₁, ha₂] at h
    exact (scalarPart_logNormalized h).symm
  refine ⟨?_, hScalar⟩
  have hV : V = fun t => ∑ S, (basis (irDim c L)).coord S (V t) • basis (irDim c L) S :=
    funext fun t => ((basis _).sum_repr (V t)).symm
  rw [hV]
  apply Finset.analyticAt_fun_sum
  intro S _
  let K := (Algebra.linearMap ℂ (Alg (irDim c L))).toContinuousLinearMap
  have hS : AnalyticAt ℂ (fun t => (basis (irDim c L)).coord S (V t)) 0 := by
    by_cases hs : S = ∅
    · subst S
      exact (analyticAt_const (v := (0 : ℂ))).congr (hScalar.mono fun _ ht => ht.symm)
    · obtain ⟨p, hp⟩ := hBall S (Finset.nonempty_iff_ne_empty.mpr hs)
      apply ((hp.analyticAt_of_mem hax).comp ha).congr
      exact Eventually.of_forall fun t => by
        simp only [Function.comp_apply, ha₁, ha₂]
        exact (hcoord S t).symm
  simp only [Algebra.smul_def]
  exact ((K.analyticAt _).comp hS).fun_mul analyticAt_const

end TiltedIsing.Impl.RG.Weak51
