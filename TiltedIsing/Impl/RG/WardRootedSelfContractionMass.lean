-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardNativeSelfContraction
public import TiltedIsing.Impl.RG.WardRootedCoordinateMass
public import TiltedIsing.Impl.RG.WardRootedUnaryMass
import TiltedIsing.Impl.RG.WardReceivingContractionMask
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import TiltedIsing.Impl.Reference.PositionTargetSupport
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TiltedIsing.Impl.RG.Packet3

private noncomputable def nativeSelfContractionLinear (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) : Field D L →ₗ[ℂ] Field D L :=
  let S := rescaleEven (m := irDim (packet7InitialRadius D) L) (nativeDivisor D g j)⁻¹
  (logInsertionLinear 1).comp ((partialWick (nativeReceivingCovariance D g L j)).comp
    ((substitute (m := irDim (packet7InitialRadius D) L)).toLinearMap.comp S)) - S

private theorem nativeSelfContractionLinear_apply (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (x : Field D L) :
    nativeSelfContractionLinear D g L j x = nativeSelfContraction D g L j x := by
  simp only [nativeSelfContractionLinear, LinearMap.sub_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, logInsertionLinear_apply, nativeSelfContraction]

private theorem selfContractionLinear_at_mask (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (z : Field D L) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    Q' (nativeSelfContractionLinear D g L j (Q z)) = Q' (nativeSelfContraction D g L j z) := by
  intro c Q Q'
  rw [nativeSelfContractionLinear_apply]
  have hId (k : Fin (4*irDim c L)) :
      (if blockMode k ∈ lowShellModes c L j then (1:ℂ) else 0) *
        (if blockMode k ∈ lowShellModes c L j then 1 else 0) =
      (if blockMode k ∈ lowShellModes c L j then 1 else 0) := by split <;> simp
  have hProj : Q (Q z) = Q z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using torus_apply_idempotent _ hId z
  exact (receivingContractions_eq_of_mask D g L j (Q z) z hProj).1

private theorem wardLinear_hasSum_of_coords {I : Type*} {n : ℕ}
    (f : Alg n →ₗ[ℂ] ℂ) (x : Alg n) (v : I → Alg n)
    (h : ∀ k, HasSum (fun i => (basis n).coord k (v i)) ((basis n).coord k x)) :
    HasSum (fun i => f (v i)) (f x) := by
  classical
  have hExpand (z : Alg n) :
      (∑ k, (basis _).coord k z * f (basis _ k)) = f z := by
    conv_rhs => rw [← (basis _).sum_repr z]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  simpa only [hExpand] using
    (hasSum_sum (s := (Finset.univ : Finset (Finset (Fin (4*n)))))
      (fun k _ => (h k).mul_right (f (basis _ k))))

private theorem wardHasSum_sigma_of_rows {I : Type*} {J : I → Type*}
    (f : (Σ l, J l) → ℂ) (p : I → ℂ) (z : ℂ) (hs : Summable f)
    (hFiber : ∀ l, (∑' k : J l, f ⟨l,k⟩) = p l) (hOuter : HasSum p z) :
    HasSum f z := by
  have ht := (hs.tsum_sigma' (fun l => hs.sigma_factor l)).trans
    ((tsum_congr hFiber).trans hOuter.tsum_eq)
  rw [← ht]
  exact hs.hasSum

private theorem wardRootedProjected_summable (D : AdaptedInfraredCutoffData)
    (L : ℝ) (j : ℕ) (κ ρ R : ℝ) [Fact (0 < R*((packet7InitialRadius D / 2)*L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) {I : Type*}
    (out : I → RootedWardWord)
    (hMass : (∑' p, rootedJetMass ((packet7InitialRadius D / 2)*L) κ ρ R
      (out p).directions (out p).coefficient) < ⊤) :
    let Q := nativeReceivingLowModeProjection (packet7InitialRadius D) L j
    let V (p : I) := rootedJetWord D L (out p).colors (out p).directions (out p).coefficient
    Summable (fun p => (basis _).coord u (Q (V p))) := by
  intro Q V
  have hNorm := rootedJetCoord_summable_of_mass D L κ ρ R hκ hρ hR u out hMass
  obtain ⟨m, -, hMu⟩ := coord_receivingProjection (packet7InitialRadius D) L j u
  apply Summable.of_norm
  have hReadOut (p : I) : ‖(basis _).coord u (Q (V p))‖ =
      ‖m‖ * ‖(basis _).coord u (V p)‖ := by
    have h := hMu (V p)
    change (basis _).coord u (Q (V p)) = _ at h
    rw [h, norm_mul]
  exact (hNorm.mul_left ‖m‖).congr (fun p => (hReadOut p).symm)

private theorem rootedSelfContraction_hasSum_of_rows (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (κ ρ R : ℝ)
    [Fact (0 < R * ((packet7InitialRadius D / 2)*L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    {I : Type*} {J : I → Type*} [∀ l, Fintype (J l)]
    (x : Field D L) (inw : I → RootedWardWord) (out : (Σ l, J l) → RootedWardWord) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    let v (l : I) := rootedJetWord D L (inw l).colors (inw l).directions (inw l).coefficient
    let V (p : Σ l, J l) := rootedJetWord D L (out p).colors (out p).directions (out p).coefficient
    (∀ u, HasSum (fun l => (basis _).coord u (Q (v l))) ((basis _).coord u (Q x))) →
    (∀ l, (∑ k : J l, V ⟨l,k⟩) = nativeSelfContraction D g L j (v l)) →
    (∑' p, rootedJetMass ((packet7InitialRadius D / 2)*L) κ ρ R
      (out p).directions (out p).coefficient) < ⊤ →
    ∀ u, HasSum (fun p => (basis _).coord u (Q' (V p)))
      ((basis _).coord u (Q' (nativeSelfContraction D g L j x))) := by
  intro c Q Q' v V hRead hFiber hMass u
  let test := (basis (irDim c L)).coord u
  let F := (test.comp Q'.toLinearMap).comp (nativeSelfContractionLinear D g L j)
  have hF (z : Field D L) : F (Q z) = test (Q' (nativeSelfContraction D g L j z)) := by
    simp only [F, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    exact congrArg test (selfContractionLinear_at_mask D g L j z)
  have hOuter : HasSum (fun l => test (Q' (nativeSelfContraction D g L j (v l))))
      (test (Q' (nativeSelfContraction D g L j x))) := by
    have h := wardLinear_hasSum_of_coords F (Q x) (fun l => Q (v l)) hRead
    simpa only [hF] using h
  have hFiber' (l : I) : (∑' K : J l, test (Q' (V ⟨l,K⟩))) =
      test (Q' (nativeSelfContraction D g L j (v l))) := by
    rw [tsum_fintype, ← map_sum, ← map_sum, hFiber]
  have hSum := wardRootedProjected_summable D L (j+1) κ ρ R hκ hρ hR u out hMass
  exact wardHasSum_sigma_of_rows _ _ _ hSum hFiber' hOuter

/-- The signed native self-contraction on a represented insertion has
the rooted unary mass reserve after the next receiving projection. -/
theorem selectedRootedSelfContraction_of_finiteMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ ≤ 1/201 →
      ∀ (L : ℝ), 0 < L → ∀ (hT : 0 < (packet7InitialRadius D / 2)*L)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ → ∀ (ρ : ℝ), 0 < ρ → Γ ≤ (((99/100)*ρ)/4)^2 →
      ∀ (x : Field D L) (A : ℝ≥0∞), A < ⊤ → RootedWardRepresented D L hT κ ρ j x A →
        RootedWardRepresented D L hT κ ρ (j+1) (nativeSelfContraction D g L j x)
          (ENNReal.ofReal (16*Γ/((99/100)*ρ)^2) * A) := by
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hBudget⟩ := selectedRootedProperUnary_mass_le P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D hz L hL hT κ hκ hcap ρ hρ hGram x A hA hx
  let c := packet7InitialRadius D
  let T := (c/2)*L
  let R := ((2 : ℝ)^j)⁻¹
  let R' := ((2 : ℝ)^(j+1))⁻¹
  have hR : 0 < R := by dsimp only [R]; positivity
  have hR' : R' = R/2 := by dsimp only [R', R]; rw [pow_succ, mul_inv]; ring
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let : Fact (0 < R'*T) := ⟨by rw [hR']; positivity⟩
  let ζ := (nativeDivisor D g j)⁻¹
  let M := ENNReal.ofReal (16*Γ/((99/100)*ρ)^2)
  obtain ⟨hScalar, I, w, hI, hRead, hMass⟩ := hx
  let : Countable I := hI
  let J (l : I) := NativePositionProperUnarySubset (w l).colors
  let row (l : I) (K : J l) :=
    K.val.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun _ => (w l).directions)
      (fun p : Fin (w l).sources => ⟨0,p⟩) (fun _ => (w l).coefficient) (fun _ => ζ) 1
  have hRows (l : I) : (∀ K : J l, IsFiniteMeasure (row l K).variation) ∧
      (∑' K : J l, rootedJetMass T κ ρ (R/2) (K.val.directions (fun _ => (w l).directions))
        (row l K)) ≤ M * rootedJetMass T κ ρ R (w l).directions (w l).coefficient := by
    have := (w l).finite_variation
    let : NeZero (w l).sources := ⟨(w l).hasSource.ne'⟩
    exact hBudget i g j hz L hL κ hκ hcap (w l).even (w l).colors
      (w l).directions (w l).directions_le (w l).coefficient ρ hρ hGram
  let out (p : Σ l, J l) : RootedWardWord :=
    { fields := p.2.val.degree
      sources := (w p.1).sources
      positive := p.2.val.degree_pos
      even := p.2.val.degree_even
      hasSource := (w p.1).hasSource
      colors := p.2.val.colors
      directions := p.2.val.directions (fun _ => (w p.1).directions)
      directions_le := fun t => (w p.1).directions_le (p.2.val.pick (.inr (.inr t))).2
      coefficient := row p.1 p.2
      finite_variation := (hRows p.1).1 p.2 }
  have hMassOut : (∑' p, rootedJetMass T κ ρ R' (out p).directions (out p).coefficient) ≤ M * A := by
    have hScale (r : ℝ) [Fact (0 < r*T)] (hr : r = R/2) (p : Σ l, J l) :
        rootedJetMass T κ ρ r (out p).directions (out p).coefficient =
          rootedJetMass T κ ρ (R/2) (out p).directions (out p).coefficient := by
      subst r
      rfl
    simp only [hScale _ hR', ENNReal.tsum_sigma']
    exact (ENNReal.tsum_le_tsum (fun l => (hRows l).2)).trans
      (by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl hMass)
  have hScalarOut : scalarPart (nativeSelfContraction D g L j x) = 0 := by
    simp only [nativeSelfContraction, map_sub, scalarPart_gmt20NativeLogInsertion,
      scalarPart_rescaleEven, hScalar, sub_zero]
  refine ⟨hScalarOut, (Σ l, J l), out, inferInstance, ?_, hMassOut⟩
  intro u
  have hFiber (l : I) : (∑ K : J l, rootedJetWord D L (out ⟨l,K⟩).colors
      (out ⟨l,K⟩).directions (out ⟨l,K⟩).coefficient) =
      nativeSelfContraction D g L j
        (rootedJetWord D L (w l).colors (w l).directions (w l).coefficient) := by
    have := (w l).finite_variation
    exact (nativeSelfContraction_eq_rootedSubsetSum D g j hL (hz.trans (by norm_num))
      (w l).even (w l).positive (w l).colors (w l).directions (w l).directions_le (w l).coefficient).symm
  exact rootedSelfContraction_hasSum_of_rows D g L j κ ρ R' hκ hρ (hR'.symm ▸ half_pos hR)
    x w out hRead hFiber (hMassOut.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA)) u

end TiltedIsing.Impl.RG.Weak51.WardMerger
