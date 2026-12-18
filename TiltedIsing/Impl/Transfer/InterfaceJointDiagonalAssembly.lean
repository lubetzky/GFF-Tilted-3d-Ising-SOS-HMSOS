-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeTarget
public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalBridge
public import TiltedIsing.Impl.Transfer.InterfaceJointEncoder
import TiltedIsing.Impl.Transfer.InterfaceBaseDensity
import TiltedIsing.Impl.Transfer.InterfaceTranslateEncoder

/-! # Joint diagonal limit for the actual interface laws -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl TiltedIsing.Impl.Interface

/-- Inputs of the joint-limit criterion for the actual encoded interface laws
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The criterion uses natural indices, so both the law and
the finite-volume kernel use physical period `n + 1`. The patch margin may
depend on the radius, which the source fixes before taking the volume limit. -/
structure InterfaceJointDiagonalInputs {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+)
    (ν : ProbabilityMeasure ((ℤ × ℤ) → InterfaceKernelLawV))
    (margin : ℕ → ℕ) (Ca Cc : ℝ) (ε : ℕ → ℝ) : Prop where
  stationarity : ∀ (n : ℕ+) (g : JointDiagonalShift),
    (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).map
      (jointLimitTranslation (V := InterfaceKernelLawV) (W := InterfaceKernelLawW) g) =
      (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration)
  baseConvergence : ∀ (C : Finset (ℤ × ℤ)) (η : (ℤ × ℤ) → InterfaceKernelLawV),
    Tendsto (fun n : ℕ+ =>
      (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration)
        {p | ∀ i ∈ C, p.2 i = η i}) atTop
      (𝓝 ((ν : Measure ((ℤ × ℤ) → InterfaceKernelLawV)) {φ | ∀ i ∈ C, φ i = η i}))
  baseMixing : JointLimitBaseMixing (G := JointDiagonalShift)
    (ν : Measure ((ℤ × ℤ) → InterfaceKernelLawV))
  errorTendsto : Tendsto ε atTop (𝓝 0)
  annealedLocality : ∀ A r, interfaceKernelLawGood A r → ∀ η : ℝ, 0 < η →
    ∀ᶠ n : ℕ in atTop,
      let P := (interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat : Measure InterfaceJointLimitConfiguration)
      ∫ p, jointLimitTV (jointLimitConditional P A p.2)
        (interfaceKernelLawKt U β (margin r) n.succ A r
          ((interfaceKernelLawPatch (margin r) A r).restrict p.2)) ∂P ≤
        Ca * A.card * ε r + η
  kernelLift : ∀ A r, interfaceKernelLawGood A r → ∀ᶠ n : ℕ in atTop,
    ∀ᵐ p ∂(interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat : Measure InterfaceJointLimitConfiguration),
      interfaceKernelLawKt U β (margin r) n.succ A r
          ((interfaceKernelLawPatch (margin r) A r).restrict p.2) =
        interfaceKernelLawK U β (margin r) A r
          ((interfaceKernelLawPatch (margin r) A r).restrict p.2)
  covariance : ∀ (f h : JointLimitCylinder (ℤ × ℤ) InterfaceKernelLawW) (r : ℕ)
    (g : JointDiagonalShift),
    (∀ a ∈ f.window, ∀ b ∈ h.window, (r : ℝ) ≤ ‖a - (b + g.toAdd)‖) →
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      jointLimitConditionalCovariance
          (interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat : Measure InterfaceJointLimitConfiguration)
          f h g ≤ Cc * f.bound * h.bound * f.window.card * ε r + η
  horizontalFace : Tendsto (fun n : ℕ+ =>
    (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
      (jointDiagonalFace {b : InterfaceKernelLawV | b = 2})) atTop
    (𝓝 (physicalFaceDensities θ₁ θ₂ 2))

/-! ## Statement

Source: Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`],
with Lemma 6.7 [`lem:joint-limit`]. Conditional assembly for one
admissible approximation. The positive slopes make the limiting horizontal
density positive. The input fields supply stationarity, a probability base
limit, its mixing, annealed locality, kernel identification, covariance
decay and convergence of the horizontal density. The selected patch
kernel provides Markov and planar support directly. The conclusion is the
existing product-carrier contract: a unique locally convergent limit for
this approximation, stationary and mixing, with finite planar groups and
local convergence after horizontal-face conditioning. Independence across
approximations requires identifying their base limits and kernel data.
-/

/-- Assemble the joint diagonal limit of the actual laws from the analytic
and probabilistic inputs of the joint-limit criterion. -/
theorem interfaceJointDiagonalLimit_of_inputs {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+)
    (ν : ProbabilityMeasure ((ℤ × ℤ) → InterfaceKernelLawV))
    (margin : ℕ → ℕ) (Ca Cc : ℝ) (ε : ℕ → ℝ)
    (inputs : InterfaceJointDiagonalInputs U β θ₁ θ₂ Θ ν margin Ca Cc ε) :
    InterfaceJointDiagonalLimitStatement (interfaceJointLaw U β θ₁ θ₂ Θ) := by
  let P (n : ℕ) : Measure InterfaceJointLimitConfiguration :=
    interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat
  let F : Set InterfaceKernelLawV := {b | b = 2}
  have hface : Tendsto (fun n => (P n).real
      (jointDiagonalFace (W := InterfaceKernelLawW) F)) atTop
      (𝓝 (physicalFaceDensities θ₁ θ₂ 2)) :=
    (tendsto_pnat_atTop_iff (fun n : ℕ+ =>
      (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
        (jointDiagonalFace (W := InterfaceKernelLawW) F))).mp inputs.horizontalFace
  let : ∀ n, IsProbabilityMeasure (P n) := fun n =>
    (interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat).property
  apply interfaceJointDiagonalLimit_of_jointDiagonalLimitStatement
  let : ∀ A r, IsMarkovKernel (interfaceKernelLawK U β (margin r) A r) :=
    fun A r => interfaceKernelLaw_isMarkovKernel U β (margin r) A r
  exact jointDiagonal_of_annealedLocality_of_kernelLaw
    P
    (fun n => inputs.stationarity n.succPNat) ν
    (fun C η => (tendsto_pnat_atTop_iff _).mp (inputs.baseConvergence C η))
    inputs.baseMixing interfaceKernelLawGood interfaceKernelLawGood_eventually
    (fun A r => interfaceKernelLawPatch (margin r) A r)
    (fun A r => interfaceKernelLawK U β (margin r) A r)
    (fun n A r => interfaceKernelLawKt U β (margin r) n.succ A r)
    Ca Cc ε inputs.errorTendsto inputs.annealedLocality inputs.kernelLift inputs.covariance
    interfaceKernelLawPlanar (fun A r => interfaceKernelLaw_hKplanar U β (margin r) A r)
    F (physicalFaceDensities θ₁ θ₂ 2) (physicalFaceDensities_pos hθ₁ hθ₂ 2) hface

/-- The finite-volume coupling is stationary under the joint-limit action
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). At periods below three the law is the Dirac mass at a
constant configuration, which is fixed by that action. -/
theorem interfaceJointLaw_stationarity_largeBeta {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+)
      (n : ℕ+) (g : JointDiagonalShift),
      (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).map
        (jointLimitTranslation (V := InterfaceKernelLawV) (W := InterfaceKernelLawW) g) =
        (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration) := by
  obtain ⟨β₀, hstat⟩ := interfaceJointLaw_shift_invariant_of_surfaceCovariance U
  refine ⟨β₀, fun β hβ θ₁ θ₂ Θ n g => ?_⟩
  rw [show g = Multiplicative.ofAdd g.toAdd from rfl, ← interfaceJointLimitShift_eq]
  by_cases hn : 3 ≤ (n : ℕ)
  · exact (hstat β hβ θ₁ θ₂ Θ n hn
      (interfaceEncoderSurfaceTranslationCovariant n (Θ n).1 (Θ n).2 U β) g.toAdd).map_eq
  · have hnone : ¬ ∃ hn : 3 ≤ (n : ℕ),
        IsProbabilityMeasure (interfaceJointMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn) :=
      fun ⟨hn', _⟩ => hn hn'
    have hdefault : interfaceJointLaw U β θ₁ θ₂ Θ n =
        ⟨Measure.dirac interfaceJointDefaultConfiguration, inferInstance⟩ := by
      unfold interfaceJointLaw
      exact dite_eq_right hnone
    rw [hdefault]
    change (Measure.dirac interfaceJointDefaultConfiguration).map (interfaceJointLimitShift g.toAdd) =
      Measure.dirac interfaceJointDefaultConfiguration
    rw [Measure.map_dirac' (measurable_interfaceJointLimitShift _)]
    rfl

/-- The actual horizontal-face probabilities tend to the slope density
in the physical law (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). This uses the torus counts directly. -/
theorem interfaceJointLaw_horizontalFace_tendsto_largeBeta {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
      ∀ (Θ : ℕ+ → ℕ+ × ℕ+), TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      Tendsto (fun n : ℕ+ =>
        (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
          (jointDiagonalFace {b : InterfaceKernelLawV | b = 2})) atTop
        (𝓝 (physicalFaceDensities θ₁ θ₂ 2)) := by
  obtain ⟨β₀, hcount⟩ := interfaceJointLaw_baseEvent_zero U
  refine ⟨β₀, fun β hβ θ₁ θ₂ h₁ h₂ Θ hΘ => ?_⟩
  have hden : 1 + θ₁ + θ₂ ≠ 0 := by positivity
  have hlim : Tendsto (fun n : ℕ+ =>
      1 / (1 + (((Θ n).1 : ℕ) : ℝ) / (n : ℕ) + (((Θ n).2 : ℕ) : ℝ) / (n : ℕ)))
      atTop (𝓝 (1 / (1 + θ₁ + θ₂))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add hΘ.1).add hΘ.2) hden
  change Tendsto _ atTop (𝓝 (1 / (1 + θ₁ + θ₂)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ+)] with n hn
  have hn3 : 3 ≤ (n : ℕ) := by exact_mod_cast hn
  change _ = (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
    (interfaceBaseEvent 0 2)
  rw [hcount β hβ θ₁ θ₂ Θ n hn3 2, physicalTorusOrientationCounts_div]
  rfl

/-- Winding independence in Corollary 6.14 [`cor:history-joint-diagonal`]
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), conditional on existence of joint limits for all admissible
windings at the fixed slopes. The interleaved winding is admissible and
has a local limit, so both its cofinal subsequences have that limit. -/
theorem interfaceJointDiagonalLimit_windingIndependent_of_limits
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ)
    (limits : ∀ Θ, TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      InterfaceJointDiagonalLimitStatement (interfaceJointLaw U β θ₁ θ₂ Θ))
    (Θ₁ Θ₂ : ℕ+ → ℕ+ × ℕ+) (h₁ : TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ₁)
    (h₂ : TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ₂)
    (μ₁ μ₂ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hμ₁ : InterfaceJointConvergesLocally
      (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ₁ n : Measure _)) μ₁)
    (hμ₂ : InterfaceJointConvergesLocally
      (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ₂ n : Measure _)) μ₂) :
    μ₁ = μ₂ := by
  let Θ (n : ℕ+) := if (n : ℕ) % 2 = 1 then Θ₁ n else Θ₂ n
  have hΘ : TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ := by
    constructor
    · refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
      filter_upwards [h₁.1.eventually_mem hs, h₂.1.eventually_mem hs] with n hn₁ hn₂
      by_cases hn : (n : ℕ) % 2 = 1
      · simpa [Θ, hn] using hn₁
      · simpa [Θ, hn] using hn₂
    · refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
      filter_upwards [h₁.2.eventually_mem hs, h₂.2.eventually_mem hs] with n hn₁ hn₂
      by_cases hn : (n : ℕ) % 2 = 1
      · simpa [Θ, hn] using hn₁
      · simpa [Θ, hn] using hn₂
  obtain ⟨μ, hμ, -⟩ := limits Θ hΘ
  have hcofinal (k : ℕ) : Tendsto (fun n : ℕ => (2 * n + k).succPNat) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨(b : ℕ), fun a ha => ?_⟩
    rw [← PNat.coe_le_coe, Nat.succPNat_coe]
    omega
  have hlaw (m : ℕ+) (Θ' : ℕ+ → ℕ+ × ℕ+) (hw : Θ m = Θ' m) :
      interfaceJointLaw U β θ₁ θ₂ Θ m = interfaceJointLaw U β θ₁ θ₂ Θ' m :=
    congrArg (fun w => interfaceJointLaw U β θ₁ θ₂ (fun _ => w) m) hw
  have hodd (n : ℕ) : interfaceJointLaw U β θ₁ θ₂ Θ (2 * n + 0).succPNat =
      interfaceJointLaw U β θ₁ θ₂ Θ₁ (2 * n + 0).succPNat := by
    have hn : (↑(2 * n + 0).succPNat : ℕ) % 2 = 1 := by
      rw [Nat.succPNat_coe]
      omega
    exact hlaw _ Θ₁ (ite_eq_left hn)
  have heven (n : ℕ) : interfaceJointLaw U β θ₁ θ₂ Θ (2 * n + 1).succPNat =
      interfaceJointLaw U β θ₁ θ₂ Θ₂ (2 * n + 1).succPNat := by
    have hn : (↑(2 * n + 1).succPNat : ℕ) % 2 ≠ 1 := by
      rw [Nat.succPNat_coe]
      omega
    exact hlaw _ Θ₂ (ite_eq_right hn)
  apply ProbabilityMeasure.toMeasure_injective
  refine @jointLimit_ext_of_windows (ℤ × ℤ) (ℤ × ℤ)
    InterfaceKernelLawV InterfaceKernelLawW _ _ _ _ _ _
    (μ₁ : Measure InterfaceJointLimitConfiguration) (μ₂ : Measure InterfaceJointLimitConfiguration)
    μ₁.property μ₂.property ?_
  intro A C
  apply Measure.ext_of_singleton
  intro s
  let atom (q : ProbabilityMeasure InterfaceJointLimitConfiguration) :=
    jointLimitWindowLaw (q : Measure InterfaceJointLimitConfiguration) A C {s}
  have hsub (k : ℕ) (Θ' : ℕ+ → ℕ+ × ℕ+)
      (q : ProbabilityMeasure InterfaceJointLimitConfiguration)
      (hq : InterfaceJointConvergesLocally
        (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ' n : Measure InterfaceJointLimitConfiguration)) q)
      (heq : ∀ n : ℕ, interfaceJointLaw U β θ₁ θ₂ Θ (2 * n + k).succPNat =
        interfaceJointLaw U β θ₁ θ₂ Θ' (2 * n + k).succPNat) :
      atom q = atom μ := by
    have ht : Tendsto (fun n : ℕ => atom (interfaceJointLaw U β θ₁ θ₂ Θ' (2 * n + k).succPNat))
        atTop (𝓝 (atom q)) :=
      (hq A C s).comp (hcofinal k)
    have ht' : Tendsto (fun n : ℕ => atom (interfaceJointLaw U β θ₁ θ₂ Θ (2 * n + k).succPNat))
        atTop (𝓝 (atom q)) :=
      ht.congr fun n => congrArg atom (heq n).symm
    exact tendsto_nhds_unique ht' ((hμ.1 A C s).comp (hcofinal k))
  have e₁ := hsub 0 Θ₁ μ₁ hμ₁ hodd
  have e₂ := hsub 1 Θ₂ μ₂ hμ₂ heven
  exact e₁.trans e₂.symm

/-- Winding independence in Corollary 6.14 [`cor:history-joint-diagonal`]
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), conditional on the assembly inputs for all admissible
windings at the fixed slopes. The interleaved winding is admissible and
has a local limit, so both its cofinal subsequences have that limit. -/
theorem interfaceJointDiagonalLimit_windingIndependent_of_inputs
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (ν : ProbabilityMeasure ((ℤ × ℤ) → InterfaceKernelLawV))
    (margin : ℕ → ℕ) (Ca Cc : ℝ) (ε : ℕ → ℝ)
    (inputs : ∀ Θ, TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      InterfaceJointDiagonalInputs U β θ₁ θ₂ Θ ν margin Ca Cc ε)
    (Θ₁ Θ₂ : ℕ+ → ℕ+ × ℕ+) (h₁ : TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ₁)
    (h₂ : TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ₂)
    (μ₁ μ₂ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hμ₁ : InterfaceJointConvergesLocally
      (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ₁ n : Measure _)) μ₁)
    (hμ₂ : InterfaceJointConvergesLocally
      (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ₂ n : Measure _)) μ₂) :
    μ₁ = μ₂ :=
  interfaceJointDiagonalLimit_windingIndependent_of_limits U β θ₁ θ₂
    (fun Θ hΘ => interfaceJointDiagonalLimit_of_inputs U β θ₁ θ₂ hθ₁ hθ₂ Θ ν margin Ca Cc ε
      (inputs Θ hΘ)) Θ₁ Θ₂ h₁ h₂ μ₁ μ₂ hμ₁ hμ₂

/-- The two rates in the annealed locality bound (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`])
vanish as the observation radius grows. The decay coefficients are
`c * β ^ (3 / 10)` and `c * historyRadius β` in the source. -/
theorem interfaceJointDiagonal_errorTendsto_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun r : ℕ => Real.exp (-(a * r)) + Real.exp (-(b * r))) atTop (𝓝 0) := by
  have hcast : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hcast.const_mul_atTop ha)
  have h₂ := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hcast.const_mul_atTop hb)
  simpa only [Function.comp_apply, add_zero] using h₁.add h₂

end TiltedIsing.Impl.Transfer
