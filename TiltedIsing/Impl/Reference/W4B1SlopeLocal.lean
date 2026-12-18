-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1Local
public import TiltedIsing.Impl.Reference.W4B1SlopeAxes
public import TiltedIsing.Impl.Reference.W4B1SlopeRestart
import TiltedIsing.Impl.RG.CoefficientRgReferenceDirectionalSlope
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelLocalReadout
import Mathlib.Tactic

/-! # The local kinetic identity of the normalized pretrim readout on small members

From the chart-axis derivatives of the pretrim symbol (`selectedOrdinaryUVSeed_withAllKineticSlopes`)
and the limit relations of the restart gradients (`selectedRestart_limitGrad_relations`), the
chart-axis derivatives equal `z₀` times the linear dispersion; the finiteness of the normalized
endpoint (`JetKernel.FiniteAt.quadratic_symbolLine_deriv_eq_slope`) then passes from the two chart
axes to every direction, and `selectedLocalKineticIdentity` follows on small members for couplings
in a disc independent of the chart. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped Topology

/-- The derivative `-grad` of the pretrim symbol along a chart axis equals the scalar ratio times
the linear dispersion at the axis, granted the quarter-turn and reflect-exchange relations of the
local gradients and `z = scalarRatio`. -/
theorem chartAxis_derivative_value
    (G : AdaptedInfraredCutoffData) (a : LocalValues) (z : ℂ)
    (hz : z = (packet7C3Parameters G).scalarRatio a)
    (h1 : (a.grad 1).1 = -Complex.I * (a.grad 1).2)
    (h2 : (a.grad (-1)).1 = (a.grad 1).1) (h3 : (a.grad (-1)).2 = -(a.grad 1).2)
    (w : Fin 2) (first : Bool) :
    -(if first then (a.grad (packet7C3Chirality (referenceLatticeOrientedFlavor G w))).1
      else (a.grad (packet7C3Chirality (referenceLatticeOrientedFlavor G w))).2) =
      z * linearDispersion G.shell w
        ((packet7C3Parameters G).chart (if first then (1, 0) else (0, 1))) := by
  have hs : ((packet7C3Parameters G).sqrtDisc : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (packet7C3Parameters G).sqrtDisc_pos.ne'
  rw [← dispersion_orientedChirality_eq G w, (packet7C3Parameters G).dispersion_chart, hz]
  unfold scalarRatio
  have hω : packet7C3Chirality (referenceLatticeOrientedFlavor G w) = 1 ∨
      packet7C3Chirality (referenceLatticeOrientedFlavor G w) = -1 := by
    unfold packet7C3Chirality
    split_ifs <;> simp
  rcases hω with hω | hω <;> rw [hω] <;> cases first <;>
    simp [h1, h2, h3] <;> field_simp

/-- **From the chart axes to every direction.**  Let `J` be a jet kernel whose normalization
`J.normalize (1+z)` is finite at the first-shell scale.  If the quadratic symbol of `J` has, along
each axis of the physical chart, the derivative `z` times the linear dispersion at the axis, then
the local symbol of the readout of `J.normalize (1+z)` equals `s₀ ν_w + (1+z)⁻¹ z` times the linear
dispersion, at every momentum.  The proof follows
`packet7C3Selected_localKinetic_eq_of_nativeGrad`, with the compensated chart-axis derivatives
replaced by their consequences from the hypothesis. -/
theorem localize_quadratic_eq_of_chartAxisDerivatives
    (G : AdaptedInfraredCutoffData) (J : JetKernel G.shell.p) (z : ℂ) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : (J.normalize (1 + z)).FiniteAt κ ρ (infraredScale G.shell 0)) (w : Fin 2)
    (hAx : ∀ first : Bool, HasDerivAt (fun t : ℝ => J.symbol 1 (jetQuadraticLabels w)
        (fun _ => (packet7C3Parameters G).chart (if first then (t, 0) else (0, t))))
      (z * linearDispersion G.shell w
        ((packet7C3Parameters G).chart (if first then (1, 0) else (0, 1)))) 0)
    (q : ℝ × ℝ) :
    (JetKernel.localize G.shell.p (infraredScale G.shell 0)
      ((J.normalize (1 + z)).localReadout (infraredScale G.shell 0))).symbol 1
        (jetQuadraticLabels w) (fun _ => q) =
      ((infraredScale G.shell 0 : ℝ) : ℂ) *
        ((J.normalize (1 + z)).localReadout (infraredScale G.shell 0)).nu w +
      (1 + z)⁻¹ * (z * linearDispersion G.shell w q) := by
  generalize packet7C3Parameters G = P at hAx
  let s₀ := infraredScale G.shell 0
  let ζ := 1 + z
  let K := J.normalize ζ
  let d := G.shell.differential w
  have hs₀ : 0 < s₀ := div_pos G.shell.dStar.property (by positivity)
  let ℓ (q : ℝ × ℝ) :=
    (q.1 : ℂ) * (K.localReadout s₀).slope w 0 + (q.2 : ℂ) * (K.localReadout s₀).slope w 1
  have hAxis (first : Bool) :
      ℓ (P.chart (if first then (1,0) else (0,1))) =
        ζ⁻¹ * (z * d (P.chart (if first then (1,0) else (0,1)))) := by
    let y := P.chart (if first then (1,0) else (0,1))
    have hline (t : ℝ) : P.chart (if first then (t,0) else (0,t)) = t • y := by
      cases first <;> ext <;> simp [y, GMT20Parameters.chart, Prod.smul_def] <;> ring
    have hj := hAx first
    simp only [hline, one_smul] at hj
    have hNorm (t : ℝ) : K.symbol 1 (jetQuadraticLabels w) (fun _ => t • y) =
        ζ⁻¹ * J.symbol 1 (jetQuadraticLabels w) (fun _ => t • y) := by
      rw [show K = J.normalize ζ from rfl, JetKernel.symbol_normalize,
        show (1 + 1) / 2 = (1 : ℕ) from rfl, pow_one]
    have hKd : HasDerivAt (fun t : ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => t • y))
        (ζ⁻¹ * (z * linearDispersion G.shell w y)) 0 := by
      simp_rw [hNorm]
      exact hj.const_mul ζ⁻¹
    have hSlope := hK.quadratic_symbolLine_deriv_eq_slope hκ hρ hs₀ w y
    exact hSlope.symm.trans hKd.deriv
  have hadd (x y : ℝ × ℝ) : ℓ (x + y) = ℓ x + ℓ y := by
    simp only [ℓ, Prod.fst_add, Prod.snd_add, Complex.ofReal_add]
    ring
  have hsmul (t : ℝ) (x : ℝ × ℝ) : ℓ (t • x) = (t : ℂ) * ℓ x := by
    simp only [ℓ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
    ring
  let x := P.chartInv q
  let e₀ := P.chart (1,0)
  let e₁ := P.chart (0,1)
  have hq : q = x.1 • e₀ + x.2 • e₁ := by
    rw [← P.chart_chartInv q]
    ext <;> simp [x, e₀, e₁, GMT20Parameters.chart, Prod.smul_def] <;> ring
  have hqℓ : ℓ q = ζ⁻¹ * (z * d q) := by
    rw [hq, hadd, hsmul, hsmul, show ℓ e₀ = _ from hAxis true, show ℓ e₁ = _ from hAxis false,
      map_add, map_smul, map_smul]
    simp [Complex.real_smul, e₀, e₁]
    ring
  rw [JetKernel.localize_quadratic_symbol, Fin.sum_univ_two]
  have he : (K.localReadout s₀).slope w 0 * (q.1 : ℂ) +
      (K.localReadout s₀).slope w 1 * (q.2 : ℂ) = ℓ q := by simp [ℓ, mul_comm]
  change (s₀ : ℂ) * (K.localReadout s₀).nu w +
      ((K.localReadout s₀).slope w 0 * (q.1 : ℂ) +
        (K.localReadout s₀).slope w 1 * (q.2 : ℂ)) =
    (s₀ : ℂ) * (K.localReadout s₀).nu w + ζ⁻¹ * (z * d q)
  rw [he, hqℓ]

open Classical in
/-- **The local kinetic identity at every momentum, on small members.**  For small members and for
couplings in a disc independent of the chart, the local symbol of the readout of
`K = (o4PretrimEndpoint ..).normalize (1 + z₀)` at the first-shell scale equals `s₀ ν_w` plus
`(1 + z₀)⁻¹ z₀` times the linear dispersion, at every momentum. -/
theorem selectedLocalKinetic_allMomenta_small
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧ ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
        ∀ (w : Fin 2) (q : ℝ × ℝ),
          (JetKernel.localize (packet7C3SelectedChart P i).shell.p
            (infraredScale (packet7C3SelectedChart P i).shell 0)
            (((o4PretrimEndpoint (packet7C3SelectedChart P i)
              (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
                (selectedOrdinaryUVEndpoint P i g))).normalize
              (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
                (infraredScale (packet7C3SelectedChart P i).shell 0))).symbol 1
            (jetQuadraticLabels w) (fun _ => q) =
          ((infraredScale (packet7C3SelectedChart P i).shell 0 : ℝ) : ℂ) *
            (((o4PretrimEndpoint (packet7C3SelectedChart P i)
              (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
                (selectedOrdinaryUVEndpoint P i g))).normalize
              (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
                (infraredScale (packet7C3SelectedChart P i).shell 0)).nu w +
          (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)⁻¹ *
            (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 *
              linearDispersion (packet7C3SelectedChart P i).shell w q) := by
  obtain ⟨S₁, hS₁, H₁⟩ := selectedOrdinaryUVSeed_b1Data support ρ hsupport hρ
  obtain ⟨S₂, hS₂, H₂⟩ := selectedOrdinaryUVSeed_withAllKineticSlopes support ρ hsupport hρ
  obtain ⟨S₃, hS₃, H₃⟩ := selectedRestart_limitGrad_relations support hsupport
  refine ⟨min S₁ (min S₂ S₃), lt_min hS₁ (lt_min hS₂ hS₃), ?_⟩
  intro W s b P hs
  obtain ⟨η, R₁, hη, hR₁, h₁⟩ := H₁ W s b P (hs.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, h₂⟩ := H₂ W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨d₃, hd₃, h₃⟩ := H₃ W s b P (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨min R₁ (min R₂ (d₃ / 2)), lt_min hR₁ (lt_min hR₂ (half_pos hd₃)), ?_⟩
  intro i g hg w q
  have hg₁ : ‖g‖ ≤ R₁ := hg.trans (min_le_left _ _)
  have hg₂ : ‖g‖ ≤ R₂ := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg₃ : ‖g‖ < d₃ :=
    lt_of_le_of_lt (hg.trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hd₃)
  obtain ⟨_, _, hK, _⟩ := h₁ i g hg₁
  obtain ⟨hr1, hr2, hr3, _⟩ := h₃ i g hg₃
  have hz := packet7C3SelectedNativeRatios_zero (packet7C3SelectedChart P i) g
  refine localize_quadratic_eq_of_chartAxisDerivatives (packet7C3SelectedChart P i) _ _ hη hρ hK
    w ?_ q
  intro first
  have h := h₂ i g hg₂ w first
  have hv := chartAxis_derivative_value (packet7C3SelectedChart P i) _ _ hz hr1 hr2 hr3 w first
  rw [← hv]
  exact h

open Classical in
/-- **The local kinetic identity on small members** (`selectedLocalKineticIdentity`), for couplings
in a disc independent of the chart. -/
theorem selectedLocalKineticIdentity_small
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧ ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
        selectedLocalKineticIdentity P i g := by
  obtain ⟨S, hS, H⟩ := selectedLocalKinetic_allMomenta_small support ρ hsupport hρ
  refine ⟨S, hS, ?_⟩
  intro W s b P hs
  obtain ⟨R, hR, h⟩ := H W s b P hs
  exact ⟨R, hR, fun i g hg w p₀ _ => h i g hg w p₀⟩

open Classical in
/-- **The slope fact `hSlope`, on small members.**  The slopes of the readout of the normalized
pretrim endpoint along the raw momentum axes are `(1 + z₀)⁻¹ z₀` times the linear dispersion at the
axes. -/
theorem selectedReadout_slope_small
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧ ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
        ∀ w a : Fin 2, (((o4PretrimEndpoint (packet7C3SelectedChart P i)
          (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
            (selectedOrdinaryUVEndpoint P i g))).normalize
          (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
            (infraredScale (packet7C3SelectedChart P i).shell 0)).slope w a =
        (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)⁻¹ *
          (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 *
            linearDispersion (packet7C3SelectedChart P i).shell w (jetMomentumBasis a)) := by
  obtain ⟨S, hS, H⟩ := selectedLocalKinetic_allMomenta_small support ρ hsupport hρ
  refine ⟨S, hS, ?_⟩
  intro W s b P hs
  obtain ⟨R, hR, h⟩ := H W s b P hs
  refine ⟨R, hR, ?_⟩
  intro i g hg w a
  have h' := h i g hg w (jetMomentumBasis a)
  rw [JetKernel.localize_quadratic_symbol, Fin.sum_univ_two] at h'
  fin_cases a <;> simp [jetMomentumCoordinate, jetMomentumBasis] at h' ⊢ <;> exact h'

open Classical in
/-- **B1 for small members, unconditionally.**  For small members and small couplings, the
depth-zero plane label-sum invariant of `bulk` on the physical seed words holds: the premises
of `packet7W4_B1_of_localKinetic` are discharged by `selectedLocalKineticIdentity_small`. -/
theorem packet7W4_B1_small
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧
        ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
          PlaneLeafSymbolInv (packet7C3SelectedChart P i)
            (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
            (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
            (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
            (selectedOrdinaryUVSeedWords P i g 0) 0
            (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart P i) n : ℂ))
            (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 0) := by
  obtain ⟨S₁, hS₁, H₁⟩ := packet7W4_B1_of_localKinetic support ρ hsupport hρ
  obtain ⟨S₂, hS₂, H₂⟩ := selectedLocalKineticIdentity_small support ρ hsupport hρ
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W s b P hs
  obtain ⟨R₁, hR₁, h₁⟩ := H₁ W s b P (hs.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, h₂⟩ := H₂ W s b P (hs.trans (min_le_right _ _))
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_⟩
  intro i g hg
  exact h₁ i g (hg.trans (min_le_left _ _)) (h₂ i g (hg.trans (min_le_right _ _)))

end TiltedIsing.Impl.Reference.Packet7R1
