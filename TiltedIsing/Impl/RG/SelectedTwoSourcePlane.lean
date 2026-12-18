-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicCovarianceOnBandRestricted
public import TiltedIsing.Impl.RG.AtomicMemberAnchoredLimitsOn
public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
import TiltedIsing.Impl.RG.GaussianUVModeConservation
import TiltedIsing.Impl.RG.AtomicUVScalarPeriodOn
public import TiltedIsing.Impl.RG.GaussianUVMomentPlanePairing
import TiltedIsing.Impl.RG.GaussianUVMeasuredMass
import TiltedIsing.Impl.RG.ReferenceTerminalTailRepairedClause
import Mathlib.Tactic

@[expose] public section
namespace TiltedIsing.Impl.RG.Weak51
open Dimers Filter Lozenge MeasureTheory Set
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.RG.Weak51.UVPairDraft
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped NNReal Topology SchwartzMap FourierTransform

/-- On a vacuum disc the finite-row plane limit is equivalent to the labelled derivative-first tests. -/
theorem plane_iff_derivativeFirstTests {D g} (d : Disc D g) (r : ℝ) :
    Plane d r ↔ Test r fun a b ψ X Y =>
      let J := labels a b X Y
      (∀ᶠ L in atTop, Tendsto (packet9UVScalarDFAt D g J L) atTop
        (𝓝 (packet9UVScalarDFLim D g J L))) ∧
      Tendsto (packet9UVScalarDFLim D g J) atTop
        (𝓝 (packet8PlanePairing ψ (multiplier d a b))) := by
  have hd : Dictionary D g r :=
    dictionary_of_vacuumDisc d.vacuum (d.small.trans_le (min_le_right _ _))
  obtain ⟨hs, hc⟩ := cofinal D
  have eq (a b : Bool) (ψ : UVPairDraft.Momentum → ℝ) (X Y : Profile)
      (ht : Packet8WardTestProfiles (packet8NativeBall r) ψ X Y) :
      ∀ᶠ L in atTop, (fun N => ∑' j, row D g a b ψ L N j) =ᶠ[atTop]
        packet9UVScalarDFAt D g (labels a b X Y) L :=
    hs.mono fun L hL => hc.mono fun N hN =>
      (hd a b ψ X Y ht L hL N hN).tsum_eq
  constructor
  · intro hp a b ψ X Y ht J
    obtain ⟨T, hN, hL⟩ := hp a b ψ X Y ht
    have h : ∀ᶠ L in atTop, Tendsto (packet9UVScalarDFAt D g J L) atTop (𝓝 (T L)) := by
      filter_upwards [hN, eq a b ψ X Y ht] with L hL he
      exact hL.congr' he
    have he : T =ᶠ[atTop] packet9UVScalarDFLim D g J :=
      h.mono fun _ h => h.limUnder_eq.symm
    refine ⟨?_, hL.congr' he⟩
    filter_upwards [h, he] with L hNL hEL
    rw [← hEL]
    exact hNL
  · intro h a b ψ X Y ht
    obtain ⟨hN, hL⟩ := h a b ψ X Y ht
    refine ⟨packet9UVScalarDFLim D g (labels a b X Y), ?_, hL⟩
    filter_upwards [hN, eq a b ψ X Y ht] with L hNL he
    exact hNL.congr' he.symm

/-- The continuum UV quadratic form of the two labelled source profiles. -/
noncomputable def uvPlaneForm {D g} (d : Disc D g)
    (J : Fin 2 → Bool → Profile) : ℂ :=
  ∑ a : Bool, ∑ b : Bool, (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ *
    ∫ k, packet8ProfileFourier (J 0 a) (-k) * packet8ProfileFourier (J 1 b) k *
      multiplier d a b k

/-- On a single chirality pair the quadratic form reduces to the Ward pairing. -/
theorem uvPlaneForm_labels {D g} (d : Disc D g) {r : ℝ} (a b : Bool)
    {ψ : UVPairDraft.Momentum → ℝ} {X Y : Profile}
    (ht : Packet8WardTestProfiles (packet8NativeBall r) ψ X Y) :
    uvPlaneForm d (labels a b X Y) = packet8PlanePairing ψ (multiplier d a b) := by
  have hz (k : UVPairDraft.Momentum) : packet8ProfileFourier 0 k = 0 := by
    change 𝓕 (0 : ReferenceSamplingPlane → ℂ)
      ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![k.1, k.2] : ReferenceSamplingPlane)) = 0
    simp [Real.fourier_eq]
  unfold uvPlaneForm
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp [labels, packet8CoupledProfiles, profileProduct_of_test ht, packet8PlanePairing]
    · intro c _ hc
      simp [labels, packet8CoupledProfiles, Pi.single_eq_of_ne hc, hz]
  · intro c _ hc
    simp [labels, packet8CoupledProfiles, Pi.single_eq_of_ne hc, hz]

/-- Joint UV convergence and anchored shell limits on the selected C.3 chart.
The positive coupling disc and Fourier cap are uniform over its members. -/
def SelectedTwoSourcePlane {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
    ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
      let D := packet7C3SelectedChart P.hRun.selection.P i
      Nonempty (Disc D g) ∧
      (∀ (d : Disc D g) (J : Fin 2 → Bool → Profile), Packet9FourierSupportedIn cap J →
        (∀ a b, Integrable fun k => packet8ProfileFourier (J 0 a) (-k) *
          packet8ProfileFourier (J 1 b) k * multiplier d a b k) ∧
        (∀ᶠ L in atTop, Tendsto (packet9UVScalarDFAt D g J L) atTop
          (𝓝 (packet9UVScalarAt D g J L))) ∧
        Tendsto (packet9UVScalarDFLim D g J) atTop (𝓝 (uvPlaneForm d J))) ∧
      ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f

/-- Extract the anchored shell limits, signed UV limits and multiplier input. -/
theorem selectedLimits_of_twoSourcePlane {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    (h : SelectedTwoSourcePlane P) :
    Packet8AtomicMemberAnchoredLimitsOn P ∧
    ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart P.hRun.selection.P i
        (∀ J : Fin 2 → Bool → Profile, Packet9FourierSupportedIn cap J →
          ∃ u : ℂ, Tendsto (packet9UVScalarDFLim D g J) atTop (𝓝 u)) ∧
        ∀ r : ℝ, 0 < r → r ≤ cap →
          Nonempty (Disc D g) ∧ Interchange D g r ∧
          (∀ d : Disc D g, Moment d → Plane d r) ∧ Packet8UVMultiplierInputPair D g r := by
  obtain ⟨R, hR, cap, hc, H⟩ := h
  refine ⟨⟨R, NNReal.coe_pos.mpr hR, cap, hc, ?_⟩, R, hR, cap, hc, ?_⟩
  · intro i g hg r hr hl
    have hg' : ‖(g : ℂ)‖₊ < R := by
      apply NNReal.coe_lt_coe.mp
      rw [coe_nnnorm]
      exact mem_ball_zero_iff.mp hg
    obtain ⟨μ, f, hf⟩ := (H i g hg').2.2
    exact ⟨μ, f, hf r hr hl⟩
  intro i g hg D
  obtain ⟨⟨d⟩, hv, _⟩ := H i g hg
  refine ⟨fun J hJ => ⟨_, (hv d J hJ).2.2⟩, ?_⟩
  intro r _ hr
  have hs (a b : Bool) {ψ : UVPairDraft.Momentum → ℝ} {X Y : Profile}
      (ht : Packet8WardTestProfiles (packet8NativeBall r) ψ X Y) :
      Packet9FourierSupportedIn cap (labels a b X Y) := by
    have ht' : (X, Y) ∈ packet8TestPairs r := ⟨ψ, ht⟩
    have hxy : (X, Y) ∈ packet9FourierSupportedPairs cap :=
      fun i c k hk => packet8TestPairs_subset_fourierSupportedPairs r ht' i c k (hr.trans hk)
    exact packet9FourierSupportedIn_labelled hxy a b
  have hi : Interchange D g r := fun a b _ _ _ ht => (hv d _ (hs a b ht)).2.1
  refine ⟨⟨d⟩, hi, ?_⟩
  have hd : Dictionary D g r :=
    dictionary_of_vacuumDisc d.vacuum (d.small.trans_le (min_le_right _ _))
  have hp (e : Disc D g) : Plane e r := by
    apply (plane_iff_derivativeFirstTests e r).2
    intro a b ψ X Y ht J
    obtain ⟨_, hN, hL⟩ := hv e J (hs a b ht)
    refine ⟨?_, ?_⟩
    · filter_upwards [hN] with L h
      rw [packet9UVScalarDFLim, h.limUnder_eq]
      exact h
    · rw [← uvPlaneForm_labels e a b ht]
      exact hL
  exact ⟨fun e _ => hp e, pair_of_limits d (packet8UVYMoment_of_measuredDisc d)
    hd hi (hp d) (cofinal D).1 (cofinal D).2⟩

/-- The joint plane input supplies the UV multiplier on a uniform positive disc. -/
theorem uvCommonDisc_of_twoSourcePlane {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    (h : SelectedTwoSourcePlane P) :
    ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧
      Packet8AtomicRadius (fun r => Packet8AtomicUVCommonDiscOn P r γ δ) := by
  obtain ⟨R, hR, cap, hc, H⟩ := (selectedLimits_of_twoSourcePlane h).2
  refine ⟨R, R, NNReal.coe_pos.mpr hR, NNReal.coe_pos.mpr hR, cap, hc, ?_⟩
  intro r hr hl
  have hCut : ∀ᶠ β₀ : ℝ in atTop, P.hRun.cutoff ≤ β₀ := eventually_ge_atTop _
  filter_upwards [hCut] with β₀ hCutAt
  intro hbase β hβ hb x y hx _ hg _ _
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  have hβG : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hCutAt).trans hβ
  let Aref := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q
    P.hRun.cutoff hβG hb hx
  have hSame : A.trajectory = Aref.trajectory :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx).trans
      (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).symm
  let chart := Q.pressureChart β Aref.stopped hb x y hx
  let w : Q.weights.weights :=
    ⟨chart.data.weights Aref.point.val Aref.point.property, chart.weights_mem Aref.point.val Aref.point.property⟩
  obtain ⟨hStart, sites, hd, hRun⟩ := P.hRun.run_eq β hβG hb x y hx
  let T := P188.run P.hRun.selection β hStart ⟨(x, y), hx⟩ w sites
  have hRun' : Aref.trajectory = (hd ▸ T) :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).trans hRun
  have hNative (d : ℝ) (e : coefficientRgMovingScale P.hRun.selection.B.val P.hRun.selection.q.val β = d) :
      (e ▸ T : Packet8NativeTrajectoryAt hb hx w.val d).native = T.native := by
    cases e
    rfl
  have hD : A.trajectory.native = packet7C3SelectedChart P.hRun.selection.P (w, T.parameter) :=
    (congrArg Packet8NativeTrajectoryAt.native (hSame.trans hRun')).trans (hNative _ hd)
  let g := (packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx).inverse A.trajectory.quarticLimit
  have hg' : ‖(g : ℂ)‖₊ < R := by
    apply NNReal.coe_lt_coe.mp
    rw [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]
    exact hg.trans_le (min_le_left _ _)
  change Packet8UVMultiplierInputPair A.trajectory.native g r
  rw [hD]
  exact ((H (w, T.parameter) g hg').2 r hr hl).2.2.2

end TiltedIsing.Impl.RG.Weak51
