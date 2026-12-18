-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSlopeSteps
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
public import TiltedIsing.Impl.RG.SelectedAnchoredShellFromComparedOccurrences
import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedKineticOrders

/-! # Shared auxiliary recurrence at fixed depths and before the joint stop -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The actual auxiliary kinetic orders at a fixed physical window. The total
absolute price has the same cap at every depth. -/
@[expose] def P267Step (w : Window) (g : ℝ) (j : ℕ) : Prop :=
  (∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0) ∧
  VacLog w g j ∧
  ∃ (v : ℕ → ℂ) (E : ℕ → ℝ≥0∞),
    (∑' r, E r) ≤ ENNReal.ofReal ((packet7C3Parameters w.D).sqrtDisc / 201) ∧
    (∀ᶠ B : ℝ in atTop, ∀ r, ‖levelOrder w g j B r‖ₑ ≤ E r) ∧
    ∀ r, Tendsto (fun B => levelOrder w g j B r) atTop (𝓝 (v r))

/-- The occurrence rows on the selected chart, with the tested signed sum
identified by the physical cutoff limit on the same finite-window run. The finite
shells and their signed cutoff-free counterpart have analytic germs
at zero source amplitude. -/
@[expose] def P267OccurrenceRows (D : AdaptedInfraredCutoffData) (g cap : ℝ)
    (Z : ℕ → ℝ → ℂ) : Prop :=
  ∃ (A : ℕ → Bool → Bool → ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (B : ℕ → Bool → Bool → SelectedP180ScalarOccurrence → VM 0 2)
    (m : ℕ → Bool → Bool → SelectedP180ScalarOccurrence → ℝ≥0∞),
    (∀ j a b, (∑' o, m j a b o) ≠ ⊤) ∧
    (∀ j a b o, (B j a b o).variation univ ≤ m j a b o) ∧
    (∀ j a b, ∀ᶠ L : ℝ in atTop, ∀ o, (A j a b L o).variation univ ≤ m j a b o) ∧
    (∀ j a b o, Tendsto (fun L => VectorMeasure.etvDist (A j a b L o) (B j a b o))
      atTop (𝓝 0)) ∧
    ∀ j a b ψ J₁ J₂, Packet8WardTestProfiles (packet8NativeBall cap) ψ J₁ J₂ →
      let s := packet7InitialRadius D / 2
      let Q := packet7C3Parameters D
      let φ (p : ℝ × ℝ) := packet8ProfileFourier J₁ (Q.chart p) *
        packet8ProfileFourier J₂ (-Q.chart p)
      let T (L : ℝ) (x : Pos 0 2) :=
        packet8PeriodicShellTest s L φ (x (.inr 0) - x (.inr 1))
      let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let V (L : ℝ) := gmt20SignedShellScalar Q packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian (g : ℂ) (fun k => Z k L) F j L
      let read (L : ℝ) := gmt20MixedDerivative (V L)
      (∀ᶠ L in atTop, AnalyticAt ℂ (V L) 0 ∧ ∀ h : 0 < L,
        (∀ᶠ M : ℕ in atTop, AnalyticAt ℂ (shell ⟨D,L,h,M⟩ g F j) 0) ∧
        Tendsto (fun M : ℕ => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ g F j))
          atTop (𝓝 (read L))) ∧
      (∀ᶠ L in atTop, HasSum (fun o => (s : ℂ)^2 *
        ∫ᵛ x, T L x ∂[ContinuousLinearMap.mul ℝ ℂ; A j a b L o]) (read L)) ∧
      Tendsto (fun L => packet9ShellScalarAt D g J j L - read L) atTop (𝓝 0)

/-- The shared recurrence output on one selected member. The physical
cutoff and period limits are at fixed depths. The auxiliary step also
holds simultaneously at every ordinary depth of the stopped window. -/
@[expose] def P267SharedRecurrence {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) : Prop :=
  ∃ d > (0 : ℝ), ∃ cap > (0 : ℝ),
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∃ Z : ℕ → ℝ → ℂ, P267OccurrenceRows D g cap Z ∧
        (∀ j, Tendsto (Z j) atTop (𝓝 (nativeStepRatio D (g : ℂ) j))) ∧
        (∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L,
          (∀ j ≤ H, Tendsto (fun M : ℕ => zAt ⟨D,L,h,M⟩ g j) atTop (𝓝 (Z j L))) ∧
          ∀ᶠ M : ℕ in atTop, ∀ j < H, P267Step ⟨D,L,h,M⟩ g j) ∧
        (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
          ∀ j < jointStop ⟨D,L,h,M⟩, P267Step ⟨D,L,h,M⟩ g j)

/-- The priced cut limits and scalar logarithm supply the exact auxiliary
order step used by both depth ranges. -/
theorem p267Step_of_groupedCutLimits (w : Window) (g : ℝ) (j : ℕ)
    (read : ℝ → (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
    (hSmall : (∑' p, E p) ≤ ENNReal.ofReal ((packet7C3Parameters w.D).sqrtDisc / 201))
    (hScalar : ∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0)
    (hVac : VacLog w g j)
    (hRead : ∀ᶠ B in atTop, ∀ r,
      HasSum (fun k : FiniteWindowGroupedCutIndex r => read B ⟨r, k⟩) (levelOrder w g j B r))
    (hBound : ∀ᶠ B in atTop, ∀ p, ‖read B p‖ₑ ≤ E p)
    (hLim : ∀ p, Tendsto (fun B => read B p) atTop (𝓝 (v p))) :
    P267Step w g j :=
  ⟨hScalar, hVac, finiteWindowLevelOrders_of_groupedCutLimits _ read v E
    ENNReal.ofReal_ne_top hSmall hRead hBound hLim⟩

/-- The auxiliary kinetic limit and both outgoing guards use the same
finite order price at each physical window. -/
theorem finiteWindow_kineticSuccessor_of_p267Step {w : Window} {g : ℝ} {j : ℕ}
    (h : P267Step w g j) :
    (∃ x : ℂ, Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B
      (ordinary w g (j+1) B)) atTop (𝓝 x)) ∧
    ‖zAt w g (j+1)‖ ≤ 1/201 ∧ ‖(1 + zAt w g (j+1))⁻¹‖ ≤ 201/200 := by
  obtain ⟨hScalar, hVac, v, E, hSmall, hBound, hLim⟩ := h
  obtain ⟨hRead, hGuard⟩ := slope_succ_of_orders w g j hScalar v E
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSmall) hSmall hVac hBound hLim
  exact ⟨⟨∑' r, v r, hRead⟩, hGuard⟩

/-- The fixed-depth projection is the selected level-order input. -/
theorem finiteWindowLevelOrderInput_of_p267SharedRecurrence
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    {P : VacuumPacketOneMember W support s b} (h : P267SharedRecurrence P) :
    FiniteWindowLevelOrderInput P := by
  obtain ⟨d, hd, cap, hcap, h⟩ := h
  refine ⟨d, hd, fun i g hg H => ?_⟩
  obtain ⟨Z, hRows, hNative, hFixed, hStop⟩ := h i g hg
  refine (hFixed H).mono fun L hL h => (hL h).2.mono fun M hM j hj _ _ => ?_
  obtain ⟨hScalar, hVac, v, E, hSmall, hBound, hLim⟩ := hM j hj
  exact ⟨v, E, hSmall, hVac, hBound, hLim⟩

/-- The moving-depth projection gives the auxiliary kinetic limit and guards
at every positive depth through the joint stop. The depth-zero inputs are
supplied separately by the seed. -/
theorem finiteWindow_preStop_kineticSuccessors_of_p267SharedRecurrence
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    {P : VacuumPacketOneMember W support s b} (h : P267SharedRecurrence P) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨D,L,hL,M⟩
        ∀ j < jointStop w,
          (∃ x : ℂ, Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius D) B
            (ordinary w g (j+1) B)) atTop (𝓝 x)) ∧
          ‖zAt w g (j+1)‖ ≤ 1/201 ∧ ‖(1 + zAt w g (j+1))⁻¹‖ ≤ 201/200 := by
  obtain ⟨d, hd, cap, hcap, h⟩ := h
  refine ⟨d, hd, ?_⟩
  intro i g hg D
  obtain ⟨Z, hRows, hNative, hFixed, hStop⟩ := h i g hg
  apply hStop.mono
  intro L hL hLp
  apply (hL hLp).mono
  intro M hM w j hj
  exact finiteWindow_kineticSuccessor_of_p267Step (w := w) (g := g) (j := j) (hM j hj)

/-- The occurrence projection feeds the selected anchored-shell binder
on the same member and with the same coupling and test radii. -/
theorem packet8_selectedAnchoredShell_of_p267SharedRecurrence
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (h : P267SharedRecurrence P.hRun.selection.P) :
    ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart P.hRun.selection.P i
        ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f := by
  obtain ⟨d, hd, cap, hcap, h⟩ := h
  let R : ℝ≥0 := ⟨d, hd.le⟩
  have hR : 0 < R := hd
  apply packet8_selectedAnchoredShell_of_comparedOccurrences P (O := SelectedP180ScalarOccurrence)
    hR hcap
  intro i g hg D
  have hg' : |g| < d := by
    have hNorm := NNReal.coe_lt_coe.mpr hg
    change ‖(g : ℂ)‖ < d at hNorm
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hNorm
  obtain ⟨Z, hRows, hNative, hFixed, hStop⟩ := h i g hg'
  obtain ⟨A, B, m, hm, hB, hA, hLim, hRead⟩ := hRows
  refine ⟨A, B, m, hm, hB, hA, hLim, ?_⟩
  intro j a b ψ J₁ J₂ hJ
  obtain ⟨hCut, hSum, hCompare⟩ := hRead j a b ψ J₁ J₂ hJ
  exact ⟨_, hSum, hCompare⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
