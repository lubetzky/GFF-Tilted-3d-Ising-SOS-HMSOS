-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTestedJetInduction
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import all TiltedIsing.Impl.RG.FiniteWindowShellReadoutSlim
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.RG.FiniteWindowTelescopeStep
import all TiltedIsing.Impl.RG.DressedReferenceParity
import Mathlib.Tactic

/-! # The mixed jets of the prepared coordinates are even and have zero scalar part 

The multilinear bounds of `FiniteWindowTestedJetInduction.lean` are required only on the set
`PreparedTame w` of coordinate vectors with zero scalar coordinate and no odd exterior
coordinate: the prepared coordinates `U_j(t)` are even for every `t` (`packet9_history_even`) and
have zero scalar part near `t = 0` (`scalarPart_logNormalized`), whence so do all their mixed jets
at `0` (`packet9PreparedJetsIn_tame_slim`). -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Grassmann
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The coordinate vectors with zero scalar coordinate and no odd exterior coordinate. -/
def PreparedTame (w : Window) : Set (PreparedCoords w) :=
  {a | ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)),
    (S = ∅ ∨ ¬ Even S.card) → a S = 0}

/-- The prepared coordinates have no odd exterior coordinate. -/
theorem packet9PreparedShellCoordinates_odd (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (j : ℕ) (t : Fin m → ℂ) (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (hS : ¬ Even S.card) : packet9PreparedShellCoordinates w g F j t S = 0 := by
  have hV := normalizedLog_even (packet9_history_even w g F j t)
  unfold packet9PreparedShellCoordinates
  by_cases hr : j < jointStop w
  · simp only [hr, if_true]
    exact (Module.Basis.coord_apply _ _ _).trans
      (packet9TS_even_repr (packet9ReferenceShellInput_even w.D w.L (zAt w g j) hV) S hS)
  · simp only [hr, if_false]
    exact (Module.Basis.coord_apply _ _ _).trans (packet9TS_even_repr hV S hS)

/-- The scalar coordinate of the prepared coordinates vanishes near `t = 0`, under the slim
regularity. -/
theorem packet9PreparedShellCoordinates_scalar_eventually_zero (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    ∀ᶠ t in 𝓝 (0 : Fin m → ℂ), packet9PreparedShellCoordinates w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j t ∅ = 0 := by
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  let X := fun t : Fin m → ℂ => scalarPart (W w g F j t)
  let A : (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i
  have ha (t : Fin m → ℂ) : A t = fun i _ => t i := rfl
  have hcoords := packet9PilotAmplitudeHistory_algCoordsAnalytic_slim w g J hreg j hj
  have hX : ContinuousAt X 0 := by
    have h := (hcoords ∅).comp_of_eq (A.analyticAt 0) A.map_zero
    have hx : X = (fun a => scalarPart (packet9PilotAmplitudeHistory w g J a j)) ∘ A := by
      funext t
      simp only [X, Function.comp_apply, ha, packet9PilotAmplitudeHistory_allModes_eq_W, F]
    exact hx.symm ▸ h.continuousAt
  have hne : ∀ᶠ t in 𝓝 (0 : Fin m → ℂ), X t ≠ 0 :=
    hX.eventually_ne (hreg.vacuum j hj)
  filter_upwards [hne] with t ht
  have hV := scalarPart_logNormalized ht
  by_cases hr : j < jointStop w
  · change scalarPart (if j < jointStop w then _ else logNormalized (W w g F j t)) = 0
    rw [ite_eq_left hr]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero _ _ _ _ _ hV
  · change scalarPart (if j < jointStop w then _ else logNormalized (W w g F j t)) = 0
    rw [ite_eq_right hr]
    exact hV

/-- All the mixed jets of the prepared coordinates at `0` lie in `PreparedTame w`, under the slim
regularity. -/
theorem packet9PreparedJetsIn_tame_slim (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    Packet9PreparedJetsIn w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
      (fun _ => PreparedTame w) := by
  intro j hj n v S hS
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  let U := packet9PreparedShellCoordinates w g F j
  have hU : ContDiffAt ℂ n U 0 :=
    (packet9PreparedShellCoordinates_analyticAt_slim w g J j hj hreg).contDiffAt
  have hz : (fun t => U t S) =ᶠ[𝓝 (0 : Fin m → ℂ)] fun _ => 0 := by
    rcases hS with rfl | hodd
    · exact packet9PreparedShellCoordinates_scalar_eventually_zero w g J j hj hreg
    · exact Eventually.of_forall fun t => packet9PreparedShellCoordinates_odd w g F j t S hodd
  let Q : PreparedCoords w →L[ℂ] ℂ := ContinuousLinearMap.proj S
  have hproj := congrArg (fun D => D v) (Q.iteratedFDeriv_comp_left hU le_rfl)
  have hzero := (hz.iteratedFDeriv ℂ n).eq_of_nhds
  change iteratedFDeriv ℂ n U 0 v S = 0
  rw [← show iteratedFDeriv ℂ n (fun t => U t S) 0 v = iteratedFDeriv ℂ n U 0 v S from hproj,
    hzero]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [iteratedFDeriv_const_of_ne hn]
    rfl


/-- The analytic inputs of the tested-shell bound at rate `q`, on the even scalar-free coordinates,
with stage-indexed seminorms: a rate `θ < q`, coefficient sequences `c`, `r` with
`c 1 ≤ θ`, stage-`0` bounds `B`, and for each window `w` seminorms `ν w j` on the prepared
coordinates such that, eventually in `L`, for every `h: 0 < L`, eventually in `M`, the prepared
steps `j < N` satisfy `ν w (j+1) (D^n Φ_j y) ≤ c n ∏ ν w j (y i)` and the roots `j ≤ N` satisfy
`‖D^n R_j y‖ ≤ r n ∏ ν w j (y i)` on tuples in `PreparedTame`, and the stage-`0` jets are
`ν w 0`-bounded by `B`. -/
def Packet9StagedJetEstimates (q : ℝ) (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∃ (θ : ℝ) (c r B : ℕ → ℝ) (ν : ∀ w : Window, ℕ → Seminorm ℂ (PreparedCoords w)),
    0 ≤ θ ∧ θ < q ∧ c 1 ≤ θ ∧ (∀ n, 0 ≤ c n) ∧ (∀ n, 0 ≤ r n) ∧
    ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
      (∀ j < jointStop ⟨D,L,h,M⟩, Packet9PreparedStepBounds ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) (fun _ => PreparedTame ⟨D,L,h,M⟩)
        (ν ⟨D,L,h,M⟩) c j) ∧
      (∀ j ≤ jointStop ⟨D,L,h,M⟩, Packet9PreparedRootBounds ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) (fun _ => PreparedTame ⟨D,L,h,M⟩)
        (ν ⟨D,L,h,M⟩) r j) ∧
      (∀ k, 0 < k → ∀ a : Fin k → Fin m, packet9PreparedJetMass ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) (ν ⟨D,L,h,M⟩) 0 a ≤ B k)

/-- The joint-stop tested-shell bound at rate `q < 1` from the guards, the vacua and the analytic
inputs `Packet9StagedJetEstimates`: no further hypothesis on the jets is needed. -/
theorem packet9JointStopTestedShellBoundAt_of_stagedJetEstimates {q : ℝ} (hq1 : q < 1)
    (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hGuard : Packet9JointStopGuards D u J) (hVac : Packet9JointStopVacua D u J)
    (hTerm : Packet9JointStopTerminalVacuum D u J) (hJet : Packet9StagedJetEstimates q D u J) :
    Packet9JointStopTestedShellBoundAt q D u J := by
  obtain ⟨θ, c, r, B, ν, hθ0, hθq, hc1, hc, hr, hev⟩ := hJet
  have hq0 : 0 ≤ q := hθ0.trans hθq.le
  refine ⟨∑ p : OrderedFinpartition m, r p.length * decayConst c θ q B m ^ p.length,
    Finset.sum_nonneg fun p _ => mul_nonneg (hr _) (pow_nonneg (decayConst_nonneg _ _ _ _ _) _),
    ?_⟩
  filter_upwards [hGuard, hVac, hTerm, hev] with L hg hv ht he h
  filter_upwards [hg h, hv h, ht h, he h] with M g v t hM
  obtain ⟨hstep, hroot, hbase⟩ := hM
  have hreg : Packet9TelescopeRegularity ⟨D,L,h,M⟩ u
      (packet9BareProfileFourier J (packet9InitialDensity D u)) (jointStop ⟨D,L,h,M⟩) :=
    ⟨v, g.1, g.2, t⟩
  have hT : Packet9PreparedJetsIn ⟨D,L,h,M⟩ u
      (packet9BareProfileFourier J (packet9InitialDensity D u)) (fun _ => PreparedTame ⟨D,L,h,M⟩) :=
    packet9PreparedJetsIn_tame_slim ⟨D,L,h,M⟩ u J hreg
  have hdec := packet9_preparedJetMass_decay ⟨D,L,h,M⟩ u J (fun _ => PreparedTame ⟨D,L,h,M⟩)
    (ν ⟨D,L,h,M⟩) B hq1 hθ0 hθq hc1 hc hreg hT hstep hbase m
  intro j hj
  exact packet9_comparisonShell_le_of_decay ⟨D,L,h,M⟩ u hm J (fun _ => PreparedTame ⟨D,L,h,M⟩)
    (ν ⟨D,L,h,M⟩) hr hq0 hq1.le (decayConst_nonneg _ _ _ _ _) hreg hT j hj (hroot j hj)
    fun s hs hsm a => hdec s hs hsm a j hj

/-- The joint-stop hypothesis at rate `q < 1` from the guards, the two vacua and the analytic
inputs of the induction on source subsets: the hypothesis of
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_jointStopAt_eventual`. -/
theorem packet9JointStopBoundAt_of_stagedJetEstimates {q : ℝ} (hq1 : q < 1)
    (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hGuard : Packet9JointStopGuards D u J) (hVac : Packet9JointStopVacua D u J)
    (hTerm : Packet9JointStopTerminalVacuum D u J) (hJet : Packet9StagedJetEstimates q D u J) :
    Packet9JointStopBoundAt q D u J :=
  packet9JointStopBoundAt_of_estimates D u J hGuard hVac hTerm
    (packet9JointStopTestedShellBoundAt_of_stagedJetEstimates hq1 D u hm J hGuard hVac hTerm hJet)

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
