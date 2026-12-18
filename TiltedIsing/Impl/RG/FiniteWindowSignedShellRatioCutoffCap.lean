-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioCostLimit
public import TiltedIsing.Impl.RG.FiniteWindowStagedChecklist
import TiltedIsing.Impl.RG.FiniteWindowFixedStopTail
import TiltedIsing.Impl.RG.FiniteWindowStagedMaskWords
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixSelectedBounds
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixSignedVacua
import TiltedIsing.Impl.Reference.C3SeedPreparedKinetic

/-! # The ordinary cap under fixed-period cutoff removal -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped ENNReal Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- A change of the UV cutoff leaves both the ordinary presentations and
their costs at a fixed period and stage unchanged. -/
theorem stagedOrdinaryNuExt_eq_at_cutoffs (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (M N : ℕ) (H κ : ℝ) (j : ℕ) (A : PreparedCoords (⟨D,L,hL,M⟩ : Window)) :
    stagedOrdinaryNuExt ⟨D,L,hL,M⟩ H κ j A = stagedOrdinaryNuExt ⟨D,L,hL,N⟩ H κ j A := by
  have hLe (M N : ℕ) :
      stagedOrdinaryNuExt ⟨D,L,hL,M⟩ H κ j A ≤ stagedOrdinaryNuExt ⟨D,L,hL,N⟩ H κ j A := by
    let w₁ : Window := ⟨D,L,hL,M⟩
    let w₂ : Window := ⟨D,L,hL,N⟩
    let lift (τ : StagedTerm w₂) : StagedTerm w₁ :=
      ⟨τ.f, τ.two_le, τ.even_f, τ.β, τ.dirs, τ.kernel, τ.coeff, τ.dirs_len, τ.finite_variation⟩
    have hValue (l : List (StagedTerm w₂)) :
        stagedOrdinaryListValue (l.map lift) = stagedOrdinaryListValue l := by
      induction l with
      | nil => rfl
      | cons τ l ih =>
        simp only [stagedOrdinaryListValue, List.map_cons, List.sum_cons] at ih ⊢
        exact congrArg₂ (· + ·) rfl ih
    have hCost (l : List (StagedTerm w₂)) :
        ((l.map lift).map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w₁ H κ j τ.dirs τ.kernel).sum =
          (l.map fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w₂ H κ j τ.dirs τ.kernel).sum := by
      rw [List.map_map]
      rfl
    conv_rhs => unfold stagedOrdinaryNuExt
    refine le_iInf fun l => le_iInf fun hl => ?_
    exact (stagedOrdinaryNuExt_le w₁ H κ j (l.map lift) ((hValue l).trans hl)).trans_eq (hCost l)
  exact le_antisymm (hLe M N) (hLe N M)

/-- A regular fixed-shell ordinary cap passes through UV cutoff removal
with the ratios at the fixed period. The inherited cap is in the same
field weight and uses the physical, kinetically subtracted shell input. -/
theorem packet9FixedPrefix_prepared_cap_of_cutoff_limit
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (H κ t : ℝ)
    {m : ℕ} (F : Fourier m) (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1 / 2)
    (V : Alg (irDim (packet7InitialRadius D) L)) :
    let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    (∀ᶠ M : ℕ in atTop, j < jointStop (w M) ∧ stagedOrdinaryNuExt (w M) H κ j
      (packet9PreparedShellCoordinates (w M) g F j 0) ≤ ENNReal.ofReal t) →
    Tendsto (fun M => zAt (w M) g j) atTop (𝓝 z) →
    (∀ S : Finset (Fin (4 * irDim c L)), Tendsto
      (fun M => (basis _).coord S (logNormalized (W (w M) g F j 0)))
      atTop (𝓝 ((basis _).coord S V))) →
    stagedOrdinaryNuExt (w 0) H κ j (fun S =>
      (basis _).coord S (gmt20NativeShellInput P c L z V)) ≤ ENNReal.ofReal t := by
  classical
  intro w c P hCap hZ hV
  let a (M : ℕ) : PreparedCoords (w 0) := fun S =>
    (basis _).coord S (gmt20NativeShellInput P c L (zAt (w M) g j)
      (logNormalized (W (w M) g F j 0)))
  have hField : 1 + z ≠ 0 := by
    intro he
    have h := norm_sub_le (1 + z) z
    rw [add_sub_cancel_right, norm_one, he, norm_zero, zero_add] at h
    linarith
  have hDiv := (tendsto_const_nhds.add hZ).inv₀ hField
  apply stagedOrdinaryNuExt_le_of_tendsto (w := w 0) (F := atTop) (a := a) _ _ _ ENNReal.ofReal_lt_top
  · apply tendsto_pi_nhds.mpr
    intro S
    change Tendsto (fun M => (basis (irDim c L)).coord S
      (gmt20NativeShellInput P c L (zAt (w M) g j) (logNormalized (W (w M) g F j 0))))
        atTop (𝓝 ((basis (irDim c L)).coord S (gmt20NativeShellInput P c L z V)))
    simp only [packet7C3Prepared_coord_eq_sub_kinetic]
    let kinetic (a : IRPair c L) (x : ℂ) :=
      if {phiIdx (irEquiv c L a) false, phiIdx (irEquiv c L a) true} = S then
        x * P.dispersion a.2 (P.modeMomentum L a.1.val) else 0
    have hEach (a : IRPair c L) :
        Tendsto (fun M => kinetic a (zAt (w M) g j)) atTop (𝓝 (kinetic a z)) := by
      unfold kinetic
      split_ifs
      · exact hZ.mul tendsto_const_nhds
      · exact tendsto_const_nhds
    exact (hDiv.pow _).mul ((hV S).sub
      (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun a _ => hEach a)))
  · filter_upwards [hCap] with M hM
    rw [stagedOrdinaryNuExt_eq_at_cutoffs D L hL 0 M]
    simpa only [packet9PreparedShellCoordinates, if_pos hM.1] using hM.2

/-- The staged ordinary cap on the selected cutoff windows gives the
same cap through every fixed prefix after UV removal. The preparation
uses the cutoff-limit ratio at that period. -/
theorem packet9FixedPrefix_signedOrdinaryCap_of_cutoffCap
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) :
    ∃ t₀ > (0 : ℝ), ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ)
      {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
      (N : ℕ) (Z : ℕ → ℝ → ℂ) (H κ t : ℝ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let A (L : ℝ) (k : ℕ) :=
        gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g (fun j => Z j L) F k L 0
      20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → t ≤ t₀ →
      (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
        StagedStepGuards ⟨D,L,h,M⟩ g) →
      Packet9StagedOrdinaryCap D g J H κ t → Packet9JointStopVacua D g J →
      (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L,
        (∀ S : Finset (Fin (4 * irDim c L)), Tendsto
          (fun M => (basis (irDim c L)).coord S (logNormalized (W ⟨D,L,h,M⟩ g F 0 0)))
          atTop (𝓝 ((basis (irDim c L)).coord S (A L 0)))) ∧
        (∀ k < N, Tendsto (fun M => zAt ⟨D,L,h,M⟩ g k) atTop (𝓝 (Z k L)))) →
      ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ k < N,
        stagedOrdinaryNuExt ⟨D,L,h,0⟩ H κ k (fun S => (basis _).coord S
          (gmt20NativeShellInput Q c L (Z k L) (A L k))) ≤ ENNReal.ofReal t := by
  obtain ⟨t₀, ht₀, hFinite⟩ := packet9FixedPrefix_finiteBounds_of_ordinaryCap P
  refine ⟨t₀, ht₀, ?_⟩
  intro i g m J N Z H κ t D c Q F A hH hκ ht hGuard hCap hVac hCutoff
  have hSize (j : ℕ) : ∀ᶠ L : ℝ in atTop, 8 ≤ packet9TorusSize D L j := by
    have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    have hT : Tendsto (fun L => packet9TorusSize D L j) atTop atTop :=
      (tendsto_id.atTop_mul_const hs).atTop_div_const
        (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
    exact hT.eventually_ge_atTop 8
  filter_upwards [hSize 0, hSize N, hFinite i g J N H κ t hH hκ ht hGuard hCap hVac, hCap, hCutoff]
    with L hSize₀ hSizeN hBoundL hCapL hCutL hL
  obtain ⟨hUV, hZ⟩ := hCutL hL
  have hBound := hBoundL hL
  have h := (packet9FixedPrefix_signedPotential_tendsto_and_vacua_of_finiteBounds
    D g L hL N F (fun k => Z k L) hUV hZ hBound).1
  intro k hk
  have hz := le_of_tendsto (hZ k hk).norm (hBound.mono fun _ hM => (hM k hk).1)
  refine packet9FixedPrefix_prepared_cap_of_cutoff_limit D g L hL H κ t F k (Z k L) hz (A L k)
    ?_ (hZ k hk) (h k hk.le)
  filter_upwards [hCapL hL] with M hM
  have hkM := hk.trans_le (packet9_le_jointStop_of_torusSize D L hL M N hSize₀ hSizeN)
  exact ⟨hkM, hM k hkM⟩

/-- Localized presentations also identify across UV cutoffs at a fixed
period. This keeps the mark's spatial test unchanged. -/
theorem stagedNuExt_eq_at_cutoffs (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (M N : ℕ) (H : ℝ) (j : ℕ) (A : PreparedCoords (⟨D,L,hL,M⟩ : Window)) :
    stagedNuExt ⟨D,L,hL,M⟩ H j A = stagedNuExt ⟨D,L,hL,N⟩ H j A := by
  have hLe (M N : ℕ) :
      stagedNuExt ⟨D,L,hL,M⟩ H j A ≤ stagedNuExt ⟨D,L,hL,N⟩ H j A := by
    let w₁ : Window := ⟨D,L,hL,M⟩
    let w₂ : Window := ⟨D,L,hL,N⟩
    let lift (τ : StagedTerm w₂) : StagedTerm w₁ :=
      ⟨τ.f, τ.two_le, τ.even_f, τ.β, τ.dirs, τ.kernel, τ.coeff, τ.dirs_len, τ.finite_variation⟩
    have hValue (l : List (StagedTerm w₂)) :
        stagedListValue (l.map lift) = stagedListValue l := by
      induction l with
      | nil => rfl
      | cons τ l ih =>
        simp only [stagedListValue, List.map_cons, List.sum_cons] at ih ⊢
        exact congrArg₂ (· + ·) rfl ih
    have hCost (l : List (StagedTerm w₂)) :
        stagedListMass H j (l.map lift) = stagedListMass H j l := by
      simp only [stagedListMass, List.map_map]
      rfl
    conv_rhs => unfold stagedNuExt
    refine le_iInf fun l => le_iInf fun hl => ?_
    exact (stagedNuExt_le H j (l.map lift) ((hValue l).trans hl)).trans_eq (hCost l)
  exact le_antisymm (hLe M N) (hLe N M)

/-- A uniform cutoff price and tame finite marked jets give the same
marked price and tameness at their fixed-period coordinate limit. -/
theorem packet9FixedPrefix_marked_price_of_cutoff_limit (D : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) (H B : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    let w (M : ℕ) : Window := ⟨D,L,hL,M⟩
    ∀ (Y : ℕ → PreparedCoords (w 0)) (Ylim : PreparedCoords (w 0)),
      Tendsto Y atTop (𝓝 Ylim) →
      (∀ᶠ M : ℕ in atTop, Y M ∈ PreparedTame (w M) ∧
        stagedSeminormOf (w M) H j (Y M) ≤ B) →
      Ylim ∈ PreparedTame (w 0) ∧ stagedSeminormOf (w 0) H j Ylim ≤ B := by
  intro w Y Ylim hY hBound
  have hProjection : Tendsto (fun M => stagedLowModeProjection (w 0) (Y M)) atTop
      (𝓝 (stagedLowModeProjection (w 0) Ylim)) :=
    (stagedLowModeProjection (w 0)).continuous_of_finiteDimensional.continuousAt.tendsto.comp hY
  constructor
  · intro S hS
    apply tendsto_nhds_unique ((tendsto_pi_nhds.mp hY) S)
    apply tendsto_const_nhds.congr'
    exact hBound.mono fun M hm => (hm.1 S hS).symm
  · have hCap : ∀ᶠ M : ℕ in atTop,
        stagedNuExt (w 0) H j (stagedLowModeProjection (w 0) (Y M)) ≤ ENNReal.ofReal B := by
      filter_upwards [hBound] with M hM
      rw [stagedNuExt_eq_at_cutoffs D L hL 0 M]
      change stagedNuExt (w M) H j (stagedLowModeProjection (w M) (Y M)) ≤ _
      rw [← ENNReal.ofReal_toReal (packet9StagedPresentationSpans H (w M) j (Y M))]
      exact ENNReal.ofReal_le_ofReal hM.2
    have hLimit := stagedNuExt_le_of_tendsto (w 0) H j ENNReal.ofReal_lt_top hProjection hCap
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLimit).trans_eq (ENNReal.toReal_ofReal hB)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
