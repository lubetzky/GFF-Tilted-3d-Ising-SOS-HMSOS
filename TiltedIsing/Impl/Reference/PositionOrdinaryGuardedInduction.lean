-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryMatchedSuccessor
import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryContactCharge
import TiltedIsing.Impl.Reference.QuarticPrefixBootstrap
import Mathlib.Tactic

/-! # Guarded receiving induction with finite-prefix quartic forcing -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite-prefix quartic bootstrap can use the new signed shell
readouts before it constructs the outgoing receiving rows. -/
theorem selectedPositionOrdinaryTrack_induction_of_guardedEndpointIncrement
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2)
      (κ ρ η A C ε : ℝ),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let T (L : ℝ) := c/2*L
    let lab j := (nativePositionTrackLabels base j).2
    let U := nativePositionTorusTrack base D g 0 u
    let Y := nativePositionPlaneTrack base D g 1 0 v
    let m j := nativeJetPlaneFamilyMass ((lab j).degree 0) κ ρ (R j) (R j) ((lab j).directions 0) (Y j 0)
    let z := nativeStepRatio D g
    let q j := packet7C3ComplexQuartic D j g
    let τ := decay (1/2)
    let σ := decay (3/4)
    let Q := A + 2*C*(1+ε*A)/(1-τ)
    let rows j := ∀ᶠ L in atTop, ∀ (ht : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      let mask := nativeReceivingLowModeProjection c L j
      (∀ X, read (mask X) = read X) →
      HasSum (fun l => read (nativePositionTorusTrackRow base D j L ht 0 (U j L) l))
        (read (mask (nativePositionTorusTrackTarget D g 1 0 j L 0)))
    let cmp j := Tendsto (fun L => nativeJetFamilyMassAt ((lab j).degree 0) (T L) κ ρ
      (R j) (R j) ((lab j).directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0)
    let vac j := ∀ᶠ L in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0
    let contact j := ∀ l : NativePositionLocalLabel 0,
      nativePositionShellTaylorContacts (lab j) (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) 0 l -
        nativePositionKineticContacts D g (j+1) 0 l = nativePositionPrescribedContacts D g 1 (j+1) 0 l
    let inc j := ‖q (j+1) - q j‖ ≤ C*(‖g‖ + ‖q j‖^2)*τ^j +
      C*ε*∑ k ∈ Finset.range j, σ^(j-k)*‖q (k+1) - q k‖
    ∀ endpoint : ℕ → Prop, ‖g‖ < δ → 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ → 0 < η → η ≤ 1/201 →
    (∀ l, PlaneFlavourNeutral D (base.2.colors 0 l) ∨ v 0 l = 0) →
    (∀ a l k, (base.2.directions a l k).length ≤ 2) →
    ‖z 0‖ ≤ η → rows 0 → cmp 0 → 0 ≤ A → 0 ≤ C → 0 ≤ ε → ‖q 0‖ ≤ A*‖g‖ →
    C*ε*((1-τ)⁻¹+(1-σ/τ)⁻¹) ≤ 1/2 → Q*‖g‖ ≤ ε →
    (∀ j, (∀ k ≤ j, ‖z k‖ ≤ η ∧ ‖q k‖ ≤ Q*‖g‖) →
      m j ≤ ENNReal.ofReal (min (1/(8*θ)) (min 1 ((ρ*Real.sqrt (1/2))^2*η/(72*(N+8*θ+1)))))) →
    (∀ j, (∀ k ≤ j, ‖z k‖ ≤ η ∧ ‖q k‖ ≤ Q*‖g‖) → ‖z (j+1)‖ ≤ η →
      z (j+1) = -(Complex.I * nativePositionKineticContactSeriesP (lab j) D g j (Y j)) →
      contact j → endpoint j) →
    (∀ j, (∀ k ≤ j, ‖z k‖ ≤ η ∧ ‖q k‖ ≤ Q*‖g‖) → (∀ k ≤ j, endpoint k) → inc j) →
    ∀ j, ‖z j‖ ≤ η ∧ ‖q j‖ ≤ Q*‖g‖ ∧ rows j ∧ cmp j ∧ vac j ∧ m j < ⊤ ∧
      LocalValuesConverge c (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        c packet7Gaussian g (j+1)) ∧ contact j ∧ endpoint j ∧ inc j := by
  obtain ⟨θ,Γ,N,κₛ,δ,hθ,hΓ,hN,hκₛ,hδ,hSucc⟩ :=
    selectedPositionOrdinaryTrack_succ_of_neutralComparison P
  obtain ⟨κₙ,hκₙ,hNeutral⟩ := selectedPositionPlaneTrack_neutral_zero_of_prefixMass_and_seed P
  refine ⟨θ,Γ,N,min κₛ κₙ,δ,hθ,hΓ,hN,lt_min hκₛ hκₙ,hδ,?_⟩
  intro i g base u v κ ρ η A C ε D c R T lab U Y m z q τ σ Q rows cmp vac contact inc endpoint
    hg hκ hκcap hρ hη hη' hSeed hDirs hz₀ hRows₀ hCmp₀ hA hC hε hq₀ hFeedback hSmall hMass hEndpoint hIncrement
  have hρpos : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hστ : σ < τ := by
    dsimp [σ, τ, decay]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hBound (J : ℕ) (hInc : ∀ j < J, inc j) : ∀ j ≤ J, ‖q j‖ ≤ Q*‖g‖ :=
    (packet7C3_quarticBootstrap_of_prefixIncrementInequality_upTo q J (decay_pos _)
      (decay_lt_one (by norm_num)) (decay_pos _).le hστ hA hC hε (norm_nonneg _) hq₀
      hFeedback hSmall (fun j hj _ => hInc j hj)).1
  have hRec : ∀ J, (∀ k ≤ J, ‖z k‖ ≤ η ∧ ‖q k‖ ≤ Q*‖g‖) ∧
      rows J ∧ cmp J ∧ vac J ∧ ∀ k < J, endpoint k ∧ inc k := by
    intro J
    induction J with
    | zero =>
      exact ⟨fun k hk => Nat.eq_zero_of_le_zero hk ▸ ⟨hz₀, hBound 0 (by simp) 0 le_rfl⟩,
        hRows₀,hCmp₀,Eventually.of_forall (by simp),by simp⟩
    | succ j ih =>
      obtain ⟨hGuard,hRows,hCmp,hVac,hPrefix⟩ := ih
      have hNeutralj := hNeutral i g 1 j base v hDirs hSeed hκ.le
        (hκcap.trans (min_le_right ..)) hρpos
        (fun k hk => ((hGuard k hk).1.trans hη').trans (by norm_num))
        (fun k hk => (hMass k fun l hl => hGuard l (hl.trans hk)).trans_lt ENNReal.ofReal_lt_top) j le_rfl
      obtain ⟨hz,hScalar,hLocal,hContact,hVac',hCmp',hRows'⟩ :=
        hSucc i g j base u v κ ρ η hg hκ (hκcap.trans (min_le_left ..)) hρ hη hη' hDirs
          hNeutralj ((hGuard j le_rfl).1.trans hη') hRows hVac hCmp (hMass j hGuard)
      have hEnd : ∀ k ≤ j, endpoint k := fun k hk =>
        (Nat.lt_or_eq_of_le hk).elim (fun h => (hPrefix k h).1)
          (fun h => h ▸ hEndpoint j hGuard hz hScalar hContact)
      have hInc : ∀ k < j+1, inc k := fun k hk =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (fun h => (hPrefix k h).2)
          (fun h => h ▸ hIncrement j hGuard hEnd)
      have hGuard' : ∀ k ≤ j+1, ‖z k‖ ≤ η ∧ ‖q k‖ ≤ Q*‖g‖ := fun k hk =>
        ⟨(Nat.lt_or_eq_of_le hk).elim (fun hl => (hGuard k (Nat.le_of_lt_succ hl)).1)
          (fun he => he ▸ hz), hBound _ hInc k hk⟩
      exact ⟨hGuard',hRows' ((hMass _ hGuard').trans_lt ENNReal.ofReal_lt_top),hCmp',hVac',fun k hk => ⟨hEnd k (Nat.le_of_lt_succ hk),hInc k hk⟩⟩
  intro j
  obtain ⟨hGuard,hRows,hCmp,hVac,hPrefix⟩ := hRec j
  have hNeutralj := hNeutral i g 1 j base v hDirs hSeed hκ.le
    (hκcap.trans (min_le_right ..)) hρpos
    (fun k hk => ((hGuard k hk).1.trans hη').trans (by norm_num))
    (fun k hk => (hMass k fun l hl => hGuard l (hl.trans hk)).trans_lt ENNReal.ofReal_lt_top) j le_rfl
  obtain ⟨hz,hScalar,hLocal,hContact,_,_,_⟩ :=
    hSucc i g j base u v κ ρ η hg hκ (hκcap.trans (min_le_left ..)) hρ hη hη' hDirs
      hNeutralj ((hGuard j le_rfl).1.trans hη') hRows hVac hCmp (hMass j hGuard)
  have hEnd : ∀ k ≤ j, endpoint k := fun k hk =>
    (Nat.lt_or_eq_of_le hk).elim (fun h => (hPrefix k h).1)
      (fun h => h ▸ hEndpoint j hGuard hz hScalar hContact)
  exact ⟨(hGuard j le_rfl).1,(hGuard j le_rfl).2,hRows,hCmp,hVac,
    (hMass j hGuard).trans_lt ENNReal.ofReal_lt_top,hLocal,hContact,hEnd j le_rfl,hIncrement j hGuard hEnd⟩

end TiltedIsing.Impl.Reference.Packet7R1
