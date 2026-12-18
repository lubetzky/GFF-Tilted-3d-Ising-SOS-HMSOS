-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusTrackBounds
public import TiltedIsing.Impl.Reference.NativeSuccessorVacuumSummation
public import TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.SelectedOrdinaryFirstInput
import Mathlib.Tactic

/-! # The run guards of the torus track are produced by the step

`NativePositionTorusTrackBoundsAt` contains three run guards besides the
size bounds: the ultraviolet vacuum, the receiving vacua at depths `k ≤ p`,
and summability of the scalar logarithm coefficients at depth `p`. None of
them is an independent state component:

* the ultraviolet guard does not depend on the depth; it holds on a
  coupling disc (`selectedNativeUV_vacuum_eventually_ne_zero`);
* the scalar logarithm at depth `p` is summable as soon as the incoming
  ordinary rows of the track read the shell input on the receiving mask
  and have small activity (`selectedNativeVacuumLog_summable_of_labelledInput`);
* the receiving vacuum at depth `p` is then nonzero
  (`nativeOrdinarySuccessor_coord_hasSum_of_vacuumLog`), so the vacua at
  depths `k < p + 1` are re-produced from those at `k < p`.

The size bounds alone, `NativePositionTorusTrackSizeBoundsAt`, together
with the receiving rows and the vacua below the current depth therefore
give the full bounds (`nativePositionTorusTrackBoundsAt_of_sizeBounds`),
and along the track the vacua are carried from one depth to the next
(`selectedPositionTorusTrack_bounds_of_sizeBounds`). -/

public section

open Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The size bounds of `NativePositionTorusTrackBoundsAt` without its three
run guards (ultraviolet vacuum, receiving vacua, scalar-logarithm
summability). -/
@[expose] def NativePositionTorusTrackSizeBoundsAt
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (θ Γ κ₀ : ℝ) (j₀ j : ℕ)
    (U : ℝ → NativePositionWords (nativePositionTrackLabels base j).2) : Prop :=
  let p := j₀ + j
  let c := packet7InitialRadius D
  let R := ((2 : ℝ)^p)⁻¹
  let labels := (nativePositionTrackLabels base j).2
  let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
  let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g p)⁻¹
  ‖nativeStepRatio D g p‖ ≤ 1/2 ∧
  ∀ᶠ L : ℝ in atTop, 0 < L ∧
    ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
    let T := c/2*L
    1 ≤ T ∧
    ∃ κ a₀ A ρ ρ' : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 0 < a₀ ∧ 0 < A ∧ a₀ + A/4 ≤ A ∧
      Γ ≤ (A/4)^2 ∧ a₀ + 4 * Real.sqrt Γ ≤ A ∧ 0 < ρ ∧ 0 < ρ' ∧
      (∀ n i, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(U L n i).variation) < ⊤) ∧
      (∀ n, (∑' i, nativeJetMass T κ A R R (labels.directions n i)
        (d n ^ (labels.degree n i/2) • U L n i)) < ⊤) ∧
      ENNReal.ofReal θ * (∑' i, nativeJetMass T κ A R R (labels.directions 0 i)
        (d 0 ^ (labels.degree 0 i/2) • U L 0 i)) ≤ 1/2 ∧
      (∀ n, nativeJetFamilyMass (labels.degree n) T κ ρ' R R (labels.directions n) (U L n) < ⊤) ∧
      (∀ n, nativeJetFamilyMass (new.degree n) T κ ρ (R/2) (R/2) (new.directions n)
        (nativePositionShellRowsT_withContacts labels D g p L (U L) n) < ⊤)

/-- **Scalar-logarithm summability from the incoming rows.** At depth
`p = j₀ + j`, ordinary rows of a track family that read the native shell
input on the receiving mask and have small activity at a weight
`ρ ≥ 16√Γ` make the scalar logarithm coefficients of the actual native
shell absolutely summable. -/
theorem nativePositionTorus_vacuumLog_summable_of_rows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j₀ j : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (U : ℝ → NativePositionWords (nativePositionTrackLabels base j).2),
      let D := packet7C3SelectedChart M i
      let p := j₀ + j
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^p)⁻¹
      let labels := (nativePositionTrackLabels base j).2
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      ‖nativeStepRatio D g p‖ ≤ 1/2 →
      Packet7R1LatticeReceivingRows D (fun j => j₀ + j) (nativePositionTorusTrackRow base D)
        (nativePositionTorusTrackTarget D g w j₀) j U →
      ∀ᶠ L : ℝ in atTop, ∀ (_ : 0 < c/2*L) [Fact (0 < R*(c/2*L))] (κ ρ : ℝ), 0 ≤ κ →
        16 * Real.sqrt Γ ≤ ρ →
        nativeJetFamilyMass (labels.degree 0) (c/2*L) κ ρ R R (labels.directions 0) (U L 0) < ⊤ →
        ENNReal.ofReal θ * nativeJetFamilyMass (labels.degree 0) (c/2*L) κ ρ R R
          (labels.directions 0) (U L 0) ≤ (2 : ℝ≥0∞)⁻¹ →
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L p)
          (substitute (gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g p)
            (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
              p L))) n)‖) := by
  obtain ⟨Γ, θ, hΓ, hθ, H⟩ := selectedNativeVacuumLog_summable_of_labelledInput M
  refine ⟨Γ, θ, hΓ, hθ, ?_⟩
  intro i g w j₀ j base U D p c R labels hBase hz hRows
  filter_upwards [hRows, eventually_gt_atTop (0 : ℝ)] with L hRowsL hL
  intro hT _ κ ρ hκ hρ hFin hSmall
  have : Fact (0 < c/2*L) := ⟨hT⟩
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase j 0
  have hρpos : 0 < ρ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt Γ := by
      have h := Real.sqrt_le_sqrt hΓ
      rwa [Real.sqrt_one] at h
    linarith
  have hR : 0 < R := by positivity
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  have (l : (nativePositionTrackLabels base j).1 0) :
      MeasureTheory.IsFiniteMeasure (U L 0 l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top (c/2*L) κ ρ R R hκ hρpos hR
      (labels.positive 0 l) (labels.directions 0 l) (U L 0 l)
      ((ENNReal.le_tsum l).trans_lt hFin)
  have hYs (v : Finset (Fin (4*irDim c L))) :=
    summable_maskedCoord_of_mass (labels.degree 0) (labels.positive 0) c L (c/2*L) κ ρ R p
      hκ hρpos hR a (labels.colors 0) (labels.directions 0) hDirs (U L 0) hFin v
  have hY (v : Finset (Fin (4*irDim c L))) :=
    hasSum_maskedCoord_of_maskedReads c L p
      (nativePositionTorusTrackRow base D j L hT 0 (U L))
      (nativePositionTorusTrackTarget D g w j₀ j L 0) (hRowsL hT 0) v
  have hMass : (∑' l, ordinaryJetMass (c/2*L) κ ρ R R (labels.directions 0 l) (U L 0 l)) =
      nativeJetFamilyMass (labels.degree 0) (c/2*L) κ ρ R R (labels.directions 0) (U L 0) := rfl
  exact H i g p hL hz κ ρ hκ hρ (labels.degree 0) (labels.positive 0) (labels.even 0)
    (labels.colors 0) (labels.directions 0) hDirs (U L 0) (hMass ▸ hFin) (hMass ▸ hSmall)
    hYs hY

/-- The receiving vacua below depth `p + 1` from the vacua below depth `p`
and the summability of the scalar logarithm at depth `p`, under the
ultraviolet guard. -/
theorem nativeReceivingVacuum_ne_zero_succ_of_vacuumLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (p : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < p, nativeReceivingVacuum D g L k ≠ 0)
    (hLog : Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L p)
      (substitute (gmt20NativeShellInput (packet7C3Parameters D) (packet7InitialRadius D) L
        (nativeStepRatio D g p) (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian g p L))) n)‖)) :
    ∀ k < p + 1, nativeReceivingVacuum D g L k ≠ 0 := by
  have hp := (nativeOrdinarySuccessor_coord_hasSum_of_vacuumLog D g L p hUV hIR hLog).1
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
  · exact hIR k hk
  · exact hp

/-- The receiving vacua below depth `j₀ + j + 1` are part of the bounds at
step `j`: they are the vacuum state handed to step `j + 1`. -/
theorem NativePositionTorusTrackBoundsAt.vacuum
    {base : Σ I : Fin 2 → Type, NativePositionWordLabels I}
    {D : AdaptedInfraredCutoffData} {g : ℂ} {θ Γ κ₀ : ℝ} {j₀ j : ℕ}
    {U : ℝ → NativePositionWords (nativePositionTrackLabels base j).2}
    (h : NativePositionTorusTrackBoundsAt base D g θ Γ κ₀ j₀ j U) :
    ∀ᶠ L : ℝ in atTop, ∀ k < j₀ + j + 1, nativeReceivingVacuum D g L k ≠ 0 := by
  obtain ⟨-, hEv⟩ := h
  filter_upwards [hEv] with L hL
  obtain ⟨hL0, hL⟩ := hL
  have hc : 0 < packet7InitialRadius D / 2 * L := mul_pos (half_pos (packet7Radius_pos D)) hL0
  have hR : 0 < ((2 : ℝ)^(j₀+j))⁻¹ := by positivity
  exact (@hL ⟨hc⟩ ⟨mul_pos hR hc⟩ ⟨mul_pos (half_pos hR) hc⟩).2.2.1

/-- **The full torus bounds from the size bounds.** On a coupling disc, for
constants `θ ≥ θ₀` and `Γ ≥ Γ₀`, the size bounds at step `j`, the
receiving rows of the incoming family at step `j` and the receiving vacua
below depth `j₀ + j` give `NativePositionTorusTrackBoundsAt` at step `j`:
the ultraviolet guard holds on the disc, the scalar logarithm at depth
`j₀ + j` is summable by the rows and the activity bound, and hence the
receiving vacuum at depth `j₀ + j` is nonzero. -/
theorem nativePositionTorusTrackBoundsAt_of_sizeBounds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ θ₀ Γ₀ δ : ℝ, 0 < θ₀ ∧ 1 ≤ Γ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j₀ j : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (U : ℝ → NativePositionWords (nativePositionTrackLabels base j).2), ‖g‖ < δ →
      let D := packet7C3SelectedChart M i
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      ∀ θ Γ κ₀ : ℝ, θ₀ ≤ θ → Γ₀ ≤ Γ →
      NativePositionTorusTrackSizeBoundsAt base D g θ Γ κ₀ j₀ j U →
      Packet7R1LatticeReceivingRows D (fun j => j₀ + j) (nativePositionTorusTrackRow base D)
        (nativePositionTorusTrackTarget D g w j₀) j U →
      (∀ᶠ L : ℝ in atTop, ∀ k < j₀ + j, nativeReceivingVacuum D g L k ≠ 0) →
      NativePositionTorusTrackBoundsAt base D g θ Γ κ₀ j₀ j U := by
  obtain ⟨Γv, θv, hΓv, hθv, HS⟩ := nativePositionTorus_vacuumLog_summable_of_rows M
  obtain ⟨du, hdu, L₀, HU⟩ := selectedNativeUV_vacuum_eventually_ne_zero M
  refine ⟨θv, 16 * Γv, du, hθv, by linarith, hdu, ?_⟩
  intro i g w j₀ j base U hg D hBase θ Γ κ₀ hθ hΓ hSize hRows hVac
  obtain ⟨hz, hEv⟩ := hSize
  refine ⟨hz, ?_⟩
  filter_upwards [HS i g w j₀ j base U hBase hz hRows, hEv, hVac, eventually_ge_atTop L₀]
    with L hSumL hL hVacL hL₀
  obtain ⟨hL0, hL⟩ := hL
  refine ⟨hL0, ?_⟩
  intro i1 i2 i3
  obtain ⟨hT1, κ, a₀, A, ρ, ρ', hκ, hκc, ha₀, hA, hRes, hGram, hRes', hρ, hρ',
    hSpatial, hPrice, hSmall, hInc, hOut⟩ := @hL i1 i2 i3
  have hUV := HU i g hg.le L hL₀
  -- the activity at weight `A` is the ordinary family mass
  have hEq : (∑' l, nativeJetMass (packet7InitialRadius D/2*L) κ A ((2 : ℝ)^(j₀+j))⁻¹
      ((2 : ℝ)^(j₀+j))⁻¹ ((nativePositionTrackLabels base j).2.directions 0 l)
      ((if (0 : Fin 2) = 0 then (1 : ℂ) else (nativeDivisor D g (j₀+j))⁻¹) ^
        ((nativePositionTrackLabels base j).2.degree 0 l / 2) • U L 0 l)) =
      nativeJetFamilyMass ((nativePositionTrackLabels base j).2.degree 0)
        (packet7InitialRadius D/2*L) κ A ((2 : ℝ)^(j₀+j))⁻¹ ((2 : ℝ)^(j₀+j))⁻¹
        ((nativePositionTrackLabels base j).2.directions 0) (U L 0) := by
    simp [nativeJetFamilyMass]
  have hA16 : 16 * Real.sqrt Γv ≤ A := by
    have h1 : Real.sqrt (16 * Γv) = 4 * Real.sqrt Γv := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4^2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h2 := Real.sqrt_le_sqrt hΓ
    rw [h1] at h2
    nlinarith
  have hFin := hPrice 0
  have hSm := hSmall
  rw [hEq] at hFin hSm
  have hSm' : ENNReal.ofReal θv * nativeJetFamilyMass ((nativePositionTrackLabels base j).2.degree 0)
      (packet7InitialRadius D/2*L) κ A ((2 : ℝ)^(j₀+j))⁻¹ ((2 : ℝ)^(j₀+j))⁻¹
      ((nativePositionTrackLabels base j).2.directions 0) (U L 0) ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ) le_rfl) (hSm.trans_eq ?_)
    simp
  have hLog := hSumL (@Fact.out _ i1) κ A hκ.le hA16 hFin hSm'
  have hVacp := nativeReceivingVacuum_ne_zero_succ_of_vacuumLog D g L (j₀+j) hUV hVacL hLog
  exact ⟨hT1, hUV, hVacp, hLog, κ, a₀, A, ρ, ρ', hκ, hκc, ha₀, hA, hRes, hGram, hRes', hρ, hρ',
    hSpatial, hPrice, hSmall, hInc, hOut⟩

/-- **The track with its run guards produced.** There are step constants
such that, on a coupling disc, for every seed at physical depth `j₀` with
at most two derivatives per occurrence, the receiving rows of the native
targets, and nonzero receiving vacua below depth `j₀`, the size bounds at
all steps `k < j` give the full bounds `NativePositionTorusTrackBoundsAt`
at all steps `k < j` and the receiving rows at step `j`. The run guards
are not inputs: the ultraviolet guard holds on the disc, and the scalar
logarithm summability and the receiving vacuum at each depth are
re-produced by the step from the rows and the activity bound. -/
theorem selectedPositionTorusTrack_bounds_of_sizeBounds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed : ℝ → NativePositionWords base.2), ‖g‖ < δ →
      let D := packet7C3SelectedChart M i
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      Packet7R1LatticeReceivingRows D (fun j => j₀ + j) (nativePositionTorusTrackRow base D)
        (nativePositionTorusTrackTarget D g w j₀) 0 seed →
      (∀ᶠ L : ℝ in atTop, ∀ k < j₀, nativeReceivingVacuum D g L k ≠ 0) →
      ∀ j, (∀ k < j, NativePositionTorusTrackSizeBoundsAt base D g θ Γ κ₀ j₀ k
          (nativePositionTorusTrack base D g j₀ seed k)) →
        (∀ k < j, NativePositionTorusTrackBoundsAt base D g θ Γ κ₀ j₀ k
          (nativePositionTorusTrack base D g j₀ seed k)) ∧
        Packet7R1LatticeReceivingRows D (fun j => j₀ + j) (nativePositionTorusTrackRow base D)
          (nativePositionTorusTrackTarget D g w j₀) j (nativePositionTorusTrack base D g j₀ seed j) := by
  obtain ⟨θr, Γr, κ₀, δr, hθr, hΓr, hκ₀, hδr, HR⟩ :=
    selectedPositionTorusTrack_receivingRows_of_bounds M
  obtain ⟨θv, Γv, δv, hθv, hΓv, hδv, HB⟩ := nativePositionTorusTrackBoundsAt_of_sizeBounds M
  refine ⟨max θr θv, max Γr Γv, κ₀, min δr δv, lt_max_of_lt_left hθr,
    hΓr.trans (le_max_left _ _), hκ₀, lt_min hδr hδv, ?_⟩
  intro i g w j₀ base seed hg D hBase hSeed hVac0
  have hgr : ‖g‖ < δr := hg.trans_le (min_le_left _ _)
  have hgv : ‖g‖ < δv := hg.trans_le (min_le_right _ _)
  have hRowsOf (j : ℕ) (hB : ∀ k < j, NativePositionTorusTrackBoundsAt base D g (max θr θv)
      (max Γr Γv) κ₀ j₀ k (nativePositionTorusTrack base D g j₀ seed k)) :
      Packet7R1LatticeReceivingRows D (fun j => j₀ + j) (nativePositionTorusTrackRow base D)
        (nativePositionTorusTrackTarget D g w j₀) j (nativePositionTorusTrack base D g j₀ seed j) :=
    HR i g w j₀ base seed hgr hBase hSeed j fun k hk =>
      (hB k hk).mono (le_max_left _ _) (le_max_left _ _) le_rfl
  have hBounds : ∀ j, (∀ k < j, NativePositionTorusTrackSizeBoundsAt base D g (max θr θv)
      (max Γr Γv) κ₀ j₀ k (nativePositionTorusTrack base D g j₀ seed k)) →
      ∀ k < j, NativePositionTorusTrackBoundsAt base D g (max θr θv) (max Γr Γv) κ₀ j₀ k
        (nativePositionTorusTrack base D g j₀ seed k) := by
    intro j
    induction j with
    | zero => intro _ k hk; omega
    | succ j ih =>
      intro hSize k hk
      have hPrev := ih fun k hk => hSize k (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hkj
      · exact hPrev k hk
      · subst hkj
        have hVac : ∀ᶠ L : ℝ in atTop, ∀ k' < j₀ + k, nativeReceivingVacuum D g L k' ≠ 0 := by
          rcases k with _ | k
          · exact hVac0
          · exact (hPrev k (by omega)).vacuum
        exact HB i g w j₀ k base _ hgv hBase _ _ κ₀ (le_max_right _ _) (le_max_right _ _)
          (hSize k (by omega)) (hRowsOf k hPrev) hVac
  intro j hSize
  have hB := hBounds j hSize
  exact ⟨hB, hRowsOf j hB⟩

/-- **The vacuum seed at physical depth one.** On a coupling disc chosen
before the chart, the receiving vacuum below depth `1` is eventually
nonzero in the period; this is the vacuum input of
`selectedPositionTorusTrack_bounds_of_sizeBounds` for a seed at `j₀ = 1`. -/
theorem selectedPositionTorusTrack_vacuumSeed_one
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      ∀ᶠ L : ℝ in atTop, ∀ k < 1,
        nativeReceivingVacuum (packet7C3SelectedChart M i) g L k ≠ 0 := by
  obtain ⟨d, hd, H⟩ := selectedOrdinaryFirstInput_coord_hasSum M
  refine ⟨d, hd, fun i g hg => ?_⟩
  obtain ⟨-, -, hEv⟩ := H i g hg
  filter_upwards [hEv] with L hL k hk
  obtain rfl : k = 0 := by omega
  exact hL.1

end TiltedIsing.Impl.Reference.Packet7R1
