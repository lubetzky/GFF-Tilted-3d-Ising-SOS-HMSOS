-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryFiniteRowsStep
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Uniform masked receiving identities from uniform torus masses -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- One depthwise period threshold for the masses of the actual torus
track suffices for a period threshold for its masked receiving rows and
vacuum through every fixed depth. -/
theorem selectedPositionOrdinaryTrack_uniformRows_of_uniformMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℂ → ℝ → NativePositionWords base.2) (d' κ ρ : ℝ),
      d' ≤ d → 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let V g := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let T (L : ℝ) := c/2*L
      let X g j L := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V g j L)
      let U g := nativePositionTorusTrack base D g 0 (u g)
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let rows j L g := ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L j
        (∀ Z, read (mask Z) = read Z) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (U g j L) l))
          (read (mask (X g j L)))
      (∀ j g, g ∈ ball (0 : ℂ) d' → ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ᶠ L in atTop, ∀ g ∈ ball (0 : ℂ) d', rows 0 L g) →
      (∀ j, ∀ᶠ L in atTop, ∀ g ∈ ball (0 : ℂ) d',
        ENNReal.ofReal θ * nativeJetFamilyMassAt ((labels j).degree 0) (T L)
          κ ρ (R j) (R j) ((labels j).directions 0) (U g j L 0) ≤ (2 : ℝ≥0∞)⁻¹) →
      ∀ j, ∀ᶠ L in atTop, ∀ g ∈ ball (0 : ℂ) d',
        rows j L g ∧ ∀ k < j, nativeReceivingVacuum D g L k ≠ 0 := by
  obtain ⟨θr, Γr, κ₀, dr, hθr, hΓr, hκ₀, hdr, hRows⟩ :=
    selectedPositionOrdinaryRows_succ_of_finiteMass P
  obtain ⟨θv, Γv, dv, L₀, hθv, hΓv, hdv, hVac⟩ :=
    selectedPositionOrdinaryVacuum_succ_of_finiteMass P
  let θ := max θr θv
  let Γ := max Γr Γv
  refine ⟨θ, Γ, κ₀, min dr dv, hθr.trans_le (le_max_left _ _), hΓr.trans (le_max_left _ _),
    hκ₀, lt_min hdr hdv, ?_⟩
  intro i base u d' κ ρ hdisc hκ hcap hρ hBase D c Q V T X U labels R rows hRatio hSeed hMass
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ T L := by
    filter_upwards [eventually_ge_atTop (1/(c/2))] with L hL
    exact ((div_le_iff₀ (packet7InitialRadius_half_pos D)).mp hL).trans_eq (mul_comm _ _)
  have hρr : 20 * Real.sqrt Γr ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γr Γv)) (by norm_num)).trans hρ
  have hρv : 16 * Real.sqrt Γv ≤ ρ := calc
    _ ≤ 20 * Real.sqrt Γv := by gcongr <;> norm_num
    _ ≤ 20 * Real.sqrt Γ :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γr Γv)) (by norm_num)
    _ ≤ _ := hρ
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase
  intro j
  induction j with
  | zero =>
    exact hSeed.mono fun L hL g hg => ⟨hL g hg, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ j ih =>
    filter_upwards [ih, hMass j, hMass (j+1), hSide, eventually_gt_atTop (0 : ℝ),
      eventually_ge_atTop L₀] with L hPrev hM hM' hSideL hL hLarge g hg
    have hg' := (mem_ball_zero_iff.mp hg).trans_le hdisc
    have hT : 0 < T L := zero_lt_one.trans_le hSideL
    have hR : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two _)
    have hNext : R (j+1) = R j/2 := by dsimp [R]; rw [pow_succ, mul_inv_rev]; ring
    let : Fact (0 < T L) := ⟨hT⟩
    let : Fact (0 < R j*T L) := ⟨mul_pos hR hT⟩
    let : Fact (0 < (R j/2)*T L) := ⟨mul_pos (half_pos hR) hT⟩
    have hBudget := hM g hg
    rw [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)] at hBudget
    have hVacBudget := (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right θr θv)) le_rfl).trans hBudget
    obtain ⟨hUV, hLog, hVacs⟩ := hVac i j g L hLarge hL
      (hg'.trans_le (min_le_right _ _)) (hRatio j g hg) κ ρ hκ.le hρv
      (labels j) (U g j L) (hDirs j 0) ((hPrev g hg).1 hT) (hPrev g hg).2 hVacBudget
    let shell (k : ℕ) :=
      haveI : Fact (0 < ((2 : ℝ)^k)⁻¹ * T L) := ⟨mul_pos (by positivity) hT⟩
      nativePositionShellRowsT_withContacts (labels j) D g k L (U g j L)
    have hShell : U g (j+1) L = shell j := by
      have h0 : U g (j+1) L = shell (0+j) := by
        change nativePositionTorusTrackShell base D g 0 j L (U g j L) = _
        unfold nativePositionTorusTrackShell
        exact dite_eq_left hT
      simpa only [Nat.zero_add] using h0
    have hShell' : U g (j+1) L = nativePositionShellRowsT_withContacts (labels j) D g j L (U g j L) :=
      hShell
    have hOut := hM' g hg
    rw [hNext, nativeJetFamilyMassAt, dite_eq_left (mul_pos (half_pos hR) hT), hShell'] at hOut
    have hFin : nativeJetFamilyMass ((labels (j+1)).degree 0) (T L) κ ρ (R j/2) (R j/2)
        ((labels (j+1)).directions 0)
        (nativePositionShellRowsT_withContacts (labels j) D g j L (U g j L) 0) < ⊤ := by
      by_contra! h
      rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hθr.trans_le (le_max_left _ _))).ne'] at hOut
      exact (not_le_of_gt (ENNReal.inv_lt_top.mpr (by norm_num))) hOut
    have hRowBudget := (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θr θv)) le_rfl).trans hBudget
    refine ⟨?_, hVacs⟩
    intro hT' read mask hmask
    have hRead := hRows i g j L (hg'.trans_le (min_le_left _ _)) (hRatio j g hg) hL hSideL
      κ ρ hκ hcap hρr (labels j) (U g j L) (hDirs j) hRowBudget hFin hUV hVacs hLog
      ((hPrev g hg).1 hT) read hmask
    change HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L)
      (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      ((labels (j+1)).colors 0 l) ((labels (j+1)).directions 0 l) (U g (j+1) L 0 l))) _
    rw [hShell']
    exact hRead

end TiltedIsing.Impl.Reference.Packet7R1
