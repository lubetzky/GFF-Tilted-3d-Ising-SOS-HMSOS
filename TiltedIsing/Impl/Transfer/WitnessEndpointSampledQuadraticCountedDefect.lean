-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticAllColors
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticSelections
import Mathlib.Tactic

/-! # Selection counting for the actual sampled quadratic defect -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the phase-corrected defects over the degree-two retained selections
at fixed complete word degrees and fixed marked root. -/
@[expose] noncomputable def witnessEndpointSampledQuadraticDegreeDefect
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m dmax : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (matrix : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (root : Fin (r + 1)) (anchor : Q[Γ]) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * dmax))
    (lift : (p : FiniteVolumeBBFSiteWordIndex Γ dmax) → Fin (p.1.val + 2) → ℤ × ℤ) : ℂ :=
  let g i := (f i).val + 2
  let E := (Fintype.piFinset (fun i => Finset.range (g i + 1))).filter (fun e => (∑ i, e i) = 2)
  (∑ e : {e // e ∈ E}, ∑ S : JetKernelOneStepSelections g e.val,
    ∑ y : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ],
      witnessEndpointSampledQuadraticDefect Γ τ p₀ p₁ matrix idx c mark root anchor t f
        ⟨e.val, (Finset.mem_filter.mp e.property).1⟩ S y
        (lift ⟨f root, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y root)⟩)) /
    ((r + 1).factorial : ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. At fixed complete degrees, the normalized signed
quadratic displacement defect obeys the counted branching majorant.
The momentum and lift constants are fixed before the sampled member,
torus, twist, retained selections and insertion support. -/
theorem witnessEndpoint_sampledQuadraticDegreeDefect_le_of_shellBudget
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (H lo Imax cPlanar : ℝ) (hH : 0 < H) (hlo : 0 < lo)
    (hI : 1 ≤ Imax) (hInv : ‖jetAdaptedMomentumInverse D‖ ≤ Imax)
    (hcost : C.cΓ = lastMode_physicalShellGramCost H Imax lo C.c₁ cPlanar)
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
    ∀ {κ₀ ρ₀ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀),
      O.FlowIsCausal →
      LastModeSampledF54ShellBudget D O.normalizedShells
        (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
        H lo C →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ J : ℕ, lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
      ∀ j ≤ J,
      let RN := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
      (∀ k ≤ j, |RN.z k| ≤ ε) →
      let Γ := torusFirstStepModePeriodLattice T
      let s := infraredScale D.shell j
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      ∀ {r m dmax : ℕ} (f : Fin (r + 1) → Fin (2 * dmax))
        (_hf : ∀ i, Even ((f i).val + 2))
        (root : Fin (r + 1)) (anchor : Q[Γ]) (p₀ p₁ : FiniteVolumeBBFGrid Γ),
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₀) ≤ U * s →
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₁) ≤ U * s →
      ∀ (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ),
      WitnessEndpointSampledOrdinaryTranslationInvariant Γ c →
      let I := FiniteVolumeBBFSiteWordIndex Γ dmax
      let row (p : I) := finiteVolumeBBFSiteWordCoordinates Γ p.1 p.2
      ∀ (lift : (p : I) → Fin (p.1.val + 2) → ℤ × ℤ) (d : I → ℝ),
      (∀ p, 0 ≤ d p) →
      (∀ p l, (lift p l : Q[Γ]) = (row p l).2 - anchor) →
      (∀ p l, momentumNorm (rgIntegerDisplacement (lift p l)) ≤ d p) →
      let G p := s * d p * Real.exp ((C.κ / 16) * Real.sqrt (s * d p))
      let mass := witnessEndpointSampledQuadraticMass Γ s C.ρ c mark f root G
      ∀ (t : ℂ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ),
      let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
      let matrix := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (O.normalizedShells j) (site i) (site l)
      let a := ‖t / (Real.sqrt 2 : ℝ)‖
      let gram := Real.sqrt C.cΓ / C.ρ
      let Λ := C.c₁ / C.cΓ
      let g i := (f i).val + 2
      ‖witnessEndpointSampledQuadraticDegreeDefect Γ τ p₀ p₁ matrix idx c mark root anchor t f lift‖ ≤
        (K * (s / (Fintype.card Q[Γ] : ℝ))) * (g root : ℝ) *
          jetKernelOneStepCountedBranching g a gram Λ * ∏ i, ∑ L, mass i L := by
  obtain ⟨ε, K, hε, hK, bound⟩ := witnessEndpoint_sampledQuadraticAllColors_le_of_shellBudget
    D C H lo Imax cPlanar hH hlo hI hInv hcost U hU
  let gain := (max 1 U) ^ 4 / C.ρ ^ 2
  have hρ : 0 ≤ C.ρ := zero_le_one.trans C.rho_ge_one
  have hGain : 0 < gain := div_pos (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
    (sq_pos_of_pos (zero_lt_one.trans_le C.rho_ge_one))
  refine ⟨ε, K * gain, hε, mul_pos hK hGain, ?_⟩
  intro κ₀ ρ₀ O hO hbgt T hT θ hθ J hstop j hj RN hz Γ s τ r m dmax f hf root anchor
    p₀ p₁ hp₀ hp₁ c mark hc I row lift d hd hproj hlift G mass t site idx matrix a gram Λ g
  let E := (Fintype.piFinset (fun i => Finset.range (g i + 1))).filter (fun e => (∑ i, e i) = 2)
  let F := ((r + 1).factorial : ℝ)
  let V := (Fintype.card Q[Γ] : ℝ)
  let k := K * gain * (s / V)
  let M i := ∑ L, mass i L
  let defect (e : {e // e ∈ E}) (S : JetKernelOneStepSelections g e.val)
      (y : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]) :=
    witnessEndpointSampledQuadraticDefect Γ τ p₀ p₁ matrix idx c mark root anchor t f
      ⟨e.val, (Finset.mem_filter.mp e.property).1⟩ S y
      (lift ⟨f root, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y root)⟩)
  let cost (e : {e // e ∈ E}) (S : JetKernelOneStepSelections g e.val) :=
    (∑ y, ‖defect e S y‖) / F
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hΛ : 0 ≤ Λ := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hk : 0 ≤ k := by dsimp only [k, V]; positivity
  have hF : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hM (i : Fin (r + 1)) : 0 ≤ M i :=
    Finset.sum_nonneg fun L _ => witnessEndpoint_sampledQuadraticMass_nonneg Γ hs hρ c mark f root G
      (fun p => mul_nonneg (mul_nonneg hs (hd p)) (Real.exp_pos _).le) i L
  have ht : ‖t‖ ^ 2 ≤ 4 * a ^ 2 := by
    dsimp only [a]
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [sq_nonneg ‖t‖]
  have hsum := witnessEndpoint_sampledQuadraticSelections_sum_le g root a gram Λ k
    (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hρ) hΛ hk M hM
  dsimp only at hsum
  specialize hsum (fun _ _ => Unit) (fun _ _ _ => M) (fun e S _ => cost e S)
    (fun _ _ => by simp) ?_
  · intro e S _
    let e' : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))} :=
      ⟨e.val, (Finset.mem_filter.mp e.property).1⟩
    have he : (∑ i, e'.val i) = 2 := (Finset.mem_filter.mp e.property).2
    have h := bound O hO hbgt T hT θ hθ J hstop j hj hz f hf e' he S root anchor
      p₀ p₁ hp₀ hp₁ c mark hc lift d hd hproj hlift t site
    let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => g i - e.val i)) : ℝ)
    let B := (s / V) * gain * Λ ^ r * gram ^ (∑ i, (g i - e.val i)) *
      trees * K * (g root : ℝ) * ∏ i, M i
    have hMass : 0 ≤ ∏ i, M i := Finset.prod_nonneg fun i _ => hM i
    have hB : 0 ≤ B := by dsimp only [B, gram, trees]; positivity
    change cost e S ≤ _
    calc
      _ ≤ (‖t‖ ^ 2 * B) / F := by
        change (∑ y, ‖defect e S y‖) ≤ ‖t‖ ^ 2 * B at h
        exact div_le_div_of_nonneg_right h hF.le
      _ ≤ (4 * a ^ 2 * B) / F :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hB) hF.le
      _ = _ := by dsimp only [B, k, trees, F]; rw [Nat.add_sub_cancel]; ring
  have hAbs :
      ‖∑ e : {e // e ∈ E}, ∑ S : JetKernelOneStepSelections g e.val, ∑ y, defect e S y‖ ≤
        ∑ e : {e // e ∈ E}, ∑ S : JetKernelOneStepSelections g e.val, ∑ y, ‖defect e S y‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
  unfold witnessEndpointSampledQuadraticDegreeDefect
  rw [norm_div, Complex.norm_natCast]
  change ‖∑ e : {e // e ∈ E}, ∑ S : JetKernelOneStepSelections g e.val, ∑ y, defect e S y‖ / F ≤ _
  calc
    _ ≤ (∑ e : {e // e ∈ E}, ∑ S : JetKernelOneStepSelections g e.val, ∑ y, ‖defect e S y‖) / F :=
      div_le_div_of_nonneg_right hAbs hF.le
    _ = ∑ e : {e // e ∈ E}, ∑ S : JetKernelOneStepSelections g e.val, cost e S := by
      simp only [cost, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul] using hsum

end TiltedIsing.Impl.Transfer
