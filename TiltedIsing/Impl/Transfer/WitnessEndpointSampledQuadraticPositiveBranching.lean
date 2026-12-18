-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticCountedDefect
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticDegreeMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticCommonLift
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticBranching
import Mathlib.Tactic

/-! # The summed positive-order quadratic readout on the sampled shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
private theorem degreeDefect_eq_zero_of_odd
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m dmax : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (matrix : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (hc : ∀ p, ¬ Even (p.1.val + 2) → c p = 0)
    (hm : ∀ p, ¬ Even (p.1.val + 2) → mark p = 0)
    (root : Fin (r + 1)) (anchor : Q[Γ]) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * dmax)) (i : Fin (r + 1)) (hi : ¬ Even ((f i).val + 2))
    (lift : (p : FiniteVolumeBBFSiteWordIndex Γ dmax) → Fin (p.1.val + 2) → ℤ × ℤ) :
    witnessEndpointSampledQuadraticDegreeDefect Γ τ p₀ p₁ matrix idx c mark root anchor t f lift = 0 := by
  unfold witnessEndpointSampledQuadraticDegreeDefect
  dsimp only
  rw [div_eq_mul_inv]
  refine mul_eq_zero.mpr (Or.inl ?_)
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun y _ => ?_
  let p (z : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
      (j : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ dmax :=
    ⟨f j, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (z j)⟩
  have hWeight (z : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) :
      (∏ j, if j = root then mark (p z j) else c (p z j)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hc (p z i) hi, hm (p z i) hi, ite_self]
  unfold witnessEndpointSampledQuadraticDefect witnessEndpointSampledQuadraticAnchorTerm
  dsimp only
  rw [hWeight y, zero_mul, sub_zero, finiteVolumeBBFSiteWordSelectionEquiv_symm_apply]
  unfold witnessEndpointSampledRetainedTerm
  dsimp only
  rw [hWeight y]
  simp only [zero_smul, ite_self, map_zero]

/-- The same phase-corrected quadratic defect, summed over roots and
complete degrees in one factorial-normalized marked order. -/
@[expose] noncomputable def witnessEndpointSampledQuadraticOrderDefect
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m dmax : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (matrix : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (anchor : Q[Γ]) (t : ℂ)
    (lift : (p : FiniteVolumeBBFSiteWordIndex Γ dmax) → Fin (p.1.val + 2) → ℤ × ℤ)
    (r : ℕ) : ℂ :=
  ∑ root : Fin (r + 1), ∑ f : Fin (r + 1) → Fin (2 * dmax),
    witnessEndpointSampledQuadraticDegreeDefect Γ τ p₀ p₁ matrix idx c mark root anchor t f lift

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The complete positive-order sum of the
quadratic displacement defect in source-jet units costs s times the
incoming first-moment mass. The constants precede the sampled member,
torus, twist and insertion support. -/
theorem witnessEndpoint_sampledQuadraticPositiveBranching_le_of_shellBudget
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
      let s := infraredScale D.shell
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let t : ℂ := Real.sqrt (O.referenceNormalization j / O.referenceNormalization (j + 1))
      let Λ := C.c₁ / C.cΓ
      ∀ {m dmax : ℕ} (anchor : Q[Γ]) (p₀ p₁ : FiniteVolumeBBFGrid Γ),
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₀) ≤ U * s j →
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₁) ≤ U * s j →
      let I := FiniteVolumeBBFSiteWordIndex Γ dmax
      let row (p : I) := finiteVolumeBBFSiteWordCoordinates Γ p.1 p.2
      ∀ (c mark : I → ℂ),
      WitnessEndpointSampledOrdinaryTranslationInvariant Γ c →
      (∀ p, ¬ Even (p.1.val + 2) → c p = 0) →
      (∀ p, ¬ Even (p.1.val + 2) → mark p = 0) →
      let A := ∑ n, witnessEndpointSampledQuadraticDegreeMass Γ (s j) C.ρ c (fun _ => 1) True n
      Λ * A / 2 ≤ 1 / 32 →
      ∀ (lift : (p : I) → Fin (p.1.val + 2) → ℤ × ℤ) (d : I → ℝ),
      (∀ p, 0 ≤ d p) →
      (∀ p l, (lift p l : Q[Γ]) = (row p l).2 - anchor) →
      (∀ p l, momentumNorm (rgIntegerDisplacement (lift p l)) ≤ d p) →
      let G p := s j * d p * Real.exp ((C.κ / 16) * Real.sqrt (s j * d p))
      let M := ∑ n, witnessEndpointSampledQuadraticDegreeMass Γ (s j) C.ρ mark G False n
      ∀ site : Fin m ≃ FiniteVolumeBBFGridLeg Γ,
      let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
      let matrix := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (O.normalizedShells j) (site i) (site l)
      let defect r := witnessEndpointSampledQuadraticOrderDefect Γ τ p₀ p₁ matrix idx c
        mark anchor t lift (r + 1)
      Summable (fun r => ‖defect r‖) ∧
      (Fintype.card Q[Γ] : ℝ) * ‖∑' r, defect r‖ ≤ K * (s j * M) := by
  obtain ⟨ε, K, hε, hK, bound⟩ := witnessEndpoint_sampledQuadraticDegreeDefect_le_of_shellBudget
    D C H lo Imax cPlanar hH hlo hI hInv hcost U hU
  refine ⟨ε, K, hε, hK, ?_⟩
  intro κ₀ ρ₀ O hO hbgt T hT θ hθ J hstop j hj RN hz Γ s τ t Λ m dmax anchor p₀ p₁
    hp₀ hp₁ I row c mark hc hcEven hmEven A hsmall lift d hd hproj hlift G M site idx matrix defect
  let markedMass := witnessEndpointSampledQuadraticDegreeMass Γ (s j) C.ρ mark G False
  let ordinaryMass := witnessEndpointSampledQuadraticDegreeMass Γ (s j) C.ρ c (fun _ => 1) True
  let a := ‖t / (Real.sqrt 2 : ℝ)‖
  let gram := Real.sqrt C.cΓ / C.ρ
  let V := (Fintype.card Q[Γ] : ℝ)
  have hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hρ : 0 ≤ C.ρ := zero_le_one.trans C.rho_ge_one
  have hV : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have hΛ : 0 ≤ Λ := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hG (p : I) : 0 ≤ G p := mul_nonneg (mul_nonneg hs.le (hd p)) (Real.exp_pos _).le
  have hM (n : Fin (2 * dmax)) : 0 ≤ markedMass n :=
    witnessEndpoint_sampledQuadraticDegreeMass_nonneg Γ hs.le hρ mark G hG False n
  have hA (n : Fin (2 * dmax)) : 0 ≤ ordinaryMass n :=
    witnessEndpoint_sampledQuadraticDegreeMass_nonneg Γ hs.le hρ c (fun _ => 1) (fun _ => zero_le_one) True n
  let mass (r : ℕ) (root i : Fin (r + 2)) (n : Fin (2 * dmax)) :=
    if i = root then markedMass n else ordinaryMass n
  have hnonneg (r : ℕ) (root i : Fin (r + 2)) (n : Fin (2 * dmax)) : 0 ≤ mass r root i n := by
    dsimp only [mass]
    split_ifs
    · exact hM n
    · exact hA n
  have htotal (r : ℕ) (root i : Fin (r + 2)) :
      (∑ n, mass r root i n) ≤ if i = root then M else A := by
    dsimp only [mass]
    by_cases hi : i = root
    · simp only [ite_eq_left hi, M]
      exact le_rfl
    · simp only [ite_eq_right hi]
      exact le_rfl
  have hfactor : 0 ≤ K * (s j / V) := by positivity
  have horder (r : ℕ) : ‖defect r‖ ≤ (K * (s j / V)) *
      ∑ root : Fin (r + 2), ∑ f : Fin (r + 2) → Fin (2 * dmax),
        ((f root).val + 2 : ℕ) *
          jetKernelOneStepCountedBranching (fun i => (f i).val + 2) a gram Λ *
            ∏ i, mass r root i (f i) := by
    let term (root : Fin (r + 2)) (f : Fin (r + 2) → Fin (2 * dmax)) :=
      witnessEndpointSampledQuadraticDegreeDefect Γ τ p₀ p₁ matrix idx c mark root anchor t f lift
    change ‖∑ root, ∑ f, term root f‖ ≤ _
    simp only [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun root _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_))
    change ‖term root f‖ ≤ _
    by_cases hf : ∀ i, Even ((f i).val + 2)
    · have h := bound O hO hbgt T hT θ hθ J hstop j hj hz f hf root anchor p₀ p₁
        hp₀ hp₁ c mark hc lift d hd hproj hlift t site
      have hprod : (∏ i, ∑ L, witnessEndpointSampledQuadraticMass Γ (s j) C.ρ c
          mark f root G i L) = ∏ i, mass r root i (f i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact witnessEndpoint_sampledSum_quadraticMass_eq Γ (s j) C.ρ c mark f root G i
      change ‖term root f‖ ≤ (K * (s j / V)) * (((f root).val + 2 : ℕ) : ℝ) *
        jetKernelOneStepCountedBranching (fun i => (f i).val + 2) a gram Λ *
          (∏ i, ∑ L, witnessEndpointSampledQuadraticMass Γ (s j) C.ρ c
            mark f root G i L) at h
      rw [hprod] at h
      simpa only [mul_assoc] using h
    · push Not at hf
      obtain ⟨i, hi⟩ := hf
      rw [show term root f = 0 from degreeDefect_eq_zero_of_odd Γ τ p₀ p₁ matrix idx c
        mark hcEven hmEven root anchor t f i hi lift, norm_zero]
      have hBranch : 0 ≤ jetKernelOneStepCountedBranching (fun i => (f i).val + 2) a gram Λ := by
        have hGram : 0 ≤ gram := div_nonneg (Real.sqrt_nonneg _) hρ
        unfold jetKernelOneStepCountedBranching
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity))
      exact mul_nonneg hfactor (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBranch)
        (Finset.prod_nonneg fun i _ => hnonneg r root i (f i)))
  obtain ⟨hSummable, hBound⟩ :=
    witnessEndpoint_sampledQuadraticBranching_le_of_orderBounds a gram Λ (K * (s j / V)) M A
      (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hρ) hΛ hfactor
      (Finset.sum_nonneg fun n _ => hM n) (Finset.sum_nonneg fun n _ => hA n)
      (witnessEndpoint_sampledQuadraticBranchingReserve O H lo C hbgt j)
      (hsmall.trans_lt (by norm_num)) mass hnonneg htotal defect horder
  let x := Λ * A / 2
  change ‖∑' r, defect r‖ ≤ (K * (s j / V)) * (18 * M * x / (1 - x)) at hBound
  have hM₀ : 0 ≤ M := Finset.sum_nonneg fun n _ => hM n
  have hGap : 0 < 1 - x := sub_pos.mpr (hsmall.trans_lt (by norm_num))
  have hGeometric : 18 * M * x / (1 - x) ≤ M := by
    apply (div_le_iff₀ hGap).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show x ≤ 1 / 32 from hsmall) hM₀, hM₀]
  refine ⟨hSummable, ?_⟩
  calc
    _ ≤ V * ((K * (s j / V)) * (18 * M * x / (1 - x))) :=
      mul_le_mul_of_nonneg_left hBound hV.le
    _ ≤ V * ((K * (s j / V)) * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGeometric hfactor) hV.le
    _ = _ := by field_simp

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Sum the phase-corrected marked quadratic defect
over all positive branching orders of the actual sampled shell. The
incoming marked-prefix bound is in the anchored norm. One shortest lift
of each complete marked word serves all choices; the resulting defect is
absolutely summable and its shell units have the 2^(-3j/4) rate. The
constants precede the sampled member, torus, twist and insertion support. -/
theorem witnessEndpoint_sampledQuadraticPositiveBranching_le_of_shellBudget_and_prefixMass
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
      let s := infraredScale D.shell
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let t : ℂ := Real.sqrt (O.referenceNormalization j / O.referenceNormalization (j + 1))
      let Λ := C.c₁ / C.cΓ
      ∀ {m dmax : ℕ} (anchor : Q[Γ]) (p₀ p₁ : FiniteVolumeBBFGrid Γ),
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₀) ≤ U * s j →
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₁) ≤ U * s j →
      let I := FiniteVolumeBBFSiteWordIndex Γ dmax
      let row (p : I) := finiteVolumeBBFSiteWordCoordinates Γ p.1 p.2
      ∀ (c : I → ℂ) (marked : ℕ → I → ℂ) (q : ℝ), 0 ≤ q →
      WitnessEndpointSampledOrdinaryTranslationInvariant Γ c →
      (∀ p, ¬ Even (p.1.val + 2) → c p = 0) →
      (∀ p, ¬ Even (p.1.val + 2) → marked j p = 0) →
      let A := ∑ n, witnessEndpointSampledQuadraticDegreeMass Γ (s j) C.ρ c (fun _ => 1) True n
      Λ * A / 2 ≤ 1 / 32 →
      (∀ k ≤ j, (∑ p, witnessEndpointSampledRetainedAnchorWeight Γ (C.κ / 2) C.ρ
        (s k) anchor (p.1.val + 2) (row p) * ‖marked k p‖) ≤ q * (7 / 3 : ℝ) ^ k) →
      ∃ lift : (p : I) → Fin (p.1.val + 2) → ℤ × ℤ,
        (∀ p l, (lift p l : Q[Γ]) = (row p l).2 - anchor) ∧
        (∀ p l, ‖rgIntegerDisplacement (lift p l)‖ = finiteVolumeJetDistance Γ ((row p l).2 - anchor)) ∧
        ∀ site : Fin m ≃ FiniteVolumeBBFGridLeg Γ,
        let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
        let matrix := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (O.normalizedShells j) (site i) (site l)
        let defect r := witnessEndpointSampledQuadraticOrderDefect Γ τ p₀ p₁ matrix idx c
          (marked j) anchor t lift (r + 1)
        Summable (fun r => ‖defect r‖) ∧
        s j * (Fintype.card Q[Γ] : ℝ) * ‖∑' r, defect r‖ ≤ K * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) := by
  obtain ⟨ε, K, hε, hK, bound⟩ := witnessEndpoint_sampledQuadraticPositiveBranching_le_of_shellBudget
    D C H lo Imax cPlanar hH hlo hI hInv hcost U hU
  let κ := C.κ / 2
  let rate := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let Cm := (256 / κ ^ 2) * (3 * D.shell.dStar.val ^ 2) * (rate / (rate - 1 / 2))
  have hκ : 0 < κ := half_pos C.κ_pos
  have hrate : 1 / 2 < rate := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hCm : 0 < Cm := by
    have hd := D.shell.dStar.property
    have hgap := sub_pos.mpr hrate
    have hrate₀ : 0 < rate := (by norm_num : (0 : ℝ) < 1 / 2).trans hrate
    dsimp only [Cm]
    positivity
  refine ⟨ε, K * Cm, hε, mul_pos hK hCm, ?_⟩
  intro κ₀ ρ₀ O hO hbgt T hT θ hθ J hstop j hj RN hz Γ s τ t Λ m dmax anchor p₀ p₁
    hp₀ hp₁ I row c marked q hq hc hcEven hmEven A hsmall hprefix
  obtain ⟨lift, d, hd, hproj, hdist, hlift, hmass⟩ :=
    witnessEndpoint_sampledQuadraticCommonLift_le_of_prefixMass O H lo C hbgt Γ κ q hκ
      (by dsimp only [κ]; linarith) hq anchor marked j hprefix
  refine ⟨lift, hproj, hdist, ?_⟩
  intro site idx matrix defect
  let G p := s j * d p * Real.exp ((C.κ / 16) * Real.sqrt (s j * d p))
  let M := ∑ n, witnessEndpointSampledQuadraticDegreeMass Γ (s j) C.ρ (marked j) G False n
  have hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hmoment : s j ^ 2 * M ≤ (Cm * q) * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) := by
    change s j ^ 2 * (∑ n, witnessEndpointSampledQuadraticDegreeMass Γ (s j) C.ρ (marked j) G False n) ≤ _
    rw [witnessEndpoint_sampledQuadraticDegreeMass_sum_marked Γ (s j) C.ρ hs (marked j) G]
    refine hmass.trans_eq ?_
    dsimp only [Cm]
    ring
  obtain ⟨hSummable, hBound⟩ := bound O hO hbgt T hT θ hθ J hstop j hj hz anchor p₀ p₁
    hp₀ hp₁ c (marked j) hc hcEven hmEven hsmall lift d hd hproj hlift site
  refine ⟨hSummable, ?_⟩
  change (Fintype.card Q[Γ] : ℝ) * ‖∑' r, defect r‖ ≤ K * (s j * M) at hBound
  calc
    _ ≤ s j * (K * (s j * M)) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBound hs.le
    _ = K * (s j ^ 2 * M) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmoment hK.le

end TiltedIsing.Impl.Transfer
