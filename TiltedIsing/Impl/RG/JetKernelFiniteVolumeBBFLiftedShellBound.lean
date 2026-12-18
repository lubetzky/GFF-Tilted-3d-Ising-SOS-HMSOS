-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartCount
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLinearChart
import Mathlib.Tactic

/-! # Normal convergence and the full one-shell winding bound -/

public section
open Classical
open scoped ENNReal InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum one-input and branching winding terms with the same reserve.
The input degree masses are those of the bulk representative. -/
theorem finiteVolumeBBF_windingShell_le_of_orders
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F : (r : ℕ) → (Fin (r + 1) → ℕ) → E) (mass : ℕ → ℝ)
    (w a τ lam R : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) (hsmall : lam * R ≤ 1) (hreserve : a + 4 * τ ≤ 1)
    (hmass : ∀ d, 0 ≤ mass d) (hsum : Summable mass) (hbound : (∑' d, mass d) ≤ R)
    (hF : ∀ r d, ‖F r d‖ ≤ w *
      (jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam * ∏ i, mass (d i))) :
    Summable (fun n => ‖F 0 (fun _ => n)‖) ∧
      (∀ r : ℕ, Summable (fun d => ‖F (r + 1) d‖)) ∧
      Summable (fun r => ∑' d, ‖F (r + 1) d‖) ∧
      ‖(∑' n, F 0 (fun _ => n)) + ∑' r, ∑' d, F (r + 1) d‖ ≤
        w * (4 * R + 2 * lam * R ^ 2) := by
  have hsmall₀ : a + τ ≤ 1 := by linarith
  have h0 (n : ℕ) : ‖F 0 (fun _ => n)‖ ≤ (w * 4) * mass n := by
    have hn := hF 0 (fun _ => n)
    rw [Fin.prod_univ_one] at hn
    refine hn.trans ?_
    rw [← mul_assoc w]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (finiteVolumeBBF_countedSingle_le (n + 2) a τ lam ha hτ hsmall₀) hw)
      (hmass n)
  have hs0 := (hsum.mul_left (w * 4)).of_nonneg_of_le (fun _ => norm_nonneg _) h0
  have hl : ‖∑' n, F 0 (fun _ => n)‖ ≤ w * (4 * R) := by
    refine (norm_tsum_le_tsum_norm hs0).trans
      ((hs0.tsum_le_tsum h0 (hsum.mul_left _)).trans ?_)
    rw [tsum_mul_left, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  refine ⟨hs0, ?_⟩
  exact finiteVolumeBBF_complete_defect_le_of_degree_count (∑' n, F 0 (fun _ => n))
    (fun r => F (r + 1)) (fun _ _ => mass) w a τ lam R hw ha hτ hlam hR hsmall hreserve
    (fun _ _ => hmass) (fun _ _ => hsum) (fun _ _ => hbound) hl (fun r d => hF (r + 1) d)

/-- The signed difference commutes with the normally convergent
one-input and branching sums. Localizing with the same chart of bulk
jets on both sides leaves the winding sum. -/
theorem finiteVolumeBBF_shell_localized_sub_eq_winding
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (A B C : (r : ℕ) → (Fin (r + 1) → ℕ) → E) (correction : E)
    (h : ∀ r d, A r d - B r d = C r d)
    (hA₀ : Summable (fun n => A 0 (fun _ => n)))
    (hC₀ : Summable (fun n => C 0 (fun _ => n)))
    (hAi : ∀ r, Summable (A (r + 1)))
    (hCi : ∀ r, Summable (C (r + 1)))
    (hA : Summable (fun r => ∑' d, A (r + 1) d))
    (hC : Summable (fun r => ∑' d, C (r + 1) d)) :
    (((∑' n, A 0 (fun _ => n)) + ∑' r, ∑' d, A (r + 1) d) - correction) -
      (((∑' n, B 0 (fun _ => n)) + ∑' r, ∑' d, B (r + 1) d) - correction) =
        (∑' n, C 0 (fun _ => n)) + ∑' r, ∑' d, C (r + 1) d := by
  have hB (r : ℕ) (d : Fin (r + 1) → ℕ) : B r d = A r d - C r d := by
    rw [← h r d]
    abel
  have h₀ : (∑' n, B 0 (fun _ => n)) = (∑' n, A 0 (fun _ => n)) - ∑' n, C 0 (fun _ => n) := by
    simp_rw [hB]
    exact hA₀.tsum_sub hC₀
  have hi (r : ℕ) : (∑' d, B (r + 1) d) = (∑' d, A (r + 1) d) - ∑' d, C (r + 1) d := by
    simp_rw [hB]
    exact (hAi r).tsum_sub (hCi r)
  have ht : (∑' r, ∑' d, B (r + 1) d) =
      (∑' r, ∑' d, A (r + 1) d) - ∑' r, ∑' d, C (r + 1) d := by
    simp_rw [hi]
    exact hA.tsum_sub hC
  rw [h₀, ht]
  abel

/-- Increase only the spatial part of the positive bulk norm. -/
theorem JetKernel.normAt_le_of_spatialWeight_le
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    {κ κ' ρ s : ℝ} (hs : 0 ≤ s) (hκ : κ ≤ κ') :
    V.normAt κ ρ s ≤ V.normAt κ' ρ s := by
  unfold JetKernel.normAt JetKernel.degreeNorm
  gcongr with n α
  rw [V.sectorNorm_eq_at κ s _ α 0, V.sectorNorm_eq_at κ' s _ α 0]
  gcongr with x
  unfold jetPositionWeight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))

set_option backward.isDefEq.respectTransparency false in
/-- The normalized one-shell difference at every perturbative order.
The two chart sums use exactly the same localization jets. Normal
convergence is proved from the common positive degree envelopes. -/
theorem sourceRGShellBounds_quotient_shell_defect_le
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
        let τ := finiteVolumeBBFFlavorTwist p θ
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cΓ ≤ cGram →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (A B : JetLeg × Q[Γ] → H),
        let s := infraredScale D.shell k
        let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        let G := finiteVolumeBBFLiftedUnitPairing D τ g s cGram
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
        ∀ (V : JetKernel p) (ρ : ℝ) (hρ : 0 < ρ) (hs : 0 < s), 0 < cGram →
        ∀ hV : V.FiniteAt (κ + c) ρ s,
        ∀ (R : ℝ), 0 ≤ R → (V.normAt (κ + c) ρ s).toReal ≤ R → Λ * R ≤ 1 →
        ∀ (ζ : ℂ), ζ ≠ 0 →
        let α := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
        let δ := (5 / 4 : ℝ) * (Real.sqrt cGram / ρ)
        α + 4 * δ ≤ 1 →
        let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
          (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
        let phase := fun (n : ℕ) (β : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
          (χ (β j.succ)).compAddMonoidHom Γ.subtype
        ∀ (hphase : ∀ n β j γ, ‖phase n β j γ‖ = 1)
          (hV₀ : V.FiniteAt κ ρ s) (correction : FiniteVolumeJetChart Γ),
        let u := V.periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs hV₀
        let T (r : ℕ) (d : Fin (r + 1) → ℕ) :=
          finiteVolumeBBFColorChartSum Γ τ κ ρ s cGram hρ hs ζ J d (fun _ => u)
        let P (r : ℕ) (d : Fin (r + 1) → ℕ) :=
          ∑ i : Σ (e : {e // e ∈ jetKernelOneStepRetainedBox d})
            (S : JetKernelOneStepSelections (fun i => d i + 2) e.val),
            JetKernelOneStepColorFiber d e.val S,
          let dat := jetKernelOneStepDatumOfFiber (by omega) d i.1.val i.2.1 i.2.2
          let pin : Fin dat.external :=
            ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le dat.nonconstant)⟩
          finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ hs ζ r dat.pairs dat.nonconstant
            (finiteVolumeBBFPeriodizedSelected Γ (q := dat.pairs) (n := dat.external)
              dat.family pin (dat.liftedInput (fun _ => V) τ ρ s) G)
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        ‖(((∑' n, T 0 (fun _ => n)) + ∑' r, ∑' d, T (r + 1) d) - correction) -
          (((∑' n, P 0 (fun _ => n)) + ∑' r, ∑' d, P (r + 1) d) - correction)‖ ≤
          W * (4 * R + 2 * Λ * R ^ 2) := by
  obtain ⟨K, c, hK, hc, hres⟩ :=
    sourceRGShellBounds_windingChartSum_norm_le D κ b cstar hκ hb hb₁ hcstar
  refine ⟨K, c, hK, hc, ?_⟩
  intro Γ finQ basis N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline hlineQ V ρ hρ hs hGram hV
    R hR hRV hsmall ζ hζ α δ hreserve χ phase hphase hV₀ correction u T P W
  let F (r : ℕ) (d : Fin (r + 1) → ℕ) :=
    finiteVolumeBBFWindingChartSum d (fun _ => V) Γ τ κ ρ s cGram hρ hs ζ G J
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  let M := finiteVolumeBBFBulkDegreeMass V (κ + c) ρ s
  have hM : Summable M ∧ (∑' n, M n) = (V.normAt (κ + c) ρ s).toReal :=
    finiteVolumeBBFBulkDegreeMass_tsum V (κ + c) ρ s hV
  have hF := finiteVolumeBBF_windingShell_le_of_orders F M W α δ Λ R hW
    (by dsimp [α]; positivity) (by dsimp [δ]; positivity) hΛ hR hsmall hreserve
    (fun _ => ENNReal.toReal_nonneg) hM.1 (hM.2.trans_le hRV)
    (fun r d => hres Γ basis N hN hshape p θ hθ k c₁ cΓ cGram g hm hg hcost hstop
      A B hJ hA hB Λ hΛ hsum hline d (fun _ => V) ρ hρ hs hGram (fun _ => hV) ζ hζ)
  have hchart (r : ℕ) (d : Fin (r + 1) → ℕ) : T r d - P r d = F r d := by
    have hrad : jetWickAdaptedRadius D k < Real.pi := by
      unfold jetWickAdaptedRadius
      exact (mul_le_mul_of_nonneg_left (by linarith : 2 * s ≤ 4 * s) (norm_nonneg _)).trans_lt hm
    have hh := sourceRGShellBounds_quotient_chart_sub_periodized_eq_winding
      (fun _ => V) Γ θ hθ D k κ ρ c₁ cΓ cGram g hrad hg hcost hκ.le hρ hs (fun _ => hV₀) ζ d 0 hphase
    simp only [sub_zero] at hh
    exact hh
  have hτ (w : Fin 2) (z : ℤ × ℤ) : ‖τ w z‖ = 1 := by
    rw [show τ w z = finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z * θ z from rfl,
      norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have ht (t : Q[Γ]) (l m : JetLeg × Q[Γ]) :
      J (l.1, l.2 + t) (m.1, m.2 + t) = J l m := by
    simp only [J, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hu : ‖u‖ ≤ R := by
    have hn := (V.periodizedChart_norm_le Γ phase hphase κ ρ s hκ.le hρ hs hV₀).2
    have hmono := V.normAt_le_of_spatialWeight_le (ρ := ρ) hs.le (show κ ≤ κ + c by linarith)
    have hr := ENNReal.toReal_mono hV.ne (hn.trans hmono)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hr
    exact hr.trans hRV
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ₀ := Real.sqrt cGram / ρ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hτ₀ : 0 ≤ τ₀ := by dsimp [τ₀]; positivity
  have hreserve₀ : a + 4 * τ₀ ≤ 1 := by
    change (5 / 4 : ℝ) * a + 4 * ((5 / 4 : ℝ) * τ₀) ≤ 1 at hreserve
    linarith
  let MQ := finiteVolumeJetChartDegreeMass Γ u
  have hMQ := finiteVolumeJetChartDegreeMass_tsum Γ u
  have hT := finiteVolumeBBF_windingShell_le_of_orders T MQ 1 a τ₀ Λ R zero_le_one ha hτ₀ hΛ hR
    hsmall hreserve₀ (finiteVolumeJetChartDegreeMass_nonneg Γ u) hMQ.1 (hMQ.2.trans_le hu) (by
      intro r d
      rw [one_mul]
      have h := finiteVolumeBBFColorChartSum_counted Γ τ hτ J ht A B hJ hA hB
        κ ρ s cGram Λ hκ.le hρ hs hGram hΛ hlineQ ζ hζ d (fun _ => u)
      exact h.1.trans h.2)
  have hTsum := (hT.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun r => norm_tsum_le_tsum_norm (hT.2.1 r))).of_norm
  have hFsum := (hF.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun r => norm_tsum_le_tsum_norm (hF.2.1 r))).of_norm
  rw [finiteVolumeBBF_shell_localized_sub_eq_winding T P F correction hchart
    hT.1.of_norm hF.1.of_norm (fun r => (hT.2.1 r).of_norm) (fun r => (hF.2.1 r).of_norm) hTsum hFsum]
  exact hF.2.2.2

end TiltedIsing.Impl.RG
