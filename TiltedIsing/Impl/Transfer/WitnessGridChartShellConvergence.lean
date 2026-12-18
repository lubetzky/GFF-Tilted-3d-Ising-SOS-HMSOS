-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridDegreeReserve
import TiltedIsing.Impl.Transfer.LastModeMovingUniformWindingChart
import Mathlib.Tactic

/-! # Normal convergence of lifted shells in the shifted-grid comparison -/

public section
open Classical
open scoped ENNReal InnerProductSpace
namespace TiltedIsing.Impl.Transfer
open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the lifted rows by subtracting the normally convergent winding
series from the normally convergent torus series. -/
private theorem shellSeries_sub_winding
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (T P F : (r : ℕ) → (Fin (r + 1) → ℕ) → E)
    (M : (r : ℕ) → (Fin (r + 1) → ℕ) → ℝ) (B : ℝ)
    (hchart : ∀ r d, T r d - P r d = F r d)
    (hE : ∀ r, Summable (M r)) (hn : ∀ r d, 0 ≤ M r d)
    (hEsum : Summable (fun r => ∑' d, M r d))
    (hTE : ∀ r d, ‖T r d‖ ≤ (4 / 5 : ℝ) ^ (∑ i, (d i + 2)) * M r d)
    (hFu : Summable (fun n => ‖F 0 (fun _ => n)‖))
    (hFb : ∀ r, Summable (fun d => ‖F (r + 1) d‖))
    (hFo : Summable (fun r => ∑' d, ‖F (r + 1) d‖))
    (hFsumBound : ‖(∑' n, F 0 (fun _ => n)) + ∑' r, ∑' d, F (r + 1) d‖ ≤ B) :
    (∀ r, Summable (P r)) ∧ Summable (fun r => ∑' d, P r d) ∧
    ‖(∑' r, ∑' d, T r d) - ∑' r, ∑' d, P r d‖ ≤ B := by
  have hbound (r : ℕ) (d : Fin (r + 1) → ℕ) : ‖T r d‖ ≤ M r d :=
    (hTE r d).trans (mul_le_of_le_one_left (hn r d)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  have hTnorm (r : ℕ) : Summable (fun d => ‖T r d‖) :=
    (hE r).of_nonneg_of_le (fun _ => norm_nonneg _) (hbound r)
  have hTmass (r : ℕ) : ‖∑' d, T r d‖ ≤ ∑' d, M r d :=
    (norm_tsum_le_tsum_norm (hTnorm r)).trans
      ((hTnorm r).tsum_le_tsum (hbound r) (hE r))
  have hTsum : Summable (fun r => ∑' d, T r d) :=
    (hEsum.of_nonneg_of_le (fun _ => norm_nonneg _) hTmass).of_norm
  have hFinner (r : ℕ) : Summable (fun d => ‖F r d‖) := by
    cases r with
    | zero => exact (Equiv.funUnique (Fin 1) ℕ).symm.summable_iff.mp hFu
    | succ r => exact hFb r
  have hFmass (r : ℕ) : ‖∑' d, F (r + 1) d‖ ≤ ∑' d, ‖F (r + 1) d‖ :=
    norm_tsum_le_tsum_norm (hFb r)
  have hFsum' : Summable (fun r => ∑' d, F (r + 1) d) :=
    (hFo.of_nonneg_of_le (fun _ => norm_nonneg _) hFmass).of_norm
  have hFsum : Summable (fun r => ∑' d, F r d) := (summable_nat_add_iff 1).mp hFsum'
  have hP (r : ℕ) (d : Fin (r + 1) → ℕ) : P r d = T r d - F r d := by
    rw [← hchart r d, sub_sub_cancel]
  have hPinner (r : ℕ) : Summable (P r) :=
    ((hTnorm r).of_norm.sub (hFinner r).of_norm).congr (fun d => (hP r d).symm)
  have hPorder (r : ℕ) : (∑' d, P r d) = (∑' d, T r d) - ∑' d, F r d :=
    (tsum_congr (hP r)).trans ((hTnorm r).of_norm.tsum_sub (hFinner r).of_norm)
  have hPsum : Summable (fun r => ∑' d, P r d) :=
    (hTsum.sub hFsum).congr (fun r => (hPorder r).symm)
  refine ⟨hPinner, hPsum, ?_⟩
  have hseries : (∑' r, ∑' d, P r d) = (∑' r, ∑' d, T r d) - ∑' r, ∑' d, F r d :=
    (tsum_congr hPorder).trans (hTsum.tsum_sub hFsum)
  rw [hseries, sub_sub_cancel, hFsum.tsum_eq_zero_add]
  rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq (F 0)]
  exact hFsumBound

set_option backward.isDefEq.respectTransparency false in
/-- The quotient shell and its lifted counterpart converge in the ordered chart.
The difference retains the winding bound, and the quotient series has the
occurrence reserve used to compare with the degree-capped grid integration. -/
theorem witnessGridChart_shellConvergenceAndWinding
    (κ b cstar I : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hI : 1 ≤ I)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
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
          (hV₀ : V.FiniteAt κ ρ s),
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
        (∀ r, Summable (P r)) ∧ Summable (fun r => ∑' d, P r d) ∧
        ‖(∑' r, ∑' d, T r d) - ∑' r, ∑' d, P r d‖ ≤ W * (4 * R + 2 * Λ * R ^ 2) ∧
        (∃ M : (r : ℕ) → (Fin (r + 1) → ℕ) → ℝ,
          (∀ r, Summable (M r)) ∧ (∀ r d, 0 ≤ M r d) ∧
          Summable (fun r => ∑' d, M r d) ∧
          (∀ r d, ‖T r d‖ ≤ (4 / 5 : ℝ) ^ (∑ i, (d i + 2)) * M r d) ∧
          (∑' r, ∑' d, M r d) ≤ 4 * R + 2 * Λ * R ^ 2) := by
  obtain ⟨K, c, hK, hc, hcle, hres⟩ :=
    lastMode_windingChartSum_uniform_of_inverseBound κ b cstar I hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro D hD Γ finQ basis N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline hlineQ V ρ hρ hs hGram hV
    R hR hRV hsmall ζ hζ α δ hreserve χ phase hphase hV₀ u T P W
  let F (r : ℕ) (d : Fin (r + 1) → ℕ) :=
    finiteVolumeBBFWindingChartSum d (fun _ => V) Γ τ κ ρ s cGram hρ hs ζ G J
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  let M := finiteVolumeBBFBulkDegreeMass V (κ + c) ρ s
  have hM : Summable M ∧ (∑' n, M n) = (V.normAt (κ + c) ρ s).toReal :=
    finiteVolumeBBFBulkDegreeMass_tsum V (κ + c) ρ s hV
  have hF := finiteVolumeBBF_windingShell_le_of_orders F M W α δ Λ R hW
    (by dsimp [α]; positivity) (by dsimp [δ]; positivity) hΛ hR hsmall hreserve
    (fun _ => ENNReal.toReal_nonneg) hM.1 (hM.2.trans_le hRV)
    (fun r d => hres D hD Γ basis N hN hshape p θ hθ k c₁ cΓ cGram g hm hg hcost hstop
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
  have hΛu : Λ * ‖u‖ ≤ 1 := (mul_le_mul_of_nonneg_left hu hΛ).trans hsmall
  obtain ⟨E, hE, hn, hEsum, hTE, hEmass⟩ :=
    finiteVolumeBBFColorChartSum_reservedEnvelope Γ τ hτ J ht A B hJ hA hB
      κ ρ s cGram Λ hκ.le hρ hs hGram hΛ hlineQ ζ hζ hreserve u hΛu
  obtain ⟨hP, hPsum, hwind⟩ := shellSeries_sub_winding T P F E _ hchart
    hE hn hEsum hTE hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
  refine ⟨hP, hPsum, hwind, ⟨E, hE, hn, hEsum, hTE, hEmass.trans ?_⟩⟩
  gcongr

end TiltedIsing.Impl.Transfer
