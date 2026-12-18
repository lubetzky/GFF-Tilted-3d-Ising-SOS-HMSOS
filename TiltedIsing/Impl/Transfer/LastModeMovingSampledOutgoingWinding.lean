-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledShellWinding
public import TiltedIsing.Impl.Transfer.LastModeMovingPeriodGeometry
import TiltedIsing.Impl.RG.CriticalFlowGridPrefixWinding
import Mathlib.Tactic

/-! # Winding error in the outgoing chart norm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- In a single shell of the sampled history, both the discarded degree
tail and the winding error fit the outgoing stretched-exponential
envelope. The size (N ≤ d) follows for the physical grid from
`lastMode_shellGrid_card_ge_scale`. The prefactor is linear in the
incoming chart radius, using the same smallness condition as the shell
comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sampledShell_sub_bulkStep_winding_le
    (κ b cstar I : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hI : 1 ≤ I)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      let rate := min (Real.log (5 / 4 : ℝ)) (c * Real.sqrt (b / (4 * Real.sqrt 2)))
      0 < rate ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 1 ≤ N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
        let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
        ∀ (g : SourceRGNormalizedShells) (k : ℕ) (c₁ cΓ cGram : ℝ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ (g k) → cΓ ≤ cGram →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
          (A B : JetLeg × Q[Γ] → E),
        let s := infraredScale D.shell k
        s ≤ 1 →
        let J := finiteVolumeJetBBFUnitPairing Γ τ (g k) s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        let G := finiteVolumeBBFLiftedUnitPairing D τ (g k) s cGram
        ∀ Λ : ℝ, 0 < Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
        ∀ (V : JetKernel D.shell.p) (ζ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hs : 0 < s), 0 < cGram →
        ∀ _S : JetKernelTreeShellControl (sourceRGShellPairing D (g k)) κ s c₁ cΓ,
        ∀ _hV : V.FiniteAt (κ + c) ρ s,
        ∀ (R : ℝ), 0 ≤ R → (V.normAt (κ + c) ρ s).toReal ≤ R → Λ * R ≤ 1 →
        ‖ζ - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
        (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 →
        let α := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
        let δ := (5 / 4 : ℝ) * (Real.sqrt cGram / ρ)
        α + 4 * δ ≤ 1 →
        let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
          (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
        let phase := fun (n : ℕ) (β : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
          (χ (β j.succ)).compAddMonoidHom Γ.subtype
        ∀ (hτ : ∀ w x, ‖τ w x‖ = 1) (hphase : ∀ n β j γ, ‖phase n β j γ‖ = 1)
          (hV₀ : V.FiniteAt κ ρ s),
        let u := V.periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs hV₀
        let factor := max (250 * (K * c₁ / cGram)) 2
        let next := (sourceRGGaussianStep D g k V).normalize ζ
        ∃ hnext : next.FiniteAt κ ρ (s / 2),
          ∀ (d : ℕ), N ≤ d →
          let T := ∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g k) κ ρ s cGram hρ hs ζ u r
          ‖witnessGridChartAlternating Γ τ hτ κ ρ (s / 2) hρ (half_pos hs) T -
            next.periodizedChart Γ phase hphase κ ρ (s / 2) hκ.le hρ (half_pos hs) hnext‖ ≤
            (6 * (1 + factor)) * R * Real.exp (-rate * Real.sqrt (N * (s / 2))) := by
  obtain ⟨K, c, hK, hc, hcle, hstep⟩ :=
    lastMode_sampledShell_sub_bulkStep_le κ b cstar I hκ hb hb₁ hcstar hI cap hcap
  let rate := min (Real.log (5 / 4 : ℝ)) (c * Real.sqrt (b / (4 * Real.sqrt 2)))
  have hrate : 0 < rate := lt_min (Real.log_pos (by norm_num))
    (mul_pos hc (Real.sqrt_pos.2 (by positivity)))
  refine ⟨K, c, hK, hc, hcle, hrate, ?_⟩
  intro D hD Γ finQ basis N hN hshape θ hθ τ g k c₁ cΓ cGram hm hg hcost hstop
    E hnorm hinner A B s hs₁ J hJ hA hB G Λ hΛ hsum hline hlineQ V ζ ρ hρ hs hGram S
    hV R hR hRV hsmall hnear hplanarReserve hplanarSmall α δ hreserve χ phase hτ hphase
    hV₀ u factor next
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨hnext, hbound⟩ := hstep D hD Γ basis N hN₀ hshape θ hθ g k c₁ cΓ cGram
    hm hg hcost hstop A B hJ hA hB Λ hΛ hsum hline hlineQ V ζ ρ hρ hs hGram S
    hV R hR hRV hsmall hnear hplanarReserve hplanarSmall hreserve hτ hphase hV₀
  refine ⟨hnext, ?_⟩
  intro d hd T
  let e := Real.exp (-rate * Real.sqrt (N * (s / 2)))
  have hexp (a : ℝ) (ha : rate ≤ a) :
      Real.exp (-a * Real.sqrt (N * s)) ≤ e := by
    apply Real.exp_le_exp.mpr
    have hroot : Real.sqrt (N * (s / 2)) ≤ Real.sqrt (N * s) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hN₀.le)
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul ha hroot (Real.sqrt_nonneg _) (hrate.le.trans ha))
  have hdegree : (4 / 5 : ℝ) ^ (2 * d + 2) ≤ e :=
    (finiteVolumeBBFGrid_degreeReserve_le_winding d N s hN hd hs.le hs₁).trans
      (hexp _ (min_le_left _ _))
  have hwind : Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2)))) ≤ e := by
    rw [show s * (b * N / (4 * Real.sqrt 2)) =
      (b / (4 * Real.sqrt 2)) * (N * s) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ b / (4 * Real.sqrt 2)), neg_mul, ← mul_assoc, ← neg_mul]
    exact hexp _ (min_le_right _ _)
  have hfactor : 0 ≤ factor := zero_le_two.trans (le_max_right _ _)
  have hmass : 4 * R + 2 * Λ * R ^ 2 ≤ 6 * R := by
    have h := mul_le_mul_of_nonneg_right hsmall hR
    nlinarith only [h]
  refine (hbound d).trans ?_
  calc
    _ ≤ (e + factor * e) * (6 * R) :=
      mul_le_mul (add_le_add hdegree (mul_le_mul_of_nonneg_left hwind hfactor)) hmass
        (by positivity) (add_nonneg (Real.exp_pos _).le (mul_nonneg hfactor (Real.exp_pos _).le))
    _ = _ := by dsimp only [e]; ring

set_option backward.isDefEq.respectTransparency false in
/-- The one-shell comparison on the physical momentum grid of a
bounded-shape torus. The lower period-map bound and the discarded
degree estimate use the same torus and the same size. The constant
is uniform in the shape, character and dispersion under the common
shell and chart bounds (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_physicalSampledShell_sub_bulkStep_winding_le
    (κ H cstar I cost : ℝ)
    (hκ : 0 < κ) (hH : 0 < H) (hcstar : 0 < cstar) (hI : 1 ≤ I)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ C c rate : ℝ, 0 < C ∧ 0 < c ∧ c ≤ cap ∧ 0 < rate ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
        H ^ 2 / 4 ≤ (T.scale : ℝ) →
        let Γ := torusFirstStepModePeriodLattice T
        let N : ℝ := T.scale
        ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
        let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
        ∀ (g : SourceRGNormalizedShells) (k : ℕ) (c₁ cΓ cGram : ℝ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ (g k) → cΓ ≤ cGram →
          c₁ / cGram ≤ cost →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
          (A B : JetLeg × Q[Γ] → E),
        let s := infraredScale D.shell k
        s ≤ 1 →
        let J := finiteVolumeJetBBFUnitPairing Γ τ (g k) s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        let G := finiteVolumeBBFLiftedUnitPairing D τ (g k) s cGram
        ∀ Λ : ℝ, 0 < Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
        ∀ (V : JetKernel D.shell.p) (ζ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hs : 0 < s), 0 < cGram →
        ∀ _S : JetKernelTreeShellControl (sourceRGShellPairing D (g k)) κ s c₁ cΓ,
        ∀ _hV : V.FiniteAt (κ + c) ρ s,
        ∀ (R : ℝ), 0 ≤ R → (V.normAt (κ + c) ρ s).toReal ≤ R → Λ * R ≤ 1 →
        ‖ζ - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
        (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 →
        let α := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
        let δ := (5 / 4 : ℝ) * (Real.sqrt cGram / ρ)
        α + 4 * δ ≤ 1 →
        let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
          (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
        let phase := fun (n : ℕ) (β : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
          (χ (β j.succ)).compAddMonoidHom Γ.subtype
        ∀ (hτ : ∀ w x, ‖τ w x‖ = 1) (hphase : ∀ n β j γ, ‖phase n β j γ‖ = 1)
          (hV₀ : V.FiniteAt κ ρ s),
        let u := V.periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs hV₀
        let next := (sourceRGGaussianStep D g k V).normalize ζ
        ∃ hnext : next.FiniteAt κ ρ (s / 2),
          ∀ {d : ℕ}, (Fin d ≃ FiniteVolumeBBFGrid Γ) →
          let T := ∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g k) κ ρ s cGram hρ hs ζ u r
          ‖witnessGridChartAlternating Γ τ hτ κ ρ (s / 2) hρ (half_pos hs) T -
            next.periodizedChart Γ phase hphase κ ρ (s / 2) hκ.le hρ (half_pos hs) hnext‖ ≤
            C * R * Real.exp (-rate * Real.sqrt (N * (s / 2))) := by
  let b := min (4 * H)⁻¹ 1
  have hb : 0 < b := lt_min (inv_pos.mpr (by positivity)) zero_lt_one
  obtain ⟨K, c, hK, hc, hcle, hrate, hstep⟩ :=
    lastMode_sampledShell_sub_bulkStep_winding_le κ b cstar I hκ hb (min_le_right _ _) hcstar hI cap hcap
  let rate := min (Real.log (5 / 4 : ℝ)) (c * Real.sqrt (b / (4 * Real.sqrt 2)))
  let C := 6 * (1 + max (250 * (K * cost)) 2)
  have hC : 0 < C := by
    dsimp only [C]
    linarith only [le_max_right (250 * (K * cost)) (2 : ℝ)]
  refine ⟨C, c, rate, hC, hc, hcle, hrate, ?_⟩
  intro D hD T hshape hsize Γ N θ hθ τ g k c₁ cΓ cGram hm hg hcost hratio hstop
    E hnorm hinner A B s hs₁ J hJ hA hB G Λ hΛ hsum hline hlineQ V ζ ρ hρ hs hGram S
    hV R hR hRV hsmall hnear hplanarReserve hplanarSmall α δ hreserve χ phase hτ hphase
    hV₀ u next
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ T.scale
    exact_mod_cast (show 1 ≤ T.scale.val from T.scale.property)
  have hperiod (a : ℝ × ℝ) :
      b * N * momentumNorm a ≤ momentumNorm ((lastMode_shellPeriodBasis T).linear a) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith : 0 ≤ N))
      (momentumNorm_nonneg _)).trans ?_
    exact lastMode_shellPeriodBasis_lower T hH hshape a
  obtain ⟨hnext, hwind⟩ := hstep D hD Γ (lastMode_shellPeriodBasis T) N hN hperiod θ hθ
    g k c₁ cΓ cGram hm hg hcost hstop A B hs₁ hJ hA hB Λ hΛ hsum hline hlineQ
    V ζ ρ hρ hs hGram S hV R hR hRV hsmall hnear hplanarReserve hplanarSmall hreserve hτ hphase hV₀
  refine ⟨hnext, ?_⟩
  intro d grid
  have hd : N ≤ d := lastMode_shellGrid_card_ge_scale T hH hshape hsize grid
  refine (hwind d hd).trans ?_
  have hfactor : 250 * (K * c₁ / cGram) ≤ 250 * (K * cost) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio hK.le) (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right (max_le_max_right 2 hfactor) 1) (by norm_num))
    hR) (Real.exp_pos _).le

end TiltedIsing.Impl.Transfer
