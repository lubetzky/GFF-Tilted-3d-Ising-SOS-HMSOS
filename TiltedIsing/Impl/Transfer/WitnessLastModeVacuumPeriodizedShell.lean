-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarOrder
import Mathlib.Tactic

/-! # Winding comparison with the unphased planar vacuum coefficient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The actual grid vacuum series for a periodized bulk input has the
full planar coefficient and the two estimated errors, from winding
and from truncation in complete degree (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_periodizedVacuumShell_bound
    (κ b cstar Imax : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hI : 1 ≤ Imax)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ),
        (∀ z, ‖θ z‖ = 1) →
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
        let G := fun l m : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ (ρ : ℝ) (hρ : 0 < ρ), 0 < cGram →
          4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1 →
        ∀ {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
          (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
          (Proj : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
          (bulk : JetKernel p) (hbulk : bulk.FiniteAt (κ + c) ρ s)
          (hfinite : bulk.FiniteAt κ ρ s) (hs : 0 < s)
          (ρ' : ℝ), ρ ≤ ρ' → bulk.FiniteAt (κ + c) ρ' s →
          ∀ M : ℝ, 0 ≤ M → Λ * M ≤ 1 →
            (bulk.normAt (κ + c) ρ s).toReal ≤ M →
            (bulk.normAt (κ + c) ρ' s).toReal ≤ M →
        let χ := fun x : JetLeg => if x.1.val % 2 = 0 then
          (τ (infraredLabelFlavor x.1))⁻¹ else τ (infraredLabelFlavor x.1)
        let phase (m : ℕ) (α : Fin (m + 2) → JetLeg) (j : Fin (m + 1)) :=
          (χ (α j.succ)).compAddMonoidHom Γ.subtype
        ∀ hphase : ∀ m α j γ, ‖phase m α j γ‖ = 1,
        let u := bulk.periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs hfinite
        let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u
        let C := finiteVolumeBBFGridCovariance Γ τ grid g
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        let V : ℝ := Fintype.card Q[Γ]
        let torus (r : ℕ) :=
          grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C Proj read (r + 1))
        let planar (r : ℕ) := witnessLastModePlanarVacuumOrder D g ρ s cGram r bulk
        Summable (fun r => ‖torus r‖) ∧
        Summable (fun r => ‖planar r‖) ∧
        ‖∑' r, planar r‖ ≤ 2 * (s ^ 2 * M) ∧
        ‖(∑' r, torus r) - (V : ℂ) * ∑' r, planar r‖ ≤
          (2 * V) * (s ^ 2 * M * (W + (ρ / ρ') ^ (2 * d + 2))) := by
  obtain ⟨K, c, hK, hc, hcle, hcompare⟩ :=
    witnessLastMode_gridVacuumOrder_truncatedDefect_le κ b cstar Imax hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro D hD Γ finQ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline ρ hρ hGram hreserve
    d m grid site Proj bulk hbulk hfinite hs ρ' hr hbulk' M hM hsmall hM₁ hM₂
    χ phase hphase u read C W vol torus planar
  let G₀ := jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
  have hτ (w : Fin 2) (z : ℤ × ℤ) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hnormG (l m : JetLeg × (ℤ × ℤ)) : ‖G l m‖ = ‖G₀ l m‖ := by
    simp only [G, G₀, norm_mul, hτ, one_mul]
  have hV : 0 ≤ vol := Nat.cast_nonneg _
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  let R := (ρ / ρ') ^ (2 * d + 2)
  have hR : 0 ≤ R := pow_nonneg (div_nonneg hρ.le (hρ.trans_le hr).le) _
  let major (r : ℕ) := witnessLastModeVacuumBranching Λ r * M ^ (r + 1)
  have hbr₀ (r : ℕ) : 0 ≤ witnessLastModeVacuumBranching Λ r := by
    unfold witnessLastModeVacuumBranching
    split_ifs <;> positivity
  have hmajor := witnessLastMode_vacuumBranching_tsum_le Λ M hΛ hM hsmall
  have hplan (r : ℕ) : ‖planar r‖ ≤ s ^ 2 * major r := by
    have h := witnessLastMode_planarVacuumOrder_bound_and_tail D k κ (κ + c) ρ ρ'
      c₁ cΓ cGram Λ g hg hcost (add_nonneg hκ.le hc.le) hρ hr hΛ hreserve r d bulk hbulk hbulk'
      (fun l m => by simpa only [hnormG] using hsum l m)
      (fun l m => by simpa only [hnormG] using hline l m)
    exact h.2.1.trans (by
      change _ ≤ s ^ 2 * (witnessLastModeVacuumBranching Λ r * M ^ (r + 1))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hM₁ _)
        (mul_nonneg (sq_nonneg _) (hbr₀ r)))
  have herror (r : ℕ) : ‖torus r - (vol : ℂ) * planar r‖ ≤ (vol * (s ^ 2 * (W + R))) * major r := by
    let trunc := witnessLastModePlanarVacuumOrderTruncated D g ρ s cGram d r bulk
    have htorus : ‖torus r - (vol : ℂ) * trunc‖ ≤ vol * (s ^ 2 * W) * major r := by
      have h := hcompare D hD Γ P N hN hshape θ hθ k c₁ cΓ cGram g hm hg hcost hstop A B hJ hA hB
        Λ hΛ hsum hline ρ hρ hGram hreserve grid site Proj r bulk hbulk hfinite hs hphase
      refine h.trans ?_
      calc
        _ ≤ vol * (s ^ 2 * W * M ^ (r + 1) * witnessLastModeVacuumBranching Λ r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hM₁ _)
              (mul_nonneg (sq_nonneg _) hW)) (hbr₀ r)) hV
        _ = _ := by dsimp [major]; ring
    have htail : ‖(vol : ℂ) * (trunc - planar r)‖ ≤ vol * (s ^ 2 * R) * major r := by
      have h := witnessLastMode_planarVacuumOrder_bound_and_tail D k κ (κ + c) ρ ρ'
        c₁ cΓ cGram Λ g hg hcost (add_nonneg hκ.le hc.le) hρ hr hΛ hreserve r d bulk hbulk hbulk'
        (fun l m => by simpa only [hnormG] using hsum l m)
        (fun l m => by simpa only [hnormG] using hline l m)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV, norm_sub_rev]
      refine (mul_le_mul_of_nonneg_left h.2.2 hV).trans ?_
      calc
        _ ≤ vol * (R * (s ^ 2 * witnessLastModeVacuumBranching Λ r) * M ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ENNReal.toReal_nonneg hM₂ _)
              (mul_nonneg hR (mul_nonneg (sq_nonneg _) (hbr₀ r)))) hV
        _ = _ := by dsimp [major]; ring
    rw [show torus r - (vol : ℂ) * planar r =
      (torus r - (vol : ℂ) * trunc) + (vol : ℂ) * (trunc - planar r) by ring]
    exact (norm_add_le _ _).trans ((add_le_add htorus htail).trans_eq (by ring))
  have hp := (hmajor.1.mul_left (s ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) hplan
  let err (r : ℕ) := torus r - (vol : ℂ) * planar r
  have he := (hmajor.1.mul_left (vol * (s ^ 2 * (W + R)))).of_nonneg_of_le
    (fun r => norm_nonneg (err r)) herror
  have ht : Summable (fun r => ‖torus r‖) := by
    refine (he.add (hp.mul_left vol)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
    change ‖torus r‖ ≤ ‖err r‖ + vol * ‖planar r‖
    rw [show vol * ‖planar r‖ = ‖(vol : ℂ) * planar r‖ by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV]]
    simpa only [err, sub_add_cancel] using norm_add_le (err r) ((vol : ℂ) * planar r)
  refine ⟨ht, hp, ?_, ?_⟩
  · refine (norm_tsum_le_tsum_norm hp).trans
      ((hp.tsum_le_tsum hplan (hmajor.1.mul_left (s ^ 2))).trans ?_)
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hmajor.2 (sq_nonneg s)).trans_eq (by ring)
  · rw [← tsum_mul_left, ← ht.of_norm.tsum_sub (hp.of_norm.mul_left _)]
    refine (norm_tsum_le_tsum_norm he).trans
      ((he.tsum_le_tsum herror (hmajor.1.mul_left (vol * (s ^ 2 * (W + R))))).trans ?_)
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hmajor.2
      (mul_nonneg hV (mul_nonneg (sq_nonneg _) (add_nonneg hW hR)))).trans_eq (by ring)

end TiltedIsing.Impl.Transfer
