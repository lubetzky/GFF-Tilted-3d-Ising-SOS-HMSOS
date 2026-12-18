-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPeriodizedShell
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumGridCorrectionSum
import Mathlib.Tactic

/-! # Vacuum shell comparison for the actual incoming chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Compare the vacuum coefficient at the incoming torus chart with
the planar shell series. On the grid recursion the incoming chart is
`U j + A j`, so the chart error is measured before integration
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_incomingVacuumShell_bound_of_chartError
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
          (_site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
          (Proj : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
          (bulk : JetKernel p) (_hbulk : bulk.FiniteAt (κ + c) ρ s)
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
        ∀ incoming : FiniteVolumeJetChart Γ,
          Λ * (‖u‖ + ‖incoming - u‖) ≤ 1 →
          (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
          (∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (α i).1) →
            ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0) →
          (∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (α i).1) →
            ∀ x, finiteVolumeJetChartDecode Γ κ ρ s incoming k α x = 0) →
        let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s incoming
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
          (2 * V) * (s ^ 2 * (‖incoming - u‖ + M * (W + (ρ / ρ') ^ (2 * d + 2)))) := by
  obtain ⟨K, c, hK, hc, hcle, hcompare⟩ :=
    witnessLastMode_periodizedVacuumShell_bound κ b cstar Imax hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro D hD Γ finQ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline ρ hρ hGram hreserve
    d m grid site Proj bulk hbulk hfinite hs ρ' hr hbulk' M hM hsmall hM₁ hM₂
    χ phase hphase u incoming hball hquot hu hin read C W vol torus planar
  let reference (r : ℕ) := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C Proj
    (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u) (r + 1))
  obtain ⟨href, hp, hmass, hwind⟩ :=
    hcompare D hD Γ P N hN hshape θ hθ k c₁ cΓ cGram g hm hg hcost hstop A B hJ hA hB
      Λ hΛ hsum hline ρ hρ hGram hreserve grid site Proj bulk hbulk hfinite hs ρ' hr hbulk'
      M hM hsmall hM₁ hM₂ hphase
  change Summable (fun r => ‖reference r‖) at href
  let error := incoming - u
  have he : u + error = incoming := by dsimp [error]; abel
  have hdecode (k : ℕ) (α : Fin (k + 2) → JetLeg)
      (hα : ¬ InfraredBalancedLabels (fun i => (α i).1)) (x : Fin (k + 1) → Q[Γ]) :
      finiteVolumeJetChartDecode Γ κ ρ s (u + error) k α x = 0 := by
    rw [he]
    exact hin k α hα x
  have hcor := witnessLastMode_gridVacuumCorrection_sum_le Γ p θ hθ g κ ρ s cGram Λ
    hκ.le hρ hs hGram hΛ hreserve A B grid site Proj u error hball hu hdecode hJ hA hB hquot
  dsimp only at hcor
  rw [he] at hcor
  change Summable (fun r => ‖torus r - reference r‖) ∧
    ‖∑' r, (torus r - reference r)‖ ≤ 2 * vol * (s ^ 2 * ‖error‖) at hcor
  have ht : Summable (fun r => ‖torus r‖) :=
    (hcor.1.add href).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => by
      simpa only [sub_add_cancel] using norm_add_le (torus r - reference r) (reference r))
  refine ⟨ht, hp, hmass, ?_⟩
  rw [ht.of_norm.tsum_sub href.of_norm] at hcor
  change ‖(∑' r, reference r) - (vol : ℂ) * ∑' r, planar r‖ ≤
    (2 * vol) * (s ^ 2 * M * (W + (ρ / ρ') ^ (2 * d + 2))) at hwind
  calc
    _ ≤ ‖(∑' r, torus r) - ∑' r, reference r‖ +
        ‖(∑' r, reference r) - (vol : ℂ) * ∑' r, planar r‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := (add_le_add hcor.2 hwind).trans_eq (by dsimp only [error]; ring)

end TiltedIsing.Impl.Transfer
