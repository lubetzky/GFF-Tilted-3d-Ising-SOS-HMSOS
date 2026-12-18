-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartCanonicalSeries
public import TiltedIsing.Impl.Transfer.WitnessGridChartIntegratedKernel
import all TiltedIsing.Impl.Transfer.WitnessGridChartIntegratedKernel
import TiltedIsing.Impl.Transfer.WitnessGridChartCanonicalSeries
import TiltedIsing.Impl.Transfer.WitnessGridChartSeriesMass
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.Transfer.WitnessGridChartShellConvergence
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridDegreeTail
import Mathlib.Tactic

/-! # One-shell winding comparison on an arbitrary bulk representative -/

public section
open Classical
open scoped ENNReal InnerProductSpace
namespace TiltedIsing.Impl.Transfer
open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Compare one actual shifted-grid shell on a periodized input with
the raw normalized bulk output. The input can be the sampled
representative plus its local jets, so the winding estimate needs no
bound on the raw recursion across scales (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sampledShell_sub_bulkStep_le
    (κ b cstar I : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hI : 1 ≤ I)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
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
        let J := finiteVolumeJetBBFUnitPairing Γ τ (g k) s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        let G := finiteVolumeBBFLiftedUnitPairing D τ (g k) s cGram
        ∀ Λ : ℝ, 0 < Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
        ∀ (V : JetKernel D.shell.p) (ζ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hs : 0 < s), 0 < cGram →
        ∀ S : JetKernelTreeShellControl (sourceRGShellPairing D (g k)) κ s c₁ cΓ,
        ∀ hV : V.FiniteAt (κ + c) ρ s,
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
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        let next := (sourceRGGaussianStep D g k V).normalize ζ
        ∃ hnext : next.FiniteAt κ ρ (s / 2),
          ∀ (d : ℕ),
          let T := ∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g k) κ ρ s cGram hρ hs ζ u r
          ‖witnessGridChartAlternating Γ τ hτ κ ρ (s / 2) hρ (half_pos hs) T -
            next.periodizedChart Γ phase hphase κ ρ (s / 2) hκ.le hρ (half_pos hs) hnext‖ ≤
            ((4 / 5 : ℝ) ^ (2 * d + 2) + W) * (4 * R + 2 * Λ * R ^ 2) := by
  obtain ⟨K, c, hK, hc, hcle, hwinding⟩ :=
    witnessGridChart_shellConvergenceAndWinding κ b cstar I hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro D hD Γ finQ basis N hN hshape θ hθ τ g k c₁ cΓ cGram hm hg hcost hstop
    E hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline hlineQ V ζ ρ hρ hs hGram S
    hV R hR hRV hsmall hnear hplanarReserve hplanarSmall α δ hreserve χ phase hτ hphase
    hV₀ u W next
  have hζ : ζ ≠ 0 := by
    intro hz
    rw [hz] at hnear
    norm_num at hnear
  obtain ⟨hP, hPsum, hwind, M, hM, hmM, hMsum, hT, hmass⟩ :=
    hwinding D hD Γ basis N hN hshape D.shell.p θ hθ k c₁ cΓ cGram (g k) hm hg hcost hstop
      A B hJ hA hB Λ hΛ.le hsum hline hlineQ V ρ hρ hs hGram hV R hR hRV hsmall ζ hζ
      hreserve hphase hV₀
  have hmassBulk := witnessGridCanonicalSeries_norm_finite S hρ ζ hnear hplanarReserve
    V hV₀ hplanarSmall
  have hbulk := witnessGridChartAlternating_canonicalSeries_of_summable
    D V Γ θ (g k) κ ρ s c₁ cΓ cGram hρ hGram ζ hζ S hV₀ hτ hphase hmassBulk hP hPsum
  have heq := shellSeries_eq_integration (sourceRGShellPairing D (g k)) V ζ
    κ ρ (s / 2) hρ (half_pos hs) hmassBulk
  rw [← show sourceRGGaussianStep D g k V =
      (jetKernelCanonicalIntegration (fun _ => sourceRGShellPairing D (g k))).integration 0 V from
    sourceStep_eq_integration D g k V] at heq
  dsimp only at hbulk
  change JetKernel.tsum (fun r => JetKernel.tsum (fun d =>
    ((JetKernel.oneStepColorContraction (sourceRGShellPairing D (g k)) (r + 1) d
      (fun _ => V)).smul (((r + 1).factorial : ℂ)⁻¹)).normalize ζ)) = next at heq
  rw [heq] at hbulk
  obtain ⟨hnext, hread⟩ := hbulk
  refine ⟨hnext, ?_⟩
  intro d T
  have htail := finiteVolumeBBFGridStep_sub_fullDegree_le Γ d τ (g k) κ ρ s cGram hρ hs ζ u
    M (4 / 5) (by norm_num) (by norm_num) hM hmM hMsum hT
  rw [← hread, ← map_sub]
  refine (witnessGridChartAlternating_norm_le Γ τ hτ κ ρ (s / 2) hρ (half_pos hs) _).trans ?_
  have htail' := htail.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add htail' hwind)

end TiltedIsing.Impl.Transfer
