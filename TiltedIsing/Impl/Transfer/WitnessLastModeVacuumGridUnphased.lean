-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumGridColourDefect
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarChannels
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarColours
import Mathlib.Tactic

/-! # Winding comparison with the unphased planar vacuum coefficient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The pinned grid summand differs from the character-independent
planar vacuum coefficient by the winding estimate at a fixed complete
degree and colour choice (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_gridVacuumColour_unphased_defect_le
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
        ∀ {d r : ℕ} (f : Fin (r + 1) → Fin (2*d)),
        let degree := fun i => (f i).val
        let slot := (jetKernelOneStepInputEnum (fun i => degree i + 2)).symm
        ∀ (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool),
        let role := firstTreeChoiceRole (fun j => col (slot j).1 (slot j).2) Finset.univ
        let n := firstTreeRoleCount role .external
        let q := firstTreeRoleCount role .fastBlack
        ∀ (hb : firstTreeRoleCount role .fastWhite = q),
        let σ := firstTreeBalancedRoleEnum role hb
        let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => degree i + 2)) σ
        let hlen (i : Fin (r + 1)) : (a.words i).length = degree i + 2 := by
          simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
            jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
        let pivot (i : Fin (r + 1)) := (finCongr (hlen i).symm) 0
        ∀ (heven : ∀ i, Even (degree i + 2))
          (bulk : Fin (r + 1) → JetKernel p)
          (hbulk : ∀ i, (bulk i).FiniteAt (κ + c) ρ s)
          (hfinite : ∀ i, (bulk i).FiniteAt κ ρ s)
          (hs : 0 < s),
        let χ := fun x : JetLeg => if x.1.val % 2 = 0 then
          (τ (infraredLabelFlavor x.1))⁻¹ else τ (infraredLabelFlavor x.1)
        let phase (m : ℕ) (α : Fin (m + 2) → JetLeg) (j : Fin (m + 1)) :=
          (χ (α j.succ)).compAddMonoidHom Γ.subtype
        ∀ hphase : ∀ m α j γ, ‖phase m α j γ‖ = 1,
        let u := fun i => (bulk i).periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs (hfinite i)
        let M (i : Fin (r + 1)) :=
          (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
            ((bulk i).maskedDegreeNorm (κ + c) s (degree i)
              (jetKernelOneStepWordColorMask (col i))).toReal
        let X := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
          (z ((a.words 0).get (pivot 0))).2 = 0}
        let factor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
        let U (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg)
            (x : Fin (a.words i).length → ℤ × ℤ) :=
          let e := (finCongr (hlen i)).symm
          let α := l ∘ e
          ((degree i + 2).factorial : ℂ)⁻¹ *
            (((ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2) : ℝ) : ℂ) *
              (s : ℂ) ^ jetWordOrder α) *
            (if jetKernelOneStepWordColorMask (col i) α then
              (bulk i).value (degree i + 2) α (x ∘ e) else 0)
        let planar := factor * ∑' z : X, jetKernelOneStepInputProduct a U z.val *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance
            (jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value)
            (fun j => z.val (Fin.castAdd n j)))
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        let Y := {y : (i : Fin (r + 1)) → Fin (degree i + 2) → JetLeg × Q[Γ] // (y 0 0).2 = 0}
        ‖(∑ y : Y, witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram u f y.val col) -
          planar‖ ≤
          s ^ 2 * W * (∏ i, M i) * witnessLastModeVacuumBranching Λ r := by
  obtain ⟨K, c, hK, hc, hcle, hcompare⟩ :=
    witnessLastMode_gridVacuumColour_defect_le κ b cstar Imax hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro D hD Γ finQ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline ρ hρ hGram hreserve
    d r f degree slot col role n q hbal σ a hlen pivot heven bulk hbulk hfinite hs χ phase hphase u
    M X factor U planar W Y
  have h := hcompare D hD Γ P N hN hshape θ hθ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB Λ hΛ hsum hline ρ hρ hGram hreserve f col hbal heven bulk hbulk hfinite hs hphase
  have hn : n = 0 := witnessLastMode_vacuumRole_external_eq_zero (fun j => col (slot j).1 (slot j).2)
  have hm' : jetWickAdaptedRadius D k < Real.pi := by
    unfold jetWickAdaptedRadius
    exact (mul_le_mul_of_nonneg_left (by linarith : 2 * s ≤ 4 * s) (norm_nonneg _)).trans_lt hm
  have hregroup := witnessLastMode_planarVacuumHistorySum_eq_cumulant_of_external_eq_zero
    Γ θ hθ D k κ ρ c₁ cΓ cGram g hm' hg hcost hκ.le hρ hs hn a degree hlen heven col
    bulk hfinite 0 pivot hphase
  dsimp only at h hregroup
  rw [hregroup] at h
  have heq : factor * (∑' z : X, jetKernelOneStepInputProduct a
      (fun i l x => witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (degree i) (col i)
        (l ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm)) z.val *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance G
        (fun j => z.val (Fin.castAdd n j)))) = planar := by
    apply congrArg (factor * ·)
    apply tsum_congr
    intro z
    exact witnessLastMode_vacuumMaskedCumulant_eq_unphased θ hθ D g ρ s cGram hn a degree hlen
      heven col bulk z.val
      (witnessLastMode_vacuumMask_balancedColours degree col hbal (fun j => (z.val j).1))
  rwa [heq] at h

end TiltedIsing.Impl.Transfer
