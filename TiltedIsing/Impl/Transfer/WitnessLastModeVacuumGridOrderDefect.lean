-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumGridUnphased
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumColourMass
import Mathlib.Tactic

/-! # Winding comparison with the unphased planar vacuum coefficient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The pinned planar vacuum density for one complete degree and colour
choice, before summing the logarithmic order. The phases cancel on the
fully contracted inputs. -/
@[expose] noncomputable def witnessLastModePlanarVacuumColour
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → ℝ × ℝ → ℂ) (ρ s cGram : ℝ)
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (degree : Fin (r + 1) → ℕ)
    (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (bulk : Fin (r + 1) → JetKernel p) : ℂ :=
  let slot := (jetKernelOneStepInputEnum (fun i => degree i + 2)).symm
  let role := firstTreeChoiceRole (fun j => col (slot j).1 (slot j).2) Finset.univ
  let n := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  if hb : firstTreeRoleCount role .fastWhite = q then
    let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => degree i + 2)) σ
    let hlen (i : Fin (r + 1)) : (a.words i).length = degree i + 2 := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    let pivot (i : Fin (r + 1)) := (finCongr (hlen i).symm) 0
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
    factor * ∑' z : X, jetKernelOneStepInputProduct a U z.val *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance
        (jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value)
        (fun j => z.val (Fin.castAdd n j)))
  else 0

/-- The complete logarithmic order on the planar degree box corresponding
to the chosen torus grid. Odd complete degrees have zero contribution. -/
@[expose] noncomputable def witnessLastModePlanarVacuumOrderTruncated
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → ℝ × ℝ → ℂ) (ρ s cGram : ℝ)
    {p : Fin 2 → ℝ × ℝ} (d r : ℕ) (bulk : JetKernel p) : ℂ :=
  ∑ f : Fin (r + 1) → Fin (2 * d),
    if ∀ i, Even ((f i).val + 2) then
      ∑ col : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool,
        witnessLastModePlanarVacuumColour D g ρ s cGram (fun i => (f i).val) col (fun _ => bulk)
    else 0

/-- The vacuum winding bound summed over all degrees and colours
in the actual grid expansion, with the torus volume restored
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_gridVacuumOrder_truncatedDefect_le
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
          (Proj : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (r : ℕ)
          (bulk : JetKernel p) (hbulk : bulk.FiniteAt (κ + c) ρ s)
          (hfinite : bulk.FiniteAt κ ρ s) (hs : 0 < s),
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
        let B := (bulk.normAt (κ + c) ρ s).toReal
        ‖grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C Proj read (r + 1)) -
          (V : ℂ) * witnessLastModePlanarVacuumOrderTruncated D g ρ s cGram d r bulk‖ ≤
          V * (s ^ 2 * W * B ^ (r + 1) * witnessLastModeVacuumBranching Λ r) := by
  obtain ⟨K, c, hK, hc, hcle, hcompare⟩ :=
    witnessLastMode_gridVacuumColour_unphased_defect_le κ b cstar Imax hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro D hD Γ finQ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline ρ hρ hGram hreserve
    d m grid site Proj r bulk hbulk hfinite hs χ phase hphase u read C W vol bulkNorm
  have hu (j : ℕ) (α : Fin (j + 2) → JetLeg)
      (ha : ¬ InfraredBalancedLabels (fun t => (α t).1)) (x : Fin (j + 1) → Q[Γ]) :
      finiteVolumeJetChartDecode Γ κ ρ s u j α x = 0 := by
    rw [(bulk.periodizedChart_norm_le Γ phase hphase κ ρ s hκ.le hρ hs hfinite).1]
    have hz (z : Fin (j + 2) → ℤ × ℤ) : bulk.value (j + 2) α z = 0 :=
      bulk.support _ _ (fun h => ha h.2.2) z
    simp [JetKernel.periodizedRelativeRow, finiteVolumeRelativePeriodization, hz]
  rw [witnessLastMode_gridVacuumOrder_eq_colour_histories Γ p θ hθ g grid site κ ρ s cGram
    hρ hs hGram Proj u hu r]
  dsimp only [vol]
  push_cast
  rw [← mul_sub, norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let Degree := Fin (r + 1) → Fin (2 * d)
  let Colour (f : Degree) := (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool
  let gridTerm (f : Degree) (col : Colour f) :=
    ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
      (y 0 0).2 = 0},
      witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram (fun _ => u) f y.val col
  let planarTerm (f : Degree) (col : Colour f) :=
    witnessLastModePlanarVacuumColour D g ρ s cGram (fun i => (f i).val) col (fun _ => bulk)
  let mass (f : Degree) (col : Colour f) (i : Fin (r + 1)) :=
    (ρ ^ ((f i).val + 2) * s ^ ((((f i).val + 2 : ℕ) : ℝ) / 2 - 2)) *
      (bulk.maskedDegreeNorm (κ + c) s (f i).val (jetKernelOneStepWordColorMask (col i))).toReal
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  have hbranch : 0 ≤ witnessLastModeVacuumBranching Λ r := by
    unfold witnessLastModeVacuumBranching
    split_ifs <;> positivity
  have hcol (f : Degree) (he : ∀ i, Even ((f i).val + 2)) (col : Colour f) :
      ‖gridTerm f col - planarTerm f col‖ ≤
        s ^ 2 * W * (∏ i, mass f col i) * witnessLastModeVacuumBranching Λ r := by
    let slot := (jetKernelOneStepInputEnum (fun i => (f i).val + 2)).symm
    let role := firstTreeChoiceRole (fun j => col (slot j).1 (slot j).2) Finset.univ
    by_cases hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    · dsimp only [role, slot] at hbal
      have h := hcompare D hD Γ P N hN hshape θ hθ k c₁ cΓ cGram g hm hg hcost hstop A B hJ hA hB
        Λ hΛ hsum hline ρ hρ hGram hreserve f col hbal he (fun _ => bulk) (fun _ => hbulk)
        (fun _ => hfinite) hs hphase
      simpa only [gridTerm, planarTerm, witnessLastModePlanarVacuumColour, dite_eq_left hbal, mass] using h
    · dsimp only [role, slot] at hbal
      have hzero : gridTerm f col = 0 := by
        simp only [gridTerm, witnessLastModeVacuumColourHistories, dite_eq_right hbal, Finset.sum_const_zero]
      have hpzero : planarTerm f col = 0 := by
        simp only [planarTerm, witnessLastModePlanarVacuumColour, dite_eq_right hbal]
      rw [hzero, hpzero, sub_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg s) hW)
        (Finset.prod_nonneg fun i _ => by dsimp [mass]; positivity)) hbranch
  let cost := s ^ 2 * W * witnessLastModeVacuumBranching Λ r
  have hcost₀ : 0 ≤ cost := mul_nonneg (mul_nonneg (sq_nonneg s) hW) hbranch
  let degMass (f : Degree) := ∏ i, bulk.oneStepInputDegreeMass (κ + c) ρ s ((f i).val + 2)
  let x (f : Degree) : ℂ :=
    if ∀ i, Even ((f i).val + 2) then ∑ b, gridTerm f b else 0
  let y (f : Degree) : ℂ :=
    if ∀ i, Even ((f i).val + 2) then ∑ b, planarTerm f b else 0
  change ‖(∑ f, x f) - ∑ f, y f‖ ≤ _
  have hdeg (f : Degree) : ‖x f - y f‖ ≤ cost * degMass f := by
    by_cases he : ∀ i, Even ((f i).val + 2)
    · simp only [x, y, ite_eq_left he, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ col, ‖gridTerm f col - planarTerm f col‖ := norm_sum_le _ _
        _ ≤ ∑ col, cost * ∏ i, mass f col i := Finset.sum_le_sum fun col _ => by
          simpa only [cost, mul_right_comm (s ^ 2 * W)] using hcol f he col
        _ = _ := by
          rw [← Finset.mul_sum]
          exact congrArg (cost * ·) (witnessLastMode_sum_vacuumColourMass (fun _ => bulk)
            (κ + c) ρ s hρ hs (fun _ => hbulk) (fun i => (f i).val))
    · simp only [x, y, ite_eq_right he, sub_zero, norm_zero]
      exact mul_nonneg hcost₀ (Finset.prod_nonneg fun i _ =>
        bulk.oneStepInputDegreeMass_nonneg (κ + c) ρ s _)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ f, ‖x f - y f‖ := norm_sum_le _ _
    _ ≤ ∑ f, cost * degMass f := Finset.sum_le_sum (fun f _ => hdeg f)
    _ = cost * ∑ f, degMass f := (Finset.mul_sum _ _ _).symm
    _ ≤ cost * bulkNorm ^ (r + 1) := by
      apply mul_le_mul_of_nonneg_left _ hcost₀
      simpa only [degMass, bulkNorm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        witnessLastMode_sum_vacuumDegreeMass_le (v := r + 1) (d := 2 * d) (fun _ => bulk)
          (κ + c) ρ s (fun _ => hbulk)
    _ = _ := by dsimp [cost]; ring

end TiltedIsing.Impl.Transfer
