-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBalance
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRelativeRows
import Mathlib.Tactic

/-! # Grouping the signed ultraviolet words by their quotient-site data -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The flavour assignment labels a spatial word without changing its color order. -/
@[expose] def ultravioletWordLabels {I : Type*} {k : ℕ} (e : Fin k → I)
    (b : I → Bool) (w : Fin k → Fin 2) : Fin k → JetLeg :=
  fun i => (if b (e i) then jetBlackLabel (w i) else jetWhiteLabel (w i), JetMultiIndex.zero)

/-- Signed coefficients grouped by the surviving quotient sites and jet
labels. The order within each word is inherited from the spatial
exterior basis. -/
@[expose] noncomputable def lastMode_ultravioletGroupedSiteRows
    {Γ : AddSubgroup (ℤ × ℤ)} {d : ℕ} (b : Fin (2 * d) → Bool)
    (x : Fin (2 * d) → Q[Γ]) (c : Finset (Fin (2 * d)) → ℂ) :
    LastModeUltravioletSiteRows Γ :=
  fun n a z => ∑ U : Finset (Fin (2 * d)),
    if h : U.card = n + 2 then
      let e := U.orderEmbOfFin h
      ∑ w : Fin (n + 2) → Fin 2,
        if ultravioletWordLabels e b w = a ∧ x ∘ e = z then c U else 0
    else 0

private theorem ultravioletWord_sum_cast {X : Type*} [AddCommMonoid X]
    {d k : ℕ} (U : Finset (Fin (2 * d))) (h : U.card = k)
    (F : (j : ℕ) → (Fin j → Fin (2 * d)) → (Fin j → Fin 2) → X) :
    (∑ w : Fin k → Fin 2, F k (U.orderEmbOfFin h) w) =
      ∑ w : Fin U.card → Fin 2, F U.card (U.orderEmbOfFin rfl) w := by
  subst k
  rfl

/-- The finite sum of signed words is unchanged when its summands are
grouped by degree, jet labels and quotient sites. The retained fields
may be any site table, in particular the actual shifted-grid table. -/
private theorem lastMode_ultravioletGroupedSiteRows_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d m : ℕ}
    (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → Q[Γ])
    (c : Finset (Fin (2 * d)) → ℂ)
    (ψ : JetLeg → Q[Γ] → GeneratorSpace m) :
    (∑ n ∈ Finset.range (2 * d),
      ∑ a : Fin (n + 2) → JetLeg, ∑ z : Fin (n + 2) → Q[Γ],
        lastMode_ultravioletGroupedSiteRows b x c n a z •
          ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => ψ (a i) (z i))) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin (2 * d)) => 2 ≤ U.card),
        c U • ∑ w : Fin U.card → Fin 2,
          ExteriorAlgebra.ιMulti ℂ U.card
            (fun i => ψ (ultravioletWordLabels (U.orderEmbOfFin rfl) b w i)
              (x (U.orderEmbOfFin rfl i))) := by
  let term k (a : Fin k → JetLeg) (z : Fin k → Q[Γ]) :=
    ExteriorAlgebra.ιMulti ℂ k (fun i => ψ (a i) (z i))
  let F k (e : Fin k → Fin (2 * d)) (w : Fin k → Fin 2) :=
    term k (ultravioletWordLabels e b w) (x ∘ e)
  have hterm (n : ℕ) (U : Finset (Fin (2 * d))) :
      (∑ a : Fin (n + 2) → JetLeg, ∑ z : Fin (n + 2) → Q[Γ],
        (if h : U.card = n + 2 then
          ∑ w : Fin (n + 2) → Fin 2,
            if ultravioletWordLabels (U.orderEmbOfFin h) b w = a ∧
              x ∘ U.orderEmbOfFin h = z then c U else 0
         else 0) • term (n + 2) a z) =
      if U.card = n + 2 then c U •
        ∑ w : Fin U.card → Fin 2, F U.card (U.orderEmbOfFin rfl) w else 0 := by
    by_cases h : U.card = n + 2
    · simp only [dite_eq_left h, ite_eq_left h, Finset.sum_smul]
      have hsum (w : Fin (n + 2) → Fin 2) :
          (∑ a : Fin (n + 2) → JetLeg, ∑ z : Fin (n + 2) → Q[Γ],
            (if ultravioletWordLabels (U.orderEmbOfFin h) b w = a ∧
              x ∘ U.orderEmbOfFin h = z then c U else 0) • term (n + 2) a z) =
          c U • F (n + 2) (U.orderEmbOfFin h) w := by
        simp only [ite_smul, zero_smul, ite_and]
        simp [F]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 2) → Q[Γ])))
        (t := (Finset.univ : Finset (Fin (n + 2) → Fin 2)))]
      rw [Finset.sum_comm]
      simp_rw [hsum]
      rw [← Finset.smul_sum, ultravioletWord_sum_cast U h F]
    · simp [h]
  calc
    _ = ∑ n ∈ Finset.range (2 * d), ∑ U : Finset (Fin (2 * d)),
        if U.card = n + 2 then c U • ∑ w, F U.card (U.orderEmbOfFin rfl) w else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      simp only [lastMode_ultravioletGroupedSiteRows, Finset.sum_smul]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 2) → Q[Γ])))
        (t := (Finset.univ : Finset (Finset (Fin (2 * d)))))]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      exact hterm n U
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro U _
      by_cases h : 2 ≤ U.card
      · have hcard : U.card ≤ 2 * d := by simpa using U.card_le_univ
        have hn : U.card - 2 ∈ Finset.range (2 * d) := Finset.mem_range.mpr (by omega)
        rw [ite_eq_left h, Finset.sum_eq_single (U.card - 2)]
        · rw [ite_eq_left (by omega)]
          rfl
        · intro n _ hne
          exact ite_eq_right (by omega)
        · exact fun h' => (h' hn).elim
      · have hne (n : ℕ) : U.card ≠ n + 2 := by omega
        simp [h, hne]

private theorem ultravioletWordLabels_balanced
    {I : Type*} [LinearOrder I] {k : ℕ} (U : Finset I) (h : U.card = k)
    (b : I → Bool) (w : Fin k → Fin 2)
    (hcount : (U.filter (fun j => b j = true)).card = (U.filter (fun j => b j = false)).card) :
    InfraredBalancedLabels (fun i => (ultravioletWordLabels (U.orderEmbOfFin h) b w i).1) := by
  let e := (U.orderEmbOfFin h).toEmbedding
  have hmap : Finset.univ.map e = U := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change i ∈ Set.range (U.orderEmbOfFin h) ↔ i ∈ U
    rw [Finset.range_orderEmbOfFin]
    rfl
  have hc (p : I → Prop) [DecidablePred p] :
      (Finset.univ.filter (fun i => p (e i))).card = (U.filter p).card := by
    rw [← hmap, Finset.filter_map, Finset.card_map]
    rfl
  have hb0 (i : Fin k) :
      (ultravioletWordLabels e b w i).1.val % 2 = 0 ↔ b (e i) = true := by
    cases hi : b (e i) <;> simp [ultravioletWordLabels, hi, jetBlackLabel, jetWhiteLabel]
  have hb1 (i : Fin k) :
      (ultravioletWordLabels e b w i).1.val % 2 = 1 ↔ b (e i) = false := by
    cases hi : b (e i) <;> simp [ultravioletWordLabels, hi, jetBlackLabel, jetWhiteLabel]
  change InfraredBalancedLabels (fun i => (ultravioletWordLabels e b w i).1)
  unfold InfraredBalancedLabels
  rw [Finset.filter_congr (fun i _ => hb0 i), Finset.filter_congr (fun i _ => hb1 i),
    hc (fun i => b i = true), hc (fun i => b i = false)]
  exact hcount

private theorem ultravioletGroupedSiteRows_eq_zero_of_unbalanced
    {Γ : AddSubgroup (ℤ × ℤ)} {d : ℕ} (b : Fin (2 * d) → Bool)
    (x : Fin (2 * d) → Q[Γ]) (c : Finset (Fin (2 * d)) → ℂ)
    (hc : ∀ U, c U ≠ 0 →
      (U.filter (fun i => b i = true)).card = (U.filter (fun i => b i = false)).card)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (ha : ¬ InfraredBalancedLabels (fun i => (a i).1))
    (z : Fin (n + 2) → Q[Γ]) :
    lastMode_ultravioletGroupedSiteRows b x c n a z = 0 := by
  unfold lastMode_ultravioletGroupedSiteRows
  apply Finset.sum_eq_zero
  intro U _
  by_cases h : U.card = n + 2
  · rw [dite_eq_left h]
    apply Finset.sum_eq_zero
    intro w _
    split_ifs with hmatch
    · by_contra hn
      exact ha (hmatch.1 ▸ ultravioletWordLabels_balanced U h b w (hc U hn))
    · rfl
  · exact dite_eq_right h

set_option backward.isDefEq.respectTransparency false in
/-- The actual moving logarithm in positive degree, grouped by its signed
site coefficients. Color balance eliminates the degree-one terms before
grouping the words (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletGridLogCoefficient_eq_groupedSiteRows
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (r : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let rB := c / Real.sqrt cut.cutoff.d.1
    let rW := c * Real.sqrt cut.cutoff.d.1
    let moment := firstSourceExternalMomentSeries
      (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member y))
      (witnessSpatialInteraction D β ξ hT cut y c out)
    let W := firstSourceOrdinaryLogCoefficient moment r
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let b j := (out j).2
    let scale j := if b j then volume * (f * (n⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let K := lastMode_ultravioletGroupedSiteRows b x (fun U =>
      (monomialBasis d).coord U W * ∏ i, scale (U.orderEmbOfFin rfl i))
    ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p)
        (W - grassmannScalarPart d W • 1) =
      ∑ k ∈ Finset.range (2 * d), ∑ a : Fin (k + 2) → JetLeg, ∑ z : Fin (k + 2) → Q[Γ],
        K k a z • ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i =>
          finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) (a i).1 (a i).2 (z i)) ∧
    (∀ k (a : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (a i).1) →
      ∀ z, K k a z = 0) := by
  intro Γ τ volume n f rB rW moment W x b scale K
  let ψ : JetLeg → Q[Γ] → GeneratorSpace m := fun a z =>
    finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) a.1 a.2 z
  let coeff U := (monomialBasis d).coord U W * ∏ i, scale (U.orderEmbOfFin rfl i)
  have hpoly := S.ultravioletGridLogCoefficient_eq_siteWords β ξ hT cut c out grid p r
  have hbal := S.ultravioletLogCoefficient_colourBalanced β ξ hT cut c out r
  have hgroup := lastMode_ultravioletGroupedSiteRows_sum Γ b x coeff ψ
  refine ⟨?_, ?_⟩
  swap
  · apply ultravioletGroupedSiteRows_eq_zero_of_unbalanced
    intro U hU
    apply hbal U
    intro hz
    apply hU
    rw [hz, zero_mul]
  change _ = ∑ k ∈ Finset.range (2 * d), ∑ a : Fin (k + 2) → JetLeg, ∑ z : Fin (k + 2) → Q[Γ],
    lastMode_ultravioletGroupedSiteRows b x coeff k a z •
      ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i => ψ (a i) (z i))
  rw [hgroup, hpoly]
  symm
  apply Finset.sum_subset
  · intro U hU
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    have hc := (Finset.mem_filter.mp hU).2
    intro h
    simp [h] at hc
  · intro U hU h
    have hcard : U.card = 1 := by
      have hn := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hU))
      have hu : ¬ 2 ≤ U.card := fun h' => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    have hz : (monomialBasis d).coord {i} W = 0 := by
      by_contra hn
      have hb := hbal {i} hn
      change (({i} : Finset (Fin (2 * d))).filter (fun j => (out j).2 = true)).card =
        (({i} : Finset (Fin (2 * d))).filter (fun j => (out j).2 = false)).card at hb
      cases hi : (out i).2 <;> simp [Finset.filter_singleton, hi] at hb
    change coeff {i} • _ = 0
    dsimp only [coeff]
    rw [hz, zero_mul, zero_smul]

end TiltedIsing.Impl.Transfer
