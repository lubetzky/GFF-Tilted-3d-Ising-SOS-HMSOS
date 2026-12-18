-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalRemainderAction
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFiniteMarkedSum
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningContact
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMarkedHomogeneity
import Mathlib.Tactic

/-! # The four contact terms in the signed local branching series -/

public section

namespace TiltedIsing.Impl.RG

/-- The colors and orientation of an ordered source contact. -/
abbrev HmsosSampledSourceContactIndex := Fin 2 × Fin 2 × Bool

/-- The signed local contact carried by one orientation and pair of colors. -/
@[expose] noncomputable def sourceRGRawOrderedSourceContact
    (Γ : Fin 2 → Fin 2 → ℂ) (i : HmsosSampledSourceContactIndex) : SourceRGRawKernel :=
  fun n α x => (if i.2.2 then -Γ i.1 i.2.1 else Γ i.1 i.2.1) *
    sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder i.1 i.2.1 i.2.2) n α x

/-- An ordered contact has finite anchored coefficient mass. -/
theorem sourceRGRawOrderedSourceContact_discMass (κ ρ s : ℝ)
    (Γ : Fin 2 → Fin 2 → ℂ) (i : HmsosSampledSourceContactIndex) :
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖sourceRGRawOrderedSourceContact Γ i z.1 z.2.1 z.2.2‖) := by
  let α := sourceRGRawBlackWhiteContactOrder i.1 i.2.1 i.2.2
  refine summable_of_ne_finset_zero (s := {⟨2, α, 0⟩}) ?_
  rintro ⟨n, β, x⟩ hz
  have h : sourceRGRawContactColumn α n β x = 0 := by
    change sourceRGRawSector (n := 2) (fun a y => if a = α ∧ y = 0 then 1 else 0) n β x = 0
    by_cases hn : n = 2
    · subst n
      rw [sourceRGRawSector, dite_eq_left rfl]
      apply ite_eq_right
      intro hc
      change β = α ∧ x = 0 at hc
      exact hz (Finset.mem_singleton.mpr (by rw [hc.1, hc.2]))
    · exact dite_eq_right hn
  simp only [sourceRGRawOrderedSourceContact, α, h, mul_zero, norm_zero]

/-- Summing ordered contacts gives the four exterior bilinear contacts. -/
theorem sourceRGRawOrderedSourceContact_sum (Γ : Fin 2 → Fin 2 → ℂ) (n : ℕ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (∑ i : HmsosSampledSourceContactIndex, sourceRGRawOrderedSourceContact Γ i n α x) =
      ∑ a : Fin 2, ∑ b : Fin 2, Γ a b *
        (sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b false) n α x -
          sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b true) n α x) := by
  simp only [HmsosSampledSourceContactIndex, Fintype.sum_prod_type, Fintype.sum_bool, sourceRGRawOrderedSourceContact]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Bool.false_eq_true, ite_false, ite_true, neg_mul, mul_sub]
  ring

/-- The local signed branching series splits exactly into the
centered weighted input and the four alternating contacts.
This identifies the contact terms that enter the bounded local operator
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalSeries_split_contacts_of_discMass
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2)
    (U : SourceRGRawKernel) (hU : SourceRGRawExteriorField U) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let R := sourceRGRawMarginalRemainder U
    let Γ := sourceRGRawBilinearReadout U
    JetKernelTreeShellControl g κ s c₁ cΓ → s ≤ 1 →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖R z.1 z.2.1 z.2.2‖) →
    ∀ w w' : Fin 2,
      (∑' z, sourceRGRawLocalSeriesTerm g ζ V.value U w w' z) =
        (∑' z, sourceRGRawLocalSeriesTerm g ζ V.value R w w' z) +
          ∑ a, ∑ b, Γ a b * hmsosSampledSourceLocalContactColumn g ζ V.value a b w w' := by
  intro s ζ g V R Γ G hs hV hVbound hR w w'
  let L : Option HmsosSampledSourceContactIndex → SourceRGRawKernel :=
    fun t => t.elim R (sourceRGRawOrderedSourceContact Γ)
  have hL (t : Option HmsosSampledSourceContactIndex) : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖L t z.1 z.2.1 z.2.2‖) := by
    cases t with
    | none => exact hR
    | some t => exact sourceRGRawOrderedSourceContact_discMass κ ρ s Γ t
  have hsplit : U = fun n α x => ∑ t, L t n α x := by
    funext n α x
    simp only [Fintype.sum_option, L, Option.elim, sourceRGRawOrderedSourceContact_sum, Γ, R]
    exact sourceRGRaw_eq_marginalRemainder_add_contacts_of_exteriorField U hU n α x
  let T (t : Option HmsosSampledSourceContactIndex) := sourceRGRawLocalSeriesTerm g ζ V.value (L t) w w'
  have hT (t : Option HmsosSampledSourceContactIndex) : Summable (T t) := by
    obtain ⟨hm, hP, -⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos (L t) (hL t)
    exact (hmsosSampledOneSourceLocalSeries_of_markedDegreeMass O hcausal hnorm hnormSmall j
      hρ hdegree hsmall G hV hVbound (L t) w w' hm hP).1.of_norm
  have he (z : SourceRGRawLocalSeriesIndex) :
      sourceRGRawLocalSeriesTerm g ζ V.value U w w' z = ∑ t, T t z := by
    by_cases hz : ∀ i, 2 ≤ z.1.2.2 i ∧ Even (z.1.2.2 i)
    · simp only [T, sourceRGRawLocalSeriesTerm, ite_eq_left hz, sourceRGRawLocalFiberTerm]
      conv_lhs => rw [hsplit]
      rw [sourceRGRawColorContraction_update_fintypeSum_of_discMass G hs hρ _ _ V hV L hL]
      simp only [Finset.mul_sum]
    · simp only [T, sourceRGRawLocalSeriesTerm, ite_eq_right hz, Finset.sum_const_zero]
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun t _ => hT t)]
  simp only [Fintype.sum_option, T, L, Option.elim]
  congr 1
  simp only [HmsosSampledSourceContactIndex, Fintype.sum_prod_type, Fintype.sum_bool,
    hmsosSampledSourceLocalContactColumn, hmsosSampledSourceLocalBranchColumn,
    sourceRGRawBlackWhiteContactOrder, Bool.false_eq_true, ite_true, ite_false]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  let F (rev : Bool) := sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b rev)
  change (∑' z, sourceRGRawLocalSeriesTerm g ζ V.value (fun n α x => (-Γ a b) * F true n α x) w w' z) +
    (∑' z, sourceRGRawLocalSeriesTerm g ζ V.value (fun n α x => Γ a b * F false n α x) w w' z) =
      Γ a b * ((∑' z, sourceRGRawLocalSeriesTerm g ζ V.value (F false) w w' z) -
        ∑' z, sourceRGRawLocalSeriesTerm g ζ V.value (F true) w w' z)
  simp_rw [sourceRGRawLocalSeriesTerm_mul, tsum_mul_left]
  ring

end TiltedIsing.Impl.RG
