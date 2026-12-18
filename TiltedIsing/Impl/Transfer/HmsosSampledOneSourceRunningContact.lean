-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRemainderOperator
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRemainderInitialization
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredColumns
import Mathlib.Tactic

/-! # The four local contacts of the running one-source derivative -/

public section

namespace TiltedIsing.Impl.RG

private theorem sourceRawBilinearContact_zeroJet_word (α : Fin 2 → JetLeg)
    (h : jetWordOrder α = 0) :
    α = ![((α 0).1, JetMultiIndex.zero), ((α 1).1, JetMultiIndex.zero)] := by
  have hm (i : Fin 2) : (α i).2 = JetMultiIndex.zero := by
    have hi : (α i).2.order ≤ jetWordOrder α :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (α j).2.order) (Finset.mem_univ i)
    rw [h] at hi
    apply Subtype.ext
    funext j
    have hj : (α i).2.val j ≤ (α i).2.order :=
      Finset.single_le_sum (fun k _ => Nat.zero_le ((α i).2.val k)) (Finset.mem_univ j)
    exact Nat.eq_zero_of_le_zero (hj.trans hi)
  funext i
  fin_cases i
  · exact Prod.ext rfl (hm 0)
  · exact Prod.ext rfl (hm 1)

private theorem sourceRawBilinearContact_reverse
    (U : SourceRGRawKernel) (hU : SourceRGRawExteriorField U) (a b : Fin 2) :
    (∑' x, U 2 (sourceRGRawBlackWhiteContactOrder a b true) x) =
      -sourceRGRawBilinearReadout U a b := by
  let π := Equiv.swap (0 : Fin 2) 1
  let e : (Fin 2 → ℤ × ℤ) ≃ (Fin 2 → ℤ × ℤ) := Equiv.arrowCongr π (Equiv.refl _)
  let α := sourceRGRawBlackWhiteContactOrder a b false
  let α' := sourceRGRawBlackWhiteContactOrder a b true
  have hα : α' = α ∘ π := by
    funext i
    fin_cases i <;> simp [α, α', π, sourceRGRawBlackWhiteContactOrder]
  have he (x : Fin 2 → ℤ × ℤ) : e x = x ∘ π := by
    funext i
    simp [e, π]
  change (∑' x, U 2 α' x) = -(∑' x, U 2 α x)
  rw [← e.tsum_eq (U 2 α')]
  simp_rw [he, hα, hU.1 2 α _ π]
  rw [show π.sign = -1 from Equiv.Perm.sign_swap (by decide)]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, tsum_neg]

private theorem sourceRawContact_apply_two (a α : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ) :
    sourceRGRawContactColumn a 2 α x = if α = a ∧ x = 0 then 1 else 0 := by
  change sourceRGRawSector (n := 2) (fun b y => if b = a ∧ y = 0 then 1 else 0) 2 α x = _
  rw [sourceRGRawSector, dite_eq_left rfl]

private theorem sourceRawContact_apply_other (a : Fin 2 → JetLeg) (n : ℕ) (hn : n ≠ 2)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : sourceRGRawContactColumn a n α x = 0 := by
  change sourceRGRawSector (n := 2) (fun b y => if b = a ∧ y = 0 then 1 else 0) n α x = _
  rw [sourceRGRawSector, dite_eq_right hn]

private theorem sourceRawContact_word_injective :
    ∀ (a b a' b' : Fin 2) (t t' : Bool),
      sourceRGRawBlackWhiteContactOrder a b t = sourceRGRawBlackWhiteContactOrder a' b' t' ↔
        a = a' ∧ b = b' ∧ t = t' := by decide

private theorem sourceRawContact_charge_zero : ∀ (a b : Fin 2) (t : Bool),
    ∑ i, jetKernelOneStepColorCharge (sourceRGRawBlackWhiteContactOrder a b t i) = 0 := by decide

private theorem sourceRawContact_find : ∀ (i j : Fin 4),
    jetKernelOneStepColorCharge (i, JetMultiIndex.zero) +
      jetKernelOneStepColorCharge (j, JetMultiIndex.zero) = 0 →
      ∃ (a b : Fin 2) (t : Bool),
        ![(i, JetMultiIndex.zero), (j, JetMultiIndex.zero)] =
          sourceRGRawBlackWhiteContactOrder a b t := by decide

private theorem sourceRawContact_sum (γ : Fin 2 → Fin 2 → ℂ) (a b : Fin 2) (t : Bool) :
    (∑ c : Fin 2, ∑ d : Fin 2, γ c d *
      (sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder c d false) 2
          (sourceRGRawBlackWhiteContactOrder a b t) 0 -
        sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder c d true) 2
          (sourceRGRawBlackWhiteContactOrder a b t) 0)) = if t then -γ a b else γ a b := by
  classical
  have hsum : (∑ c : Fin 2, ∑ d : Fin 2, γ c d *
      (if a = c ∧ b = d then 1 else 0)) = γ a b := by
    rw [Finset.sum_eq_single a]
    · simp only [true_and, eq_self, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single b]
      · simp
      · intro d _ hd
        simp [Ne.symm hd]
      · simp
    · intro c hc hne
      simp [Ne.symm hne]
    · simp
  cases t <;>
    simp only [sourceRawContact_apply_two, sourceRawContact_word_injective, and_true,
      Bool.true_eq_false, and_false, ite_false, sub_zero, zero_sub,
      mul_neg, Finset.sum_neg_distrib, hsum, ite_eq_left, Bool.false_eq]

/-- The difference between the full running derivative and its
zero-jet remainder is precisely the alternating local contact with
its four readouts. The physical word order is retained on both
contact orientations (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRaw_eq_marginalRemainder_add_contacts_of_exteriorField
    (U : SourceRGRawKernel) (hU : SourceRGRawExteriorField U)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    U n α x = sourceRGRawMarginalRemainder U n α x +
      ∑ a : Fin 2, ∑ b : Fin 2, sourceRGRawBilinearReadout U a b *
        (sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b false) n α x -
          sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b true) n α x) := by
  classical
  unfold sourceRGRawMarginalRemainder
  by_cases hn : n = 2
  · subst n
    simp only [true_and]
    by_cases hx : x = 0
    · subst x
      simp only [and_true]
      by_cases hα : jetWordOrder α = 0
      · rw [ite_eq_left hα]
        suffices hc : (∑' y, U 2 α y) =
            ∑ a : Fin 2, ∑ b : Fin 2, sourceRGRawBilinearReadout U a b *
              (sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b false) 2 α 0 -
                sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b true) 2 α 0) by
          rw [← hc, sub_add_cancel]
        by_cases hcharge : ∑ i, jetKernelOneStepColorCharge (α i) = 0
        · have ha := sourceRawBilinearContact_zeroJet_word α hα
          obtain ⟨a, b, t, ht⟩ := sourceRawContact_find (α 0).1 (α 1).1 (by
            rw [Fin.sum_univ_two] at hcharge
            simpa only [jetKernelOneStepColorCharge] using hcharge)
          rw [ha.trans ht, sourceRawContact_sum]
          cases t
          · rfl
          · exact sourceRawBilinearContact_reverse U hU a b
        · have hneq (a b : Fin 2) (t : Bool) : α ≠ sourceRGRawBlackWhiteContactOrder a b t := by
            intro he
            rw [he] at hcharge
            exact hcharge (sourceRawContact_charge_zero a b t)
          have hz (y : Fin 2 → ℤ × ℤ) : U 2 α y = 0 := hU.2 _ _ y hcharge
          simp only [hz, tsum_zero, sourceRawContact_apply_two, hneq, false_and, ite_false,
            sub_self, mul_zero, Finset.sum_const_zero]
      · rw [ite_eq_right hα, sub_zero]
        suffices hs : ∀ a b t, α ≠ sourceRGRawBlackWhiteContactOrder a b t by
          simp only [sourceRawContact_apply_two, hs,
            false_and, ite_false, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
        intro a b t he
        apply hα
        rw [he]
        cases t <;> simp [sourceRGRawBlackWhiteContactOrder, jetWordOrder, Fin.sum_univ_two,
          JetMultiIndex.order, JetMultiIndex.zero]
    · simp only [hx, and_false, ite_false, sub_zero, sourceRawContact_apply_two, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
  · simp only [hn, false_and, ite_false, sub_zero, sourceRawContact_apply_other _ _ hn, sub_self, mul_zero, Finset.sum_const_zero, add_zero]

/-- The running physical derivative at the moving first-step source
has the exterior sign and vanishes in every nonzero charge sector. -/
theorem hmsosSampledOneSource_exteriorField
    [LinearOrder FieldOccurrence] {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ)) (y : ι)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E) (j : ℕ) :
    SourceRGRawExteriorField (sourceRGRawOneSource
      (sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField (movingFirstStepBulkKernel Q K L T sites y) D.shell.p) j) a) := by
  apply sourceRGRawOneSource_exteriorField_of_values _ a
  apply sourceRGSourceFieldDifference_exteriorField_of_initial
  intro A
  exact coefficientRgFirstStepSourceField_exteriorField_of_balancedSupports _ _ A
    (fun S hS m => movingFirstStepBulkKernel_unbalanced Q K L T sites y S hS m)

/-- A representative with the running field's exterior sign and charge
splits into the four physical contacts and the signed centered weighted
columns. The marked slot therefore has an exact expansion before it
enters the Wick contraction (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRaw_eq_centeredColumnSum_add_contacts_of_weightedCoordinates
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : SourceRGRawKernel) (hU : SourceRGRawExteriorField U) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2)
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) (x : Fin (2 * k + 2) → ℤ × ℤ) :
    let C (i : SourceRGRawSourceIndex) :=
      sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i) (2 * k + 2) α x
    Summable (fun i => ‖v i * C i‖) ∧
    U (2 * k + 2) α x = (∑' i, v i * C i) +
      ∑ a : Fin 2, ∑ b : Fin 2, sourceRGRawBilinearReadout U a b *
        (sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b false) (2 * k + 2) α x -
          sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b true) (2 * k + 2) α x) := by
  intro C
  obtain ⟨hsum, hsplit⟩ :=
    sourceRGRawMarginalRemainder_eq_centeredColumns_of_weightedCoordinates hκ hρ hs U v hv k α x
  refine ⟨hsum, ?_⟩
  have hcontact := sourceRGRaw_eq_marginalRemainder_add_contacts_of_exteriorField U hU (2 * k + 2) α x
  rwa [hsplit] at hcontact

end TiltedIsing.Impl.RG
