-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedPinnedMass
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.TorusFirstStepImageExteriorOrdering
import Mathlib.Tactic

/-! # Absolute finite-period sums for retained tests of the centered insertion -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The ordered generator labels of a retained word with unit coefficient. -/
@[expose] def nativeCenteredRetainedGenerator {n : ℕ} (l : Fin n) : Fin (2*n) :=
  Fin.castLE (by omega) l

private theorem retainedGenerator_injective (n : ℕ) :
    Function.Injective (@nativeCenteredRetainedGenerator n) :=
  fun _ _ h => Fin.ext (congrArg (fun a : Fin (2*n) => a.val) h)

private theorem retainedGenerator_coord_enorm (n : ℕ) :
    ‖(monomialBasis n).coord (Finset.univ.image (@nativeCenteredRetainedGenerator n))
      (ExteriorAlgebra.ιMulti ℂ n (fun l => Pi.single (nativeCenteredRetainedGenerator l) 1))‖ₑ = 1 := by
  let v := @nativeCenteredRetainedGenerator n
  let c := (monomialBasis n).coord (Finset.univ.image v)
     (ExteriorAlgebra.ιMulti ℂ n (fun l => Pi.single (v l) 1))
  have hc : c * c = 1 := by
    simpa [c] using
      torusFirstStep_imageOrderedExteriorSign v (retainedGenerator_injective n) 1
  have h := congrArg norm hc
  rw [norm_mul, norm_one] at h
  change ‖c‖ₑ = 1
  rw [← ofReal_norm, show ‖c‖ = 1 by nlinarith [norm_nonneg c], ENNReal.ofReal_one]

/-- The finite positive-degree retained test for one subset. The
exterior coordinate supplies a fixed ordered unit word. All dependence
on the retained positions and colors is in the relative test. -/
@[expose] noncomputable def nativeCenteredProjectedTorusSubsetPair
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r : ℕ} {f : Fin (r+1) → ℕ} (root : Fin (r+1))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (K : ∀ i, Finset (Fin (f i)))
    (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) → ℂ) : ℂ := by
  classical
  let t := ∑ i, (K i).card
  exact if ht : 0 < t then
    let k := Classical.choice (centeredProjected_placement_exists K)
    let role := referenceUV_torusPlacedRole β k.val
    if hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      let q := firstTreeRoleCount role .fastBlack
      let n := firstTreeRoleCount role .external
      let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
      let pick := centeredProjectedWickSlot β k.val hb
      let χ (l : Fin q) : ℤˣ := if (β (pick (.inl l)).1 (pick (.inl l)).2).1 then 1 else -1
      let ψ (l : Fin q) : ℤˣ := if (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1 then 1 else -1
      let γ (l : Fin n) := β (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
      let hn : n = t := by
        simpa only [Fintype.card_fin] using Fintype.card_congr
          (nativeCenteredExternalLabels β k.val k.property.1)
      let a : Fin n := ⟨0, hn.symm ▸ ht⟩
      let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
      let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
      let T := packet7InitialRadius D / 2 * L
      let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ((T : ℂ)^2)⁻¹ * ∫ᵛ y, nativeCenteredProjectedRestoredWordTest D g j L A e u
          H.1.val H.2.val pick χ ψ (.inl a) (fun v => test n γ (v ∘ Sum.inl)) y
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
    else 0
  else 0

private theorem normalizedProjectedHistory_sum_le {r q : ℕ}
    (b w : Fin q → Fin (r+1)) (m : Fin (r+1) → ℕ)
    (hm : ∀ i, Nat.card {l : Fin q ⊕ Fin q // Sum.elim b w l = i} = m i)
    (F : JetKernelOneStepWickHistories b w → ℂ) (C : ℝ≥0∞) (hF : ∀ h, ‖F h‖ₑ ≤ C) :
    ‖∑ h, F h‖ₑ ≤ (Nat.card (JetKernelOneStepAssignedWickTrees m) : ℝ≥0∞) * C := by
  classical
  have hcount := jetKernelOneStep_wick_histories_card_le b w
  rw [funext hm] at hcount
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun h _ => hF h).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_le_mul' (by exact_mod_cast hcount) le_rfl

private theorem selectedCenteredZero_projectedTorusUnitHistory_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        ‖nativeStepRatio D g 0‖ ≤ 1/2 →
        ∀ {L : ℝ}, 0 < L → ‖adaptedMode L (0,0)‖ ≤ c →
        ∀ [Fact (0 < c/2*L)] {r q n : ℕ} {f : Fin (r+1) → ℕ},
        (∀ i, Even (f i)) → Even n →
        ∀ (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
          (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
          (χ ψ : Fin q → ℤˣ) (anchor : Fin n ⊕ Fin 0),
        A.blackVertex = (fun i => (pick (.inl i)).1) →
        A.whiteVertex = (fun i => (pick (.inr (.inl i))).1) →
        ∀ (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
          (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (_hF : Measurable F)
          (M : ℝ) (_hM : ∀ y, ‖F y‖ ≤ M) (root : Fin (r+1))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let T := c/2*L
        let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
        let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
        let word := nativeCenteredProjectedRestoredWordTest D g 0 L A e u H.1.val H.2.val pick χ ψ anchor F
        let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
        ‖((T : ℂ)^2)⁻¹ * ∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤
          ENNReal.ofReal M * (ENNReal.ofReal B ^ r *
            ENNReal.ofReal ((max 1 (384/Real.pi^2))^(q-r))) * ∏ i, (U i).variation univ := by
  obtain ⟨B, hB, H⟩ := selectedCenteredProjectedRestoredWordTest_pair_enorm_le P
  refine ⟨B, hB, ?_⟩
  intro i g D c hz L hL hp _ r q n f he hn A pick χ ψ anchor hb hw h F hF M hM root U _ T e u word μ
  have hf := H i g 0 hz hL (by simpa using hp) he hn A e u pick χ ψ anchor
    hb hw h F hF M hM root U
  have hext := retainedGenerator_coord_enorm n
  change ‖(monomialBasis n).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖ₑ = 1 at hext
  simp only [hext, mul_one, pow_zero, inv_one, div_one] at hf
  refine hf.trans (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)) le_rfl)
  rw [ENNReal.ofReal_pow (zero_le_one.trans (le_max_left _ _))]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

/-- Sum all finite positive-degree retained subsets of a fixed tuple at
shell zero. At finite period the test pays one degree reserve per
incoming block. The Haar normalization has already removed the common
translation area, so the bound is uniform in the period. -/
theorem selectedCenteredZero_projectedTorusSubsetSum_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ : ℝ, 0 < B ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let d := c/2
      ‖nativeStepRatio D g 0‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → ‖adaptedMode L (0,0)‖ ≤ c →
      ∀ [Fact (0 < d*L)], ∀ {r : ℕ}, 0 < r →
      ∀ (f : Fin (r+1) → ℕ), (∀ i, Even (f i)) →
      ∀ (β : ∀ i, Fin (f i) → Bool × Bool) (root : Fin (r+1))
        (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [∀ i, IsFiniteMeasure (U i).variation],
      ∀ a A : ℝ, 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
      ∀ test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) → ℂ,
      (∀ n γ, Measurable (test n γ)) → (∀ n γ y, ‖test n γ y‖ ≤ a^n) →
      (∑ K : (∀ i, Finset (Fin (f i))),
        ‖nativeCenteredProjectedTorusSubsetPair D g 0 L root β U K test‖ₑ) ≤
        (∏ k, (U k).variation univ) *
          ENNReal.ofReal (((r+1-2).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k)) := by
  classical
  obtain ⟨B, hB, H⟩ := selectedCenteredZero_projectedTorusUnitHistory_le P
  let Γ : ℝ := max 1 (384 / Real.pi^2)
  refine ⟨B, Γ, hB, le_max_left _ _, ?_⟩
  intro i g D c d hz L hL hp _ r hr f he β root U _ a A ha hA test htest hbound
  let M := ∏ k, (U k).variation univ
  let F (K : ∀ i, Finset (Fin (f i))) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (K i).card)) : ℝ≥0∞) *
      ENNReal.ofReal B ^ r *
        ENNReal.ofReal (Γ^((∑ i, (f i - (K i).card))/2 - r))
  have hK (K : ∀ i, Finset (Fin (f i))) :
      ‖nativeCenteredProjectedTorusSubsetPair D g 0 L root β U K test‖ₑ ≤
        M * (ENNReal.ofReal (a^(∑ i, (K i).card)) * F K) := by
    unfold nativeCenteredProjectedTorusSubsetPair
    dsimp only
    split_ifs with ht hb
    · let t := ∑ i, (K i).card
      let k := Classical.choice (centeredProjected_placement_exists K)
      let role := referenceUV_torusPlacedRole β k.val
      let q := firstTreeRoleCount role .fastBlack
      let n := firstTreeRoleCount role .external
      let G := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
      let pick := centeredProjectedWickSlot β k.val hb
      let χ (l : Fin q) : ℤˣ := if (β (pick (.inl l)).1 (pick (.inl l)).2).1 then 1 else -1
      let ψ (l : Fin q) : ℤˣ := if (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1 then 1 else -1
      let γ (l : Fin n) := β (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
      have hn : n = t := by
        simpa only [Fintype.card_fin] using Fintype.card_congr
          (nativeCenteredExternalLabels β k.val k.property.1)
      let anchor : Fin n := ⟨0, hn.symm ▸ ht⟩
      let V (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) := test n γ (y ∘ Sum.inl)
      have hV : Measurable V := (htest n γ).comp
        (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin n ⊕ Fin 0))
      have hdeg : 2*q+n = ∑ i, f i := by
        simpa only [two_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, add_assoc] using Fintype.card_congr pick
      have hen : Even n := by
        have hsum : ∀ v : Finset (Fin (r+1)), Even (∑ l ∈ v, f l) := by
          intro v
          induction v using Finset.induction_on with
          | empty => simp
          | insert l v hl ih => rw [Finset.sum_insert hl]; exact (he l).add ih
        obtain ⟨k', hk'⟩ := hsum Finset.univ
        exact ⟨k'-q, by omega⟩
      have hcapacity (l : Fin (r+1)) :
          Nat.card {v : Fin q ⊕ Fin q // Sum.elim G.blackVertex G.whiteVertex v = l} =
            f l - (K l).card := by
        rw [← k.property.2]
        exact referenceUV_torusPlaced_capacity β k.val hb l
      have hq : (∑ l, (f l - (K l).card))/2 = q := by
        rw [← k.property.2, referenceUV_torusPlaced_sum_capacity β k.val hb]
        dsimp only [q, role]
        omega
      let E := ENNReal.ofReal (a^n) *
        (ENNReal.ofReal B ^ r * ENNReal.ofReal (Γ^(q-r))) * M
      refine (normalizedProjectedHistory_sum_le G.blackVertex G.whiteVertex _ hcapacity _ E ?_).trans_eq ?_
      · intro h
        exact H i g hz hL hp he hen G pick χ ψ (.inl anchor)
          rfl rfl h V hV (a^n) (fun y => hbound _ _ _) root U
      · dsimp only [E, F]
        rw [hq, show n = ∑ i, (K i).card from hn]
        ac_rfl
    all_goals simp
  calc
    _ ≤ ∑ K : (∀ i, Finset (Fin (f i))), M * (ENNReal.ofReal (a^(∑ i, (K i).card)) * F K) :=
      Finset.sum_le_sum fun K _ => hK K
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul' le_rfl
      simpa only [F, Nat.add_sub_cancel, mul_assoc] using
        referenceUV_torusShell_retainedSelectionReserve_sharp
          (by omega : 2 ≤ r+1) f Γ B a A (le_max_left _ _) hB.le ha hA

end TiltedIsing.Impl.Reference.Packet7R1
