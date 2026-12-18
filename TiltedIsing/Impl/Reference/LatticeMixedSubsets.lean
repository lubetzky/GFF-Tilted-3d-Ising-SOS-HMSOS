-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeMixedCountedPlacement
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusBudget
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import Mathlib.Tactic

/-! # Weighted signed retained subsets with periodic source slots -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann

/-- The finite positive-degree retained test for one subset. The
exterior coordinate supplies a fixed ordered unit word. All dependence
on the retained positions, exterior label lists and colors is in the
relative test. -/
@[expose] noncomputable def nativeMixedLabelledTorusSubsetPair
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (root : Fin (r+1))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (K : ∀ i, Finset (Fin (f i)))
    (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → List (Fin 2)) → ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ) : ℂ := by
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
      let χ (l : Fin q) := (β (pick (.inl l)).1 (pick (.inl l)).2).1
      let ψ (l : Fin q) := (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1
      let γ (l : Fin n) := β (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
      let d (l : Fin n) := dirs (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
      let hn : n = t := by
        simpa only [Fintype.card_fin] using Fintype.card_congr
          (nativeCenteredExternalLabels β k.val k.property.1)
      let a : Fin n := ⟨0, hn.symm ▸ ht⟩
      let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
      let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
      let T := packet7InitialRadius D / 2 * L
      let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ((T : ℂ)^2)⁻¹ * ∫ᵛ y, nativeMixedLabelledRestoredWordTest D g j L A e u
          H.1.val H.2.val pick χ ψ dirs keepSource (.inl a) (test n γ d) y
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
    else 0
  else 0

/-- A single retained subset has a signed coefficient map with its
assignment count and derivative weights. This includes one-input shell
contractions, for which the spanning tree has no edges. -/
theorem selectedMixedLabelledSubset_coefficient
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let T (L : ℝ) := packet7InitialRadius D/2*L
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ},
      ∀ (f src : Fin (r+1) → ℕ), (∀ i, Even (f i)) →
      ∀ (β : ∀ i, Fin (f i) → Bool × Bool)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
      ∀ (root : Fin (r+1)) (keepSource : Fin m → Σ i, Fin (src i)),
      let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
      let KSet := ∀ i, Finset (Fin (f i))
      let Win (i : Fin (r+1)) (U : VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂U.variation
      let Power := ENNReal.ofReal
        (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2)
      let degree (K : KSet) := ∑ i, (K i).card
      let Tree (K : KSet) := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i-(K i).card)) : ℝ≥0∞)
      let Cost (K : KSet) (a : ℝ) := ENNReal.ofReal (a^(degree K)) *
        (Tree K * (ENNReal.ofReal B)^r * ENNReal.ofReal (Γ^((∑ i, (f i-(K i).card))/2-r)))
      let Mass {n : ℕ} (d : Fin n → List (Fin 2)) (a : ℝ)
          (ν : VectorMeasure ((Fin n ⊕ Fin m) → ℝ × ℝ) ℂ) :=
        ENNReal.ofReal ((a*Real.sqrt R)^n * R^(ordinaryJetOrder d)) *
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂ν.variation
      let Test := (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → List (Fin 2)) → ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ
      let Diff (U V : Inputs) := ∑ i, ∏ k, Win k (if k = i then U k - V k else if k < i then U k else V k)
      ∀ (K : KSet),
      ∃ (n : ℕ) (γ : Fin n → Bool × Bool) (d : Fin n → List (Fin 2))
        (C : Inputs → VectorMeasure ((Fin n ⊕ Fin m) → ℝ × ℝ) ℂ),
        n = degree K ∧ (∀ l, (d l).length ≤ 2) ∧
        (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
          IsFiniteMeasure (C U).variation ∧
          (¬ (0 < n ∧ Even n) → C U = 0) ∧
          (∀ (test : Test), (∀ n γ d, Measurable (test n γ d)) →
            (∀ n γ d, ∃ K : ℝ, ∀ y, ‖test n γ d y‖ ≤ K) →
            (∫ᵛ y, test n γ d y ∂[ContinuousLinearMap.mul ℝ ℂ; C U]) =
              nativeMixedLabelledTorusSubsetPair D g j L root β dirs keepSource U K test) ∧
          ∀ a, 0 ≤ a → Mass d a (C U) ≤ (∏ i, Win i (U i)) * (Power * Cost K a)) ∧
        ∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation]
          [∀ i, IsFiniteMeasure (V i).variation] (a : ℝ), 0 ≤ a →
          Mass d a (C U - C V) ≤ Diff U V * (Power * Cost K a) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := selectedMixedLabelledPlacement_countedCoefficient P
  let Γ := max 1 (16 * (384 / Real.pi^2 : ℝ))
  refine ⟨16*B, Γ, κ₀, by positivity, le_max_left _ _, hκ₀, ?_⟩
  intro i g j D T R hz L hL _ _ κ hκ hκcap r m f src hf β dirs hd root keepSource Inputs KSet Win Power degree Tree Cost Mass Test Diff K
  by_cases hpos : 0 < degree K
  · let k := Classical.choice (centeredProjected_placement_exists K)
    let role := referenceUV_torusPlacedRole β k.val
    by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    · let q := firstTreeRoleCount role .fastBlack
      let n := firstTreeRoleCount role .external
      let G := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
      let pick := centeredProjectedWickSlot β k.val hb
      let χ (l : Fin q) := (β (pick (.inl l)).1 (pick (.inl l)).2).1
      let ψ (l : Fin q) := (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1
      let γ (l : Fin n) := β (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
      let d (l : Fin n) := dirs (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
      have hn : n = degree K := by
        simpa only [Fintype.card_fin] using Fintype.card_congr
          (nativeCenteredExternalLabels β k.val k.property.1)
      let anchor : Fin n := ⟨0, hn.symm ▸ hpos⟩
      let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
      let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
      have hdeg : 2*q+n = ∑ i, f i := by
        simpa only [two_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
          add_assoc] using Fintype.card_congr pick
      have hEven : Even n := by
        have hsum : ∀ I : Finset (Fin (r+1)), Even (∑ i ∈ I, f i) := by
          intro I
          induction I using Finset.induction_on with
          | empty => simp
          | insert i I hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih
        obtain ⟨l, hl⟩ := hsum Finset.univ
        exact ⟨l-q, by omega⟩
      obtain ⟨C, hC, hDiff⟩ := H i g j hz hL κ hκ hκcap
        G e u pick χ ψ keepSource (.inl anchor) dirs hd rfl rfl hf hEven root
      have hcapacity (l : Fin (r+1)) :
          Nat.card {v : Fin q ⊕ Fin q // Sum.elim G.blackVertex G.whiteVertex v = l} =
            f l-(K l).card := by
        rw [← k.property.2]
        exact referenceUV_torusPlaced_capacity β k.val hb l
      have hq : (∑ l, (f l-(K l).card))/2 = q := by
        rw [← k.property.2, referenceUV_torusPlaced_sum_capacity β k.val hb]
        dsimp only [q, role]
        omega
      let Hist := JetKernelOneStepWickHistories G.blackVertex G.whiteVertex
      have hCount : (Fintype.card Hist : ℝ≥0∞) ≤ Tree K := by
        have hc := jetKernelOneStep_wick_histories_card_le G.blackVertex G.whiteVertex
        rw [funext hcapacity] at hc
        unfold Tree
        rw [← Nat.card_eq_fintype_card]
        exact_mod_cast hc
      have hNorm := retainedGenerator_coord_enorm n
      have hBudget (a : ℝ) (ha : 0 ≤ a) :
          ((Fintype.card Hist : ℝ≥0∞) * ‖(monomialBasis n).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖ₑ *
            ENNReal.ofReal ((a^n * (16*B)^r * (16*(384 / Real.pi^2 : ℝ))^(q-r)) *
              (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2))) ≤
            Power * Cost K a := by
        simp only [u, e, hNorm, mul_one]
        rw [ENNReal.ofReal_mul (by positivity)]
        have hΓ : a^n * (16*B)^r * (16*(384 / Real.pi^2 : ℝ))^(q-r) ≤
            a^n * (16*B)^r * Γ^(q-r) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity)
        refine (mul_le_mul' hCount (mul_le_mul' (ENNReal.ofReal_le_ofReal hΓ) le_rfl)).trans_eq ?_
        dsimp only [Cost, Power]
        rw [hq, ← hn, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity : 0 ≤ 16*B)]
        ac_rfl
      refine ⟨n, γ, d, C, hn, (fun l => hd _ _), ?_, ?_⟩
      · intro U _
        refine ⟨(hC U).1, (fun h => (h ⟨hn.symm ▸ hpos, hEven⟩).elim), ?_, ?_⟩
        · intro test ht hbounded
          let F (y : (Fin n ⊕ Fin m) → ℝ × ℝ) := test n γ d y
          have hF : Measurable F := ht n γ d
          obtain ⟨K₀, hK₀⟩ := hbounded n γ d
          unfold nativeMixedLabelledTorusSubsetPair
          rw [dite_eq_left (show 0 < ∑ i, (K i).card from hpos), dite_eq_left hb]
          exact (hC U).2.2 F hF K₀ hK₀
        · intro a ha
          exact ((hC U).2.1 a ha).trans (mul_le_mul' le_rfl (hBudget a ha))
      · intro U V _ _ a ha
        exact (hDiff U V a ha).trans (mul_le_mul' le_rfl (hBudget a ha))
    · refine ⟨degree K, (fun _ => (false,false)), (fun _ => []), (fun _ => 0), rfl, (by simp), ?_, ?_⟩
      · intro U _
        refine ⟨by rw [VectorMeasure.variation_zero]; infer_instance, fun _ => rfl, ?_, by simp [Mass]⟩
        intro test _ _
        rw [VectorMeasure.integral_zero_vectorMeasure]
        unfold nativeMixedLabelledTorusSubsetPair
        rw [dite_eq_left (show 0 < ∑ i, (K i).card from hpos), dite_eq_right hb]
      · simp [Mass]
  · refine ⟨degree K, (fun _ => (false,false)), (fun _ => []), (fun _ => 0), rfl, (by simp), ?_, ?_⟩
    · intro U _
      refine ⟨by rw [VectorMeasure.variation_zero]; infer_instance, fun _ => rfl, ?_, by simp [Mass]⟩
      intro test _ _
      rw [VectorMeasure.integral_zero_vectorMeasure]
      unfold nativeMixedLabelledTorusSubsetPair
      rw [dite_eq_right (show ¬ 0 < ∑ i, (K i).card from hpos)]
    · simp [Mass]

/-- The signed positive-degree retained subset maps satisfy the branching
reserve with labels intact. Spatial mass uses the incoming radius even
after the retained engineering factors have been inserted. -/
theorem selectedMixedLabelledCountedSubsets
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let T (L : ℝ) := packet7InitialRadius D/2*L
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ}, 0 < r →
      ∀ (f src : Fin (r+1) → ℕ), (∀ i, Even (f i)) →
      ∀ (β : ∀ i, Fin (f i) → Bool × Bool)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
      ∀ (root : Fin (r+1)) (keepSource : Fin m → Σ i, Fin (src i)),
      let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
      let KSet := ∀ i, Finset (Fin (f i))
      let Win (i : Fin (r+1)) (U : VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂U.variation
      let Power := ENNReal.ofReal
        (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2)
      let Budget (A : ℝ) := Power * ENNReal.ofReal
        (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ i, f i))
      ∃ (n : KSet → ℕ) (γ : ∀ K, Fin (n K) → Bool × Bool)
        (d : ∀ K, Fin (n K) → List (Fin 2))
        (C : ∀ K, Inputs → VectorMeasure ((Fin (n K) ⊕ Fin m) → ℝ × ℝ) ℂ),
        (∀ K, n K = ∑ i, (K i).card) ∧
        (∀ K l, (d K l).length ≤ 2) ∧
        (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
          (∀ K, IsFiniteMeasure (C K U).variation) ∧
          (∀ K, ¬ (0 < n K ∧ Even (n K)) → C K U = 0) ∧
          (∀ (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → List (Fin 2)) →
              ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ),
            (∀ n γ d, Measurable (test n γ d)) →
            (∀ n γ d, ∃ K : ℝ, ∀ y, ‖test n γ d y‖ ≤ K) →
            ∀ K, (∫ᵛ y, test (n K) (γ K) (d K) y
              ∂[ContinuousLinearMap.mul ℝ ℂ; C K U]) =
              nativeMixedLabelledTorusSubsetPair D g j L root β dirs keepSource U K test) ∧
          ∀ a A : ℝ, 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
            (∑ K, ENNReal.ofReal ((a*Real.sqrt R)^(n K) * R^(ordinaryJetOrder (d K))) *
              (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂(C K U).variation)) ≤
              (∏ i, Win i (U i)) * Budget A) ∧
        ∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation]
          [∀ i, IsFiniteMeasure (V i).variation] (a A : ℝ), 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
          (∑ K, ENNReal.ofReal ((a*Real.sqrt R)^(n K) * R^(ordinaryJetOrder (d K))) *
            (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l)
              ∂(C K U - C K V).variation)) ≤
            (∑ i, ∏ k, Win k (if k = i then U k - V k else if k < i then U k else V k)) * Budget A := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, H⟩ := selectedMixedLabelledSubset_coefficient P
  refine ⟨B, Γ, κ₀, hB, hΓ, hκ₀, ?_⟩
  intro i g j D T R hz L hL _ _ κ hκ hκcap r m hr f src hf β dirs hd root keepSource Inputs KSet Win Power Budget
  let degree (K : KSet) := ∑ i, (K i).card
  let Tree (K : KSet) := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i-(K i).card)) : ℝ≥0∞)
  let Cost (K : KSet) (a : ℝ) := ENNReal.ofReal (a^(degree K)) *
    (Tree K * (ENNReal.ofReal B)^r * ENNReal.ofReal (Γ^((∑ i, (f i-(K i).card))/2-r)))
  let Mass {n : ℕ} (d : Fin n → List (Fin 2)) (a : ℝ)
      (ν : VectorMeasure ((Fin n ⊕ Fin m) → ℝ × ℝ) ℂ) :=
    ENNReal.ofReal ((a*Real.sqrt R)^n * R^(ordinaryJetOrder d)) *
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂ν.variation
  let Diff (U V : Inputs) := ∑ i, ∏ k, Win k (if k = i then U k - V k else if k < i then U k else V k)
  choose n γ d C hn hdOut hC hDiff using H i g j hz hL κ hκ hκcap f src hf β dirs hd root keepSource
  have hReserve (a A : ℝ) (ha : 0 ≤ a) (hA : a + 4 * Real.sqrt Γ ≤ A) :
      (∑ K, Cost K a) ≤ ENNReal.ofReal
        (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ i, f i)) := by
    simpa only [Cost, Tree, degree, Nat.add_sub_cancel, show r+1-2 = r-1 by omega, mul_assoc]
      using referenceUV_torusShell_retainedSelectionReserve_sharp (by omega : 2 ≤ r+1) f Γ B
        a A hΓ hB.le ha hA
  have hSum (U : KSet → ℝ≥0∞) (M : ℝ≥0∞) (a A : ℝ) (ha : 0 ≤ a)
      (hA : a + 4 * Real.sqrt Γ ≤ A) (h : ∀ K, U K ≤ M * (Power * Cost K a)) :
      ∑ K, U K ≤ M * Budget A := by
    refine (Finset.sum_le_sum fun K _ => h K).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hReserve a A ha hA))
  refine ⟨n, γ, d, C, hn, hdOut, ?_, ?_⟩
  · intro U _
    exact ⟨fun K => (hC K U).1, fun K => (hC K U).2.1,
      fun test ht hbound K => (hC K U).2.2.1 test ht hbound,
      fun a A ha hA => hSum (fun K => Mass (d K) a (C K U)) _ a A ha hA
        (fun K => (hC K U).2.2.2 a ha)⟩
  · intro U V _ _ a A ha hA
    exact hSum (fun K => Mass (d K) a (C K U-C K V)) _ a A ha hA (fun K => hDiff K U V a ha)

end TiltedIsing.Impl.Reference.Packet7R1
