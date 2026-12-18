-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryWeightedPlane
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusBudget
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusBudget
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Plane transport of the complete signed retained subset -/

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem etvDist_finsetSum_tendsto {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (U : I → ℝ → VectorMeasure X ℂ) (V : I → VectorMeasure X ℂ)
    (h : ∀ i ∈ s, Tendsto (fun L => VectorMeasure.etvDist (U i L) (V i)) atTop (𝓝 0)) :
    Tendsto (fun L => VectorMeasure.etvDist (∑ i ∈ s, U i L) (∑ i ∈ s, V i)) atTop (𝓝 0) := by
  have hSum : Tendsto (fun L => ∑ i ∈ s, VectorMeasure.etvDist (U i L) (V i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => zero_le) fun L => ?_
  rw [VectorMeasure.etvDist, ← Finset.sum_sub_distrib]
  simpa only [Measure.finsetSum_apply, VectorMeasure.etvDist] using
    VectorMeasure.variation_finsetSum_le s (fun i => U i L - V i) Set.univ

private theorem selectedOrdinaryHistory_scaled_plane
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := c/2 * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q n : ℕ} {f : Fin (r+1) → ℕ}
      (G : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
      (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ k, Fin (f k)) (χ ψ : Fin q → ℤˣ)
      (anchor : Fin n ⊕ Fin 0)
      (hb : G.blackVertex = fun i => (pick (.inl i)).1)
      (hw : G.whiteVertex = fun i => (pick (.inr (.inl i))).1)
      (h : JetKernelOneStepWickHistories G.blackVertex G.whiteVertex)
      (he : ∀ k, Even (f k)) (hn : Even n) (root : Fin (r+1))
      (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
      (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0)),
      let Ω := (Fin n ⊕ Fin 0) → ℝ × ℝ
      let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
      let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
      ∃ (ν : ℝ → VectorMeasure Ω ℂ) (νplane : VectorMeasure Ω ℂ),
        (∀ L, IsFiniteMeasure (ν L).variation) ∧ IsFiniteMeasure νplane.variation ∧
        Tendsto (fun L => VectorMeasure.etvDist (ν L) νplane) atTop (𝓝 0) ∧
        ∀ (L : ℝ) (hL : 0 < L) [hT : Fact (0 < T L)], ‖adaptedMode L (0,0)‖ ≤ c*R →
          letI : Fact (0 < R * T L) := ⟨mul_pos (by dsimp only [R]; positivity) hT.out⟩
          (∀ (F : Ω → ℂ), Measurable F → ∀ C : ℝ, (∀ y, ‖F y‖ ≤ C) →
            (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; ν L]) =
              ((T L : ℂ)^2)⁻¹ * ∫ᵛ y,
                nativeCenteredProjectedRestoredWordTest D g j L G e u h.1.val h.2.val pick χ ψ anchor F y
                  ∂[ContinuousLinearMap.mul ℝ ℂ;
                    referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (T L) (U L i))]) ∧
          (∫⁻ x, referenceUV_torusSteinerWeight (R*(T L)) κ (fun l => R • x l) ∂(ν L).variation) ≤
            (∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*(T L)) κ (fun l => R • y l) ∂(U L i).variation) *
              (ENNReal.ofReal (B/R) ^ r * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r))) := by
  obtain ⟨B, κ₀, hB, hκ, H⟩ := selectedOrdinaryProjectedHistory_weightedPlane P
  refine ⟨B, κ₀, hB, hκ, ?_⟩
  intro i g j D c R T hz κ hk hk₀ r q n f G pick χ ψ anchor hb hw h he hn root U V _ _ hU Ω e u
  obtain ⟨ν,νplane,hFinite,hPlane,hLim,hTest⟩ := H i g j hz κ hk hk₀ G e u pick χ ψ anchor
    hb hw h he hn root U V hU
  refine ⟨ν,νplane,hFinite,hPlane,hLim,?_⟩
  intro L hL hT hp
  let positiveScaledSide : Fact (0 < R * T L) := ⟨mul_pos (by dsimp only [R]; positivity) hT.out⟩
  obtain ⟨hRead,hMass⟩ := hTest L hL hp
  refine ⟨hRead,?_⟩
  have hext : ‖(monomialBasis n).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖ₑ = 1 :=
    retainedGenerator_coord_enorm n
  simpa only [hext, one_mul, ENNReal.ofReal_pow (by positivity : 0 ≤ (384/Real.pi^2)*R)]
    using hMass

private theorem assignedWickTrees_card_le_one (capacity : Fin 1 → ℕ) :
    Nat.card (JetKernelOneStepAssignedWickTrees capacity) ≤ 1 := by
  classical
  have hS : ∀ S : Finset (ForestPair (Fin 1)), S = ∅ := by
    intro S
    exact Finset.eq_empty_iff_forall_notMem.mpr fun e _ =>
      (lt_irrefl _ (Subsingleton.elim e.val.1 e.val.2 ▸ e.property))
  have hD (S : Finset (ForestPair (Fin 1))) (i : Fin 1) :
      jetKernelOneStepWickDegree S i = 0 := by
    rw [hS S]
    have hg : (forestEdgeSetGraph (fun e : ForestPair (Fin 1) => e.1.1)
        (fun e : ForestPair (Fin 1) => e.1.2) ∅) = ⊥ := by
      ext a b
      simp [forestEdgeSetGraph, forestHistoryGraph]
    simp [jetKernelOneStepWickDegree, hg]
  have : Subsingleton (JetKernelOneStepAssignedWickTrees capacity) := by
    refine ⟨fun ⟨S,a⟩ ⟨T,b⟩ => ?_⟩
    have hST : S = T := Subtype.ext ((hS S.val).trans (hS T.val).symm)
    subst T
    congr 1
    funext i
    apply Function.Embedding.ext
    intro j
    exact (Nat.not_lt_zero _ (by simpa only [hD] using j.isLt)).elim
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr this

private theorem unaryRetainedReserve (f : Fin 1 → ℕ) (Γ a A : ℝ)
    (hΓ : 1 ≤ Γ) (ha : 0 ≤ a) (hA : a + 4 * Real.sqrt Γ ≤ A) :
    (∑ K : (∀ i, Finset (Fin (f i))), ENNReal.ofReal (a^(∑ i, (K i).card)) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (K i).card)) : ℝ≥0∞) *
        ENNReal.ofReal (Γ^((∑ i, (f i - (K i).card))/2)))) ≤
          ENNReal.ofReal (A^(∑ i, f i)) := by
  classical
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  have hroot : 1 ≤ Real.sqrt Γ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hΓ
  let z := ENNReal.ofReal (Real.sqrt Γ)
  let b := ENNReal.ofReal a
  have hpoint (K : ∀ i, Finset (Fin (f i))) :
      ENNReal.ofReal (a^(∑ i, (K i).card)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (K i).card)) : ℝ≥0∞) *
          ENNReal.ofReal (Γ^((∑ i, (f i - (K i).card))/2))) ≤
        ∏ i, b^(K i).card * z^(f i - (K i).card) := by
    let m := ∑ i, (f i - (K i).card)
    have hpow : Γ^(m/2) ≤ (Real.sqrt Γ)^m := by
      calc
        _ = (Real.sqrt Γ)^(2*(m/2)) := by rw [pow_mul, Real.sq_sqrt hΓ₀]
        _ ≤ _ := pow_le_pow_right₀ hroot (show 2*(m/2) ≤ m by omega)
    have hcount : (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun i => f i - (K i).card)) : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast assignedWickTrees_card_le_one (fun i => f i - (K i).card)
    calc
      _ ≤ ENNReal.ofReal (a^(∑ i, (K i).card)) * (1 * ENNReal.ofReal ((Real.sqrt Γ)^m)) :=
        mul_le_mul' le_rfl (mul_le_mul' hcount (ENNReal.ofReal_le_ofReal hpow))
      _ = _ := by
        rw [one_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
        simp only [b, z, m, ENNReal.ofReal_pow ha, ENNReal.ofReal_pow (Real.sqrt_nonneg Γ)]
  calc
    _ ≤ ∑ K : (∀ i, Finset (Fin (f i))), ∏ i, b^(K i).card * z^(f i - (K i).card) :=
      Finset.sum_le_sum fun K _ => hpoint K
    _ = (b+z)^(∑ i, f i) := by
      rw [← Fintype.prod_sum (fun i (s : Finset (Fin (f i))) => b^s.card * z^(f i-s.card))]
      simp_rw [sum_subset_binomial, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add ha (Real.sqrt_nonneg Γ), ← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
        (by nlinarith [Real.sqrt_nonneg Γ]) _)

/-- At fixed connected order and incoming tuple, sum the signed
histories into each retained subset before passing to the plane.
The finite-period bound uses the radius of the receiving shell on
the same coefficients whose signed limits are taken in total variation. -/
theorem selectedOrdinaryWeightedSubsetPlane
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r : ℕ},
      ∀ (f : Fin (r+1) → ℕ), (∀ i, Even (f i)) →
      ∀ (β : ∀ i, Fin (f i) → Bool × Bool) (root : Fin (r+1))
        (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
        (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0)),
      let I := ∀ i, Finset (Fin (f i))
      ∃ (n : I → ℕ) (γ : ∀ K, Fin (n K) → Bool × Bool)
        (ν : ℝ → ∀ K, VectorMeasure ((Fin (n K) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (νplane : ∀ K, VectorMeasure ((Fin (n K) ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ K, n K = ∑ i, (K i).card) ∧
        (∀ K, ¬ Even (n K) → (∀ L, ν L K = 0) ∧ νplane K = 0) ∧ (∀ L K, IsFiniteMeasure (ν L K).variation) ∧
        (∀ K, IsFiniteMeasure (νplane K).variation) ∧
        (∀ K, Tendsto (fun L => VectorMeasure.etvDist (ν L K) (νplane K)) atTop (𝓝 0)) ∧
        let C (K : I) :=
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (K i).card)) : ℝ≥0∞) *
            ENNReal.ofReal B ^ r *
            ENNReal.ofReal (Γ^((∑ i, (f i - (K i).card))/2 - r))
        (∀ a A : ℝ, 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
          (∑ K, ENNReal.ofReal (a^(n K)) * C K) ≤
            ENNReal.ofReal ((if r = 0 then 1 else ((r-1).factorial : ℝ) / 4^(r+1) *
              (B/Γ)^r) * A^(∑ i, f i))) ∧
        ∀ (L : ℝ) (hL : 0 < L) [hT : Fact (0 < t*L)], ‖adaptedMode L (0,0)‖ ≤ c*R →
          let T := t*L
          letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp only [R]; positivity) hT.out⟩
          (∀ (test : (k : ℕ) → (Fin k → Bool × Bool) → (Fin k → ℝ × ℝ) → ℂ),
            (∀ k γ, Measurable (test k γ)) →
            (∀ k γ, ∃ C : ℝ, ∀ y, ‖test k γ y‖ ≤ C) →
            ∀ K, (∫ᵛ y, test (n K) (γ K) (y ∘ Sum.inl)
              ∂[ContinuousLinearMap.mul ℝ ℂ; ν L K]) =
                nativeCenteredProjectedTorusSubsetPair D g j L root β (U L) K test) ∧
          (∀ K, ENNReal.ofReal ((Real.sqrt R)^(n K)) *
            (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(ν L K).variation) ≤
              (∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U L i).variation) *
                ENNReal.ofReal ((Real.sqrt R)^(∑ i, f i) / R^(2*r)) * C K) ∧
          ∀ a A : ℝ, 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
            (∑ K, ENNReal.ofReal (a^(n K)) *
              (ENNReal.ofReal ((Real.sqrt R)^(n K)) *
                ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(ν L K).variation)) ≤
                (∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U L i).variation) *
                  ENNReal.ofReal ((Real.sqrt R)^(∑ i, f i) / R^(2*r)) *
                  ENNReal.ofReal ((if r = 0 then 1 else ((r-1).factorial : ℝ) / 4^(r+1) *
                    (B/Γ)^r) * A^(∑ i, f i)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ, H⟩ := selectedOrdinaryHistory_scaled_plane P
  let Γ : ℝ := max 1 (384 / Real.pi^2)
  refine ⟨B, Γ, κ₀, hB, le_max_left _ _, hκ, ?_⟩
  intro i g j D c t R hz κ hκ₀ hk r f he β root U V _ _ hU I
  have hR : 0 < R := by dsimp only [R]; positivity
  let scale := ENNReal.ofReal ((Real.sqrt R)^(∑ i, f i) / R^(2*r))
  let C (K : I) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (K i).card)) : ℝ≥0∞) *
      ENNReal.ofReal B ^ r *
        ENNReal.ofReal (Γ^((∑ i, (f i - (K i).card))/2 - r))
  have hSubset (K : I) :
      ∃ (n : ℕ) (γ : Fin n → Bool × Bool)
        (ν : ℝ → VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (νplane : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ),
        n = ∑ i, (K i).card ∧
        (¬ Even n → (∀ L, ν L = 0) ∧ νplane = 0) ∧
        (∀ L, IsFiniteMeasure (ν L).variation) ∧
        IsFiniteMeasure νplane.variation ∧
        Tendsto (fun L => VectorMeasure.etvDist (ν L) νplane) atTop (𝓝 0) ∧
        ∀ (L : ℝ) (hL : 0 < L) [hT : Fact (0 < t*L)], ‖adaptedMode L (0,0)‖ ≤ c*R →
          let T := t*L
          letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp only [R]; positivity) hT.out⟩
          (∀ (test : (k : ℕ) → (Fin k → Bool × Bool) → (Fin k → ℝ × ℝ) → ℂ),
            (∀ k γ, Measurable (test k γ)) →
            (∀ k γ, ∃ C : ℝ, ∀ y, ‖test k γ y‖ ≤ C) →
            (∫ᵛ y, test n γ (y ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; ν L]) =
              nativeCenteredProjectedTorusSubsetPair D g j L root β (U L) K test) ∧
          (ENNReal.ofReal ((Real.sqrt R)^n) *
            ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(ν L).variation) ≤
            (∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U L i).variation) * scale * C K := by
    let v := ∑ i, (K i).card
    by_cases hv : 0 < v
    · let k := Classical.choice (centeredProjected_placement_exists K)
      let role := referenceUV_torusPlacedRole β k.val
      by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
      · let q := firstTreeRoleCount role .fastBlack
        let n := firstTreeRoleCount role .external
        let G := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
        let pick := centeredProjectedWickSlot β k.val hb
        let χ (l : Fin q) : ℤˣ := if (β (pick (.inl l)).1 (pick (.inl l)).2).1 then 1 else -1
        let ψ (l : Fin q) : ℤˣ := if (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1 then 1 else -1
        let γ (l : Fin n) := β (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
        have hn : n = v := by
          simpa only [Fintype.card_fin] using Fintype.card_congr
            (nativeCenteredExternalLabels β k.val k.property.1)
        let anchor : Fin n := ⟨0, hn.symm ▸ hv⟩
        let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
        let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
        have hdeg : 2*q+n = ∑ i, f i := by
          simpa only [two_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
            add_assoc] using Fintype.card_congr pick
        have hen : Even n := by
          have hsum : ∀ s : Finset (Fin (r+1)), Even (∑ i ∈ s, f i) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert i s hi ih => rw [Finset.sum_insert hi]; exact (he i).add ih
          obtain ⟨l, hl⟩ := hsum Finset.univ
          exact ⟨l-q, by omega⟩
        let Hist := JetKernelOneStepWickHistories G.blackVertex G.whiteVertex
        let Ω := (Fin n ⊕ Fin 0) → ℝ × ℝ
        have hCoeff (H₀ : Hist) := H i g j hz κ hκ₀ hk G pick χ ψ (.inl anchor)
          rfl rfl H₀ he hen root U V hU
        choose Mtor Mplane hFin hPfin hlim hEv using hCoeff
        have (L : ℝ) (h : Hist) : IsFiniteMeasure (Mtor h L).variation := hFin h L
        have (h : Hist) : IsFiniteMeasure (Mplane h).variation := hPfin h
        refine ⟨n, γ, fun L => ∑ h, Mtor h L, ∑ h, Mplane h, hn,
          fun hOdd => (hOdd hen).elim,
          fun L => isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _),
          isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _),
          etvDist_finsetSum_tendsto Finset.univ Mtor Mplane (fun h _ => hlim h), ?_⟩
        intro L hL hT hp T
        let positiveScaledSide : Fact (0 < R*T) := ⟨mul_pos hR hT.out⟩
        have hHist (h : Hist) := hEv h L hL hp
        refine ⟨?_,?_⟩
        · intro test hmeas hbounded
          let F (y : Ω) := test n γ (y ∘ Sum.inl)
          have hF : Measurable F := (hmeas n γ).comp
            (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin n ⊕ Fin 0))
          obtain ⟨C₀, hC₀⟩ := hbounded n γ
          change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ h, Mtor h L]) = _
          rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun h _ =>
            Integrable.of_bound hF.aestronglyMeasurable C₀ (ae_of_all _ fun y => hC₀ (y ∘ Sum.inl)))]
          unfold nativeCenteredProjectedTorusSubsetPair
          rw [dite_eq_left hv, dite_eq_left hb]
          exact Finset.sum_congr rfl fun h _ => (hHist h).1 F hF C₀ (fun y => hC₀ (y ∘ Sum.inl))
        · let M := ∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U L i).variation
          let W (x : Ω) := referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l)
          let eMass := ENNReal.ofReal B ^ r * ENNReal.ofReal ((384/Real.pi^2)^(q-r))
          let power := ENNReal.ofReal ((Real.sqrt R)^n)
          have hBound (h : Hist) :
              power * (∫⁻ x, W x ∂(Mtor h L).variation) ≤ M * scale * eMass := by
            have hqr : r ≤ q := (wickSpanningTrees_toList_length h.1.val h.1.property) ▸
              contractionHistory_le h.2.val
            refine (mul_le_mul' le_rfl (hHist h).2).trans_eq ?_
            have hscale : (Real.sqrt R)^n * ((B/R)^r * (((384/Real.pi^2)*R)^(q-r))) =
                ((Real.sqrt R)^(∑ i, f i) / R^(2*r)) * (B^r * (384/Real.pi^2)^(q-r)) := by
              rw [← hdeg, pow_add, pow_mul, Real.sq_sqrt hR.le, div_pow, mul_pow, pow_mul]
              have hqadd : q = r + (q-r) := (Nat.add_sub_of_le hqr).symm
              rw [show R^q = R^r * R^(q-r) by conv_lhs => rw [hqadd, pow_add]]
              field_simp
              ring
            dsimp only [power, scale, eMass]
            rw [← ENNReal.ofReal_pow (div_nonneg hB.le hR.le),
              ← ENNReal.ofReal_pow hB.le]
            rw [mul_left_comm _ M, mul_assoc M]
            apply congrArg (M * ·)
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hscale]
          refine (mul_le_mul' le_rfl
            (referenceUV_weightedVariation_finsetSum_le Finset.univ (fun h => Mtor h L) W)).trans ?_
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun h _ => hBound h).trans ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
          have hcapacity (l : Fin (r+1)) :
                Nat.card {v : Fin q ⊕ Fin q // Sum.elim G.blackVertex G.whiteVertex v = l} =
                  f l - (K l).card := by
              rw [← k.property.2]
              exact referenceUV_torusPlaced_capacity β k.val hb l
          have hq : (∑ l, (f l - (K l).card))/2 = q := by
            rw [← k.property.2, referenceUV_torusPlaced_sum_capacity β k.val hb]
            dsimp only [q, role]
            omega
          have hcount := jetKernelOneStep_wick_histories_card_le G.blackVertex G.whiteVertex
          rw [funext hcapacity] at hcount
          dsimp only [C]
          rw [hq]
          calc
            _ ≤ (Nat.card (JetKernelOneStepAssignedWickTrees fun l => f l - (K l).card) : ℝ≥0∞) *
                ((M * scale) * (ENNReal.ofReal B ^ r * ENNReal.ofReal (Γ^(q-r)))) :=
              mul_le_mul' (by exact_mod_cast hcount) (mul_le_mul' le_rfl (mul_le_mul' le_rfl
                (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _))))
            _ = _ := by dsimp only [M]; ac_rfl
      · refine ⟨v, fun _ => (false, false), fun _ => 0, 0, rfl, fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => ?_, ?_, ?_, ?_⟩
        · rw [VectorMeasure.variation_zero]; infer_instance
        · rw [VectorMeasure.variation_zero]; infer_instance
        · simpa only [VectorMeasure.etvDist_self] using tendsto_const_nhds
        · intro L _ hT _ T
          refine ⟨?_,by simp⟩
          intro test _ _
          rw [VectorMeasure.integral_zero_vectorMeasure]
          unfold nativeCenteredProjectedTorusSubsetPair
          rw [dite_eq_left hv, dite_eq_right hb]
    · refine ⟨v, fun _ => (false, false), fun _ => 0, 0, rfl, fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => ?_, ?_, ?_, ?_⟩
      · rw [VectorMeasure.variation_zero]; infer_instance
      · rw [VectorMeasure.variation_zero]; infer_instance
      · simpa only [VectorMeasure.etvDist_self] using tendsto_const_nhds
      · intro L _ hT _ T
        refine ⟨?_,by simp⟩
        intro test _ _
        rw [VectorMeasure.integral_zero_vectorMeasure]
        unfold nativeCenteredProjectedTorusSubsetPair
        rw [dite_eq_right hv]
  choose n γ ν νplane hn hOdd hFinite hPlane hLim hEv using hSubset
  have hReserve (a A : ℝ) (ha : 0 ≤ a) (hreserve : a + 4*Real.sqrt Γ ≤ A) :
      (∑ K, ENNReal.ofReal (a^(n K)) * C K) ≤
        ENNReal.ofReal ((if r = 0 then 1 else ((r-1).factorial : ℝ) / 4^(r+1) *
          (B/Γ)^r) * A^(∑ i, f i)) := by
    simp_rw [hn]
    by_cases hr : r = 0
    · subst r
      simpa only [C, ite_true, Nat.add_sub_cancel, Nat.cast_zero, pow_zero, mul_one, one_mul,
        Nat.sub_zero] using unaryRetainedReserve f Γ a A (le_max_left _ _) ha hreserve
    · simpa only [C, ite_eq_right hr, Nat.add_sub_cancel, show r+1-2 = r-1 by omega, mul_assoc] using
        referenceUV_torusShell_retainedSelectionReserve_sharp
          (by omega : 2 ≤ r+1) f Γ B a A (le_max_left _ _) hB.le ha hreserve
  refine ⟨n, γ, fun L K => ν K L, νplane, hn, hOdd,
    fun L K => hFinite K L, hPlane, hLim, hReserve, ?_⟩
  intro L hpos hT hp T
  let positiveScaledSide : Fact (0 < R*T) := ⟨mul_pos hR hT.out⟩
  refine ⟨fun test hmeas hbounded K => (hEv K L hpos hp).1 test hmeas hbounded,
    fun K => (hEv K L hpos hp).2, ?_⟩
  intro a A ha hreserve
  let M := (∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U L i).variation) * scale
  calc
    _ ≤ ∑ K, ENNReal.ofReal (a^(n K)) * (M * C K) :=
      Finset.sum_le_sum fun K _ => mul_le_mul' le_rfl ((hEv K L hpos hp).2)
    _ = M * ∑ K, ENNReal.ofReal (a^(n K)) * C K := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (hReserve a A ha hreserve)

/-- Shell zero of the weighted ordinary subset estimate. -/
theorem selectedOrdinaryFirstShell_weightedSubsetPlane
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      ‖nativeStepRatio D g 0‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r : ℕ},
      ∀ (f : Fin (r+1) → ℕ), (∀ i, Even (f i)) →
      ∀ (β : ∀ i, Fin (f i) → Bool × Bool) (root : Fin (r+1))
        (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
        (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0)),
      let I := ∀ i, Finset (Fin (f i))
      ∃ (n : I → ℕ) (γ : ∀ K, Fin (n K) → Bool × Bool)
        (ν : ℝ → ∀ K, VectorMeasure ((Fin (n K) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (νplane : ∀ K, VectorMeasure ((Fin (n K) ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ K, n K = ∑ i, (K i).card) ∧ (∀ L K, IsFiniteMeasure (ν L K).variation) ∧
        (∀ K, IsFiniteMeasure (νplane K).variation) ∧
        (∀ K, Tendsto (fun L => VectorMeasure.etvDist (ν L K) (νplane K)) atTop (𝓝 0)) ∧
        ∀ (L : ℝ) (hL : 0 < L) [Fact (0 < t*L)], ‖adaptedMode L (0,0)‖ ≤ c →
          let T := t*L
          (∀ (test : (k : ℕ) → (Fin k → Bool × Bool) → (Fin k → ℝ × ℝ) → ℂ),
            (∀ k γ, Measurable (test k γ)) →
            (∀ k γ, ∃ C : ℝ, ∀ y, ‖test k γ y‖ ≤ C) →
            ∀ K, (∫ᵛ y, test (n K) (γ K) (y ∘ Sum.inl)
              ∂[ContinuousLinearMap.mul ℝ ℂ; ν L K]) =
                nativeCenteredProjectedTorusSubsetPair D g 0 L root β (U L) K test) ∧
          ∀ a A : ℝ, 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
            (∑ K, ENNReal.ofReal (a^(n K)) *
              ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(ν L K).variation) ≤
                (∏ i, ∫⁻ y, referenceUV_torusSteinerWeight T κ y ∂(U L i).variation) *
                  ENNReal.ofReal ((if r = 0 then 1 else ((r-1).factorial : ℝ) / 4^(r+1) *
                    (B/Γ)^r) * A^(∑ i, f i)) := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ, H⟩ := selectedOrdinaryWeightedSubsetPlane P
  refine ⟨B, Γ, κ₀, hB, hΓ, hκ, ?_⟩
  intro i g D c t hz κ hκ hk r f hf β root U V _ _ hUV I
  obtain ⟨n, γ, ν, νplane, hn, _, hFinite, hPlane, hLim, _, hTest⟩ :=
    H i g 0 hz κ hκ hk f hf β root U V hUV
  refine ⟨n, γ, ν, νplane, hn, hFinite, hPlane, hLim, ?_⟩
  intro L hL hT hp
  obtain ⟨hRead, _, hSum⟩ := hTest L hL (show ‖adaptedMode L (0,0)‖ ≤ c * ((2 : ℝ)^0)⁻¹ by simpa using hp)
  refine ⟨?_, ?_⟩
  · exact hRead
  · simpa only [pow_zero, inv_one, one_mul, mul_one, one_smul, Real.sqrt_one, one_pow, div_one,
      ENNReal.ofReal_one] using hSum

end TiltedIsing.Impl.Reference.Packet7R1
