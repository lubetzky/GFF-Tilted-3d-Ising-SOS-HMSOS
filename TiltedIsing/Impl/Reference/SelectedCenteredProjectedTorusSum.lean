-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusTail
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusLimit
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroArityLimit
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.ContinuumNativeBilinear
import Mathlib.Tactic

/-! # Summing the finite-period signed tests of the centered insertion -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem projectedTorus_retainedDegree_even {r q n : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i)) :
    Even n := by
  have hdeg : 2*q+n = ∑ i, f i := by
    simpa only [two_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, add_assoc]
      using Fintype.card_congr pick
  have hsum : ∀ v : Finset (Fin (r+1)), Even (∑ l ∈ v, f l) := by
    intro v
    induction v using Finset.induction_on with
    | empty => simp
    | insert l v hl ih => rw [Finset.sum_insert hl]; exact (hf l).add ih
  obtain ⟨k, hk⟩ := hsum Finset.univ
  exact ⟨k-q, by omega⟩

private theorem nativeCenteredProjectedTorusSubsetPair_tendsto_of_variation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (root : Fin (r+1))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0))
    (K : ∀ i, Finset (Fin (f i))) (a : ℝ) (ha : 0 ≤ a)
    (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) → ℂ)
    (hTest : ∀ n γ, Measurable (test n γ)) (hBound : ∀ n γ y, ‖test n γ y‖ ≤ a^n) :
    let D := packet7C3SelectedChart P i
    ‖nativeStepRatio D g 0‖ ≤ 1/2 →
    ∃ v, Tendsto (fun L : ℝ =>
      if hL : 0 < packet7InitialRadius D/2*L then
        letI : Fact (0 < packet7InitialRadius D/2*L) := ⟨hL⟩
        nativeCenteredProjectedTorusSubsetPair D g 0 L root β (U L) K test
      else 0) atTop (𝓝 v) := by
  classical
  intro D hz
  let t := ∑ i, (K i).card
  let k := Classical.choice (centeredProjected_placement_exists K)
  let role := referenceUV_torusPlacedRole β k.val
  let width := packet7InitialRadius D/2
  have hwidth : 0 < width := half_pos (packet7Radius_pos D)
  have hpos : ∀ᶠ L : ℝ in atTop, 0 < width*L :=
    (eventually_gt_atTop (0 : ℝ)).mono fun L hL => mul_pos hwidth hL
  by_cases ht : 0 < (∑ i, (K i).card)
  · by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    <;> dsimp only [role, k] at hb
    · let q := firstTreeRoleCount role .fastBlack
      let n := firstTreeRoleCount role .external
      let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
      let pick := centeredProjectedWickSlot β k.val hb
      let χ (l : Fin q) : ℤˣ := if (β (pick (.inl l)).1 (pick (.inl l)).2).1 then 1 else -1
      let ψ (l : Fin q) : ℤˣ := if (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1 then 1 else -1
      let γ (l : Fin n) := β (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
      have hn : n = t := by
        simpa only [Fintype.card_fin] using Fintype.card_congr (nativeCenteredExternalLabels β k.val k.property.1)
      let anchor : Fin n := ⟨0, hn.symm ▸ ht⟩
      let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
      let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
      let F (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) := test n γ (y ∘ Sum.inl)
      have hF : Measurable F := (hTest n γ).comp
        (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin n ⊕ Fin 0))
      let J := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
      let read (H : J) (L : ℝ) :=
        if hL : 0 < width*L then
          letI : Fact (0 < width*L) := ⟨hL⟩
          (((width*L : ℝ) : ℂ)^2)⁻¹ * ∫ᵛ y,
            nativeCenteredProjectedRestoredWordTest D g 0 L A e u H.1.val H.2.val pick χ ψ (.inl anchor) F y
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (width*L) (U L i))]
        else 0
      have hRead (H : J) : ∃ v, Tendsto (read H) atTop (𝓝 v) := by
        have h := tendsto_nativeCenteredProjectedRestoredWordTest_pair P i g 0 hf
          (projectedTorus_retainedDegree_even hf pick) A e u pick χ ψ rfl rfl H root (.inl anchor)
          F hF (a^n) (pow_nonneg ha _) (fun y => hBound n γ _) U V hU
        unfold nativeCenteredProjectedRestoredPairLimit at h
        have hh := h hz
        refine ⟨_, hh.congr' ?_⟩
        filter_upwards [hpos] with L hL
        rfl
      choose v hv using hRead
      refine ⟨∑ h, v h, (tendsto_finsetSum _ fun h _ => hv h).congr' ?_⟩
      filter_upwards [hpos] with L hL
      letI : Fact (0 < width*L) := ⟨hL⟩
      rw [dite_eq_left (show 0 < packet7InitialRadius D/2*L from hL)]
      unfold nativeCenteredProjectedTorusSubsetPair
      simp only [read, dite_eq_left hL, dite_eq_left ht, dite_eq_left hb]
      rfl
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hpos] with L hL
      rw [dite_eq_left (show 0 < packet7InitialRadius D/2*L from hL)]
      simp only [nativeCenteredProjectedTorusSubsetPair, dite_eq_left ht, dite_eq_right hb]
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hpos] with L hL
    rw [dite_eq_left (show 0 < packet7InitialRadius D/2*L from hL)]
    simp only [nativeCenteredProjectedTorusSubsetPair, dite_eq_right ht]

private theorem projectedTorus_lowestMode_tendsto :
    Tendsto (fun L : ℝ => adaptedMode L (0,0)) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℝ => Real.pi / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  change Tendsto (fun L : ℝ => adaptedMode L (0,0)) atTop (𝓝 ((0 : ℝ), (0 : ℝ)))
  simpa only [adaptedMode_zero_pair] using h.prodMk_nhds h

private theorem nativeCenteredProjectedTorusTupleTerm_tendsto_of_variation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (U : ℝ → ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L l, IsFiniteMeasure (U L l).variation] [∀ l, IsFiniteMeasure (V l).variation]
    (hU : ∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0))
    (a : ℝ) (ha : 0 ≤ a)
    (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) → ℂ)
    (hTest : ∀ n γ, Measurable (test n γ)) (hBound : ∀ n γ y, ‖test n γ y‖ ≤ a^n)
    {r : ℕ} (p : Fin r → NativeCenteredZeroIndex) :
    let D := packet7C3SelectedChart P i
    ‖nativeStepRatio D g 0‖ ≤ 1/2 →
    ∃ v, Tendsto (fun L : ℝ =>
      if hL : 0 < packet7InitialRadius D/2*L then
        letI : Fact (0 < packet7InitialRadius D/2*L) := ⟨hL⟩
        ∑ K, nativeCenteredProjectedTorusTupleTerm D g w L x (U L) test p K
      else 0) atTop (𝓝 v) := by
  classical
  intro D hz
  let t := packet7InitialRadius D/2
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  let y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ := Sum.elim
    (fun l => if l = 0 then t • x.1 else t • x.2) Fin.elim0
  let f : Fin (r+1) → ℕ := Fin.cons 2 (nativeCenteredZeroDegree ∘ p)
  let β : ∀ i, Fin (f i) → Bool × Bool :=
    Fin.cons (fun l : Fin 2 => (decide (w = 1), l = 1)) (fun l => nativeCenteredZeroColors (p l))
  let R (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (L : ℝ) :
      ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    Fin.cons (VectorMeasure.dirac v 1) (fun l => U L (p l))
  let S (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    Fin.cons (VectorMeasure.dirac v 1) (fun l => V (p l))
  letI finiteR (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (L : ℝ) (i : Fin (r+1)) :
      IsFiniteMeasure (R v L i).variation := by
    refine Fin.cases (motive := fun i => IsFiniteMeasure (R v L i).variation) ?_ (fun k => ?_) i
    · change IsFiniteMeasure (VectorMeasure.dirac v (1 : ℂ)).variation
      infer_instance
    · change IsFiniteMeasure (U L (p k)).variation
      infer_instance
  letI finiteS (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (i : Fin (r+1)) :
      IsFiniteMeasure (S v i).variation := by
    refine Fin.cases (motive := fun i => IsFiniteMeasure (S v i).variation) ?_ (fun k => ?_) i
    · change IsFiniteMeasure (VectorMeasure.dirac v (1 : ℂ)).variation
      infer_instance
    · change IsFiniteMeasure (V (p k)).variation
      infer_instance
  have hR (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (k : Fin (r+1)) :
      Tendsto (fun L => VectorMeasure.etvDist (R v L k) (S v k)) atTop (𝓝 0) := by
    refine Fin.cases ?_ (fun l => ?_) k
    · change Tendsto (fun _ : ℝ =>
        VectorMeasure.etvDist (VectorMeasure.dirac v (1 : ℂ)) (VectorMeasure.dirac v 1)) atTop (𝓝 0)
      simp
    · exact hU (p l)
  have hEven (j : Fin (r+1)) : Even (f j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact even_two
    · change Even (nativeCenteredZeroDegree (p k))
      rcases p k with v | v
      · exact v.1.property.2
      · exact even_two
  let K := (∀ i, Finset (Fin (f i)))
  let pair (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (k : K) (L : ℝ) :=
    if hL : 0 < t*L then
      letI : Fact (0 < t*L) := ⟨hL⟩
      nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β (R v L) k test
    else 0
  have hp (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (k : K) : ∃ v',
      Tendsto (pair v k) atTop (𝓝 v') :=
    nativeCenteredProjectedTorusSubsetPair_tendsto_of_variation P i g hEven 0 β
      (R v) (S v) (hR v) k a ha test hTest hBound hz
  let τ (L : ℝ) := sourceBilinearPhase (adaptedMode L (0,0)) (adaptedMode L (0,0)) x
  have hτ : Tendsto τ atTop (𝓝 1) :=
    by
      have h : Continuous (fun p : ℝ × ℝ => sourceBilinearPhase p p x) := by
        unfold sourceBilinearPhase momentumPairing
        fun_prop
      have hzero : sourceBilinearPhase (0 : ℝ × ℝ) 0 x = 1 := by
        simp [sourceBilinearPhase, momentumPairing]
      rw [← hzero]
      exact h.continuousAt.tendsto.comp projectedTorus_lowestMode_tendsto
  choose v hv using hp y
  choose u hu using hp 0
  have hs : Tendsto (fun L => ∑ k : K, (pair y k L - τ L * pair 0 k L)) atTop
      (𝓝 (∑ k : K, (v k-u k))) := by
    apply tendsto_finsetSum
    intro k _
    simpa only [one_mul] using (hv k).sub (hτ.mul (hu k))
  refine ⟨_, hs.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hLT : 0 < t*L := mul_pos ht hL
  change _ = (if hL : 0 < t*L then
    letI : Fact (0 < t*L) := ⟨hL⟩
    ∑ k : K, nativeCenteredProjectedTorusTupleTerm D g w L x (U L) test p k else 0)
  simp only [pair, dite_eq_left hLT, nativeCenteredProjectedTorusTupleTerm]
  rfl

/-- The positive ordinary arities of the normalized centered
shell-zero test admit a signed infinite-period limit. The finite sums
use the coefficients of the selected ordinary input and the exact
contact phase on the same period. -/
theorem selectedCenteredZero_projectedTorusPair_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let Q := packet7C3Parameters D
      let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (_hU : ∀ L l, IsFiniteMeasure (U L l).variation),
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let B l := nativeCenteredPairedWord c L T A (nativeCenteredZeroColors l) (U L l)
          (∀ u, Summable (fun l => ‖(TwoBlock.basis _).coord u (B l)‖)) ∧
          (∀ u, HasSum (fun l => (TwoBlock.basis _).coord u (B l))
            ((TwoBlock.basis _).coord u (nativeCenteredPositionInput D g L 0)))) ∧
        ∀ (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ))
          (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) → ℂ),
          (∀ n γ, Measurable (test n γ)) → (∀ n γ y, ‖test n γ y‖ ≤ a^n) →
          ∃ v, Tendsto (fun L : ℝ =>
            if hL : 0 < t*L then
              letI : Fact (0 < t*L) := ⟨hL⟩
              letI : ∀ l, IsFiniteMeasure (U L l).variation := _hU L
              let scale : ℂ := -((t : ℂ)*A)^2
              scale * (∑' n : ℕ, ((n+1).factorial : ℂ)⁻¹ *
                ∑' p : Fin (n+1) → NativeCenteredZeroIndex,
                  ∑ K, nativeCenteredProjectedTorusTupleTerm D g w L x (U L) test p K)
            else 0) atTop (𝓝 v) := by
  classical
  obtain ⟨du,C,hdu,hC,h⟩ := selectedCenteredZero_projectedTorusTail P a ha
  obtain ⟨dz,Cz,hdz,hCz,hz⟩ := selectedNativeUV_kinetic_le P
  refine ⟨min du dz, lt_min hdu hdz, ?_⟩
  intro i g hg D c t Q A
  obtain ⟨U,V,M,hU,hV,hlim,hActual,hM,hFinite⟩ := h i g (hg.trans_le (min_le_left _ _))
  letI : ∀ L l, IsFiniteMeasure (U L l).variation := hU
  letI : ∀ l, IsFiniteMeasure (V l).variation := hV
  refine ⟨U,hU,hActual,?_⟩
  intro w x test hTest hBound
  have hRatio := (hz i g (hg.trans_le (min_le_right _ _))).2.1
  let J (n : ℕ) := Fin (n+1) → NativeCenteredZeroIndex
  let F (L : ℝ) (n : ℕ) (p : J n) :=
    if hL : 0 < t*L then
      letI : Fact (0 < t*L) := ⟨hL⟩
      ∑ K, nativeCenteredProjectedTorusTupleTerm D g w L x (U L) test p K
    else 0
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hp : ∀ᶠ L : ℝ in atTop, ‖adaptedMode L (0,0)‖ ≤ c :=
    projectedTorus_lowestMode_tendsto.norm.eventually_le_const (by rw [norm_zero]; exact packet7Radius_pos D)
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ t*L := by
    filter_upwards [eventually_ge_atTop (1/t)] with L hL
    simpa only [mul_comm] using (div_le_iff₀ ht).mp hL
  let coef (n : ℕ) := ((n+1).factorial : ℂ)⁻¹
  have hcoef (n : ℕ) : ‖coef n‖ₑ = ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
  have hBound' : ∀ᶠ L : ℝ in atTop, ∀ n p, ‖coef n * F L n p‖ₑ ≤ M n p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hSide, hp] with L hL hSide hp n p
    have hLt : 0 < t*L := mul_pos ht hL
    letI : Fact (0 < t*L) := ⟨hLt⟩
    simp only [F, dite_eq_left hLt, enorm_mul, hcoef]
    refine (mul_le_mul' le_rfl (enorm_sum_le _ _)).trans ?_
    exact hFinite L hL hSide hp w x test hTest hBound n p
  have hEach (n : ℕ) (p : J n) :
      ∃ v, Tendsto (fun L => coef n * F L n p) atTop (𝓝 v) := by
    obtain ⟨v,hv⟩ := nativeCenteredProjectedTorusTupleTerm_tendsto_of_variation P i g w x U V hlim
      a (zero_le_one.trans ha) test hTest hBound p hRatio
    exact ⟨_, hv.const_mul _⟩
  let S (L : ℝ) (n : ℕ) := ∑' p : J n, coef n * F L n p
  let N n := ENNReal.ofReal (C*‖g‖) * (2 : ℝ≥0∞)⁻¹ ^ n
  have hNn (n : ℕ) : N n ≠ ⊤ := by
    dsimp only [N]
    finiteness
  have hS (n : ℕ) : ∃ v, Tendsto (fun L => S L n) atTop (𝓝 v) :=
    tendsto_tsum_of_enorm_bound (fun L p => coef n * F L n p) (M n)
      (ne_top_of_le_ne_top (hNn n) (hM n))
      (hBound'.mono fun L H p => H n p) (hEach n)
  have hN : (∑' n, N n) ≠ ⊤ := by
    dsimp only [N]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    finiteness
  have hSN : ∀ᶠ L in atTop, ∀ n, ‖S L n‖ₑ ≤ N n :=
    hBound'.mono fun L H n =>
      (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum (H n))).trans (hM n)
  obtain ⟨v,hv⟩ := tendsto_tsum_of_enorm_bound S N hN hSN hS
  refine ⟨-((t : ℂ)*A)^2 * v, (hv.const_mul _).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hLt : 0 < t*L := mul_pos ht hL
  simp only [F, S, coef, dite_eq_left hLt, tsum_mul_left]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
