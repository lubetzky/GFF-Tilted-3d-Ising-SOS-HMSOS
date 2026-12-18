-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinGroupedMajorant
import TiltedIsing.Impl.Reference.PlaneFibre

public section

open Filter MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Extend a common price on parent fibres by a linear bound on child
blocks. Each new block contains all parents in the old fibre and all
retained children in the chosen block. -/
theorem earlierJoinGroupedPrice_step
    {X I J : Type*} {K : I → Type*} {H : ∀ i, K i → J → Type*}
    (l : Filter X) (parent : X → ∀ i, K i → ℝ≥0∞)
    (child : X → ∀ i k j, H i k j → ℝ≥0∞)
    (B : I → ℝ≥0∞) (C : J → ℝ≥0∞) (q : ℝ≥0∞)
    (hC : (∑' j, C j) ≤ q)
    (hParent : ∀ᶠ x in l, ∀ i, (∑' k, parent x i k) ≤ B i)
    (hChild : ∀ᶠ x in l, ∀ i k j, (∑' a, child x i k j a) ≤ C j * parent x i k) :
    (∑' p : I × J, C p.2 * B p.1) ≤ q * (∑' i, B i) ∧
    ∀ᶠ x in l, ∀ p : I × J,
      (∑' a : Σ k, H p.1 k p.2, child x p.1 a.1 p.2 a.2) ≤ C p.2 * B p.1 := by
  refine ⟨?_, ?_⟩
  · rw [← (Equiv.sigmaEquivProd I J).tsum_eq, ENNReal.tsum_sigma']
    simp only [Equiv.sigmaEquivProd_apply, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    exact mul_le_mul' hC le_rfl
  · filter_upwards [hParent, hChild] with x hx hy p
    rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum fun k => hy p.1 k p.2).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (hx p.1)

/-- Group one step by the unary block or by the ordered incoming
ordinary tuple. The retained subsets stay inside these blocks. -/
@[expose] def earlierJoinChildBlock {I : Type} (ordinary : I → NativeEarlierJoinWord 0)
    (a : NativeEarlierJoinWord 2) : Unit ⊕ (Σ n, Fin (n+1) → I) → Type
  | .inl _ => Unit ⊕ NativePositionProperUnarySubset a.colors
  | .inr ⟨_, p⟩ => NativePositionRetainedSubset
      (fun k => (earlierJoinWords a ordinary p k).degree)
      (fun k => (earlierJoinWords a ordinary p k).colors)

/-- The unary and connected blocks partition the original child labels. -/
@[expose] def earlierJoinChildBlockEquiv {I : Type} (ordinary : I → NativeEarlierJoinWord 0)
    (a : NativeEarlierJoinWord 2) :
    (Σ j, earlierJoinChildBlock ordinary a j) ≃ earlierJoinChildren ordinary a where
  toFun
    | ⟨.inl _, k⟩ => .inl k
    | ⟨.inr ⟨n, p⟩, k⟩ => .inr ⟨n,p,k⟩
  invFun
    | .inl k => ⟨.inl (), k⟩
    | .inr ⟨n,p,k⟩ => ⟨.inr ⟨n,p⟩, k⟩
  left_inv := by rintro ⟨⟨⟨⟩⟩ | ⟨n,p⟩, k⟩ <;> rfl
  right_inv := by rintro (k | ⟨n,p,k⟩) <;> rfl

instance finite_earlierJoinChildBlock {I : Type} (ordinary : I → NativeEarlierJoinWord 0)
    (a : NativeEarlierJoinWord 2) (p : Unit ⊕ (Σ n, Fin (n+1) → I)) :
    Finite (earlierJoinChildBlock ordinary a p) := by
  rcases p with ⟨⟩ | ⟨n,p⟩
  · change Finite (Unit ⊕ NativePositionProperUnarySubset a.colors)
    unfold NativePositionProperUnarySubset
    infer_instance
  · unfold earlierJoinChildBlock
    infer_instance

/-- Regroup all children of a finite partition of the parent labels by the
old fibre and the chosen ordinary tuple. -/
@[expose] def earlierJoinGroupedChildrenEquiv
    {J H I : Type} {K : J → Type} (e : (Σ i, K i) ≃ H)
    (ordinary : I → NativeEarlierJoinWord 0) (root : H → NativeEarlierJoinWord 2) :
    (Σ p : J × (Unit ⊕ (Σ n, Fin (n+1) → I)),
      Σ k : K p.1, earlierJoinChildBlock ordinary (root (e ⟨p.1,k⟩)) p.2) ≃
      (Σ a : H, earlierJoinChildren ordinary (root a)) := by
  let T := Unit ⊕ (Σ n, Fin (n+1) → I)
  let regroup : (Σ p : J × T, Σ k : K p.1,
      earlierJoinChildBlock ordinary (root (e ⟨p.1,k⟩)) p.2) ≃
      (Σ a : Σ i, K i, Σ p : T, earlierJoinChildBlock ordinary (root (e a)) p) :=
    ⟨fun ⟨⟨i,p⟩,k,h⟩ => ⟨⟨i,k⟩,p,h⟩, fun ⟨⟨i,k⟩,p,h⟩ => ⟨⟨i,p⟩,k,h⟩,
      by rintro ⟨⟨i,p⟩,k,h⟩; rfl, by rintro ⟨⟨i,k⟩,p,h⟩; rfl⟩
  exact regroup.trans (Equiv.sigmaCongr e (fun a => earlierJoinChildBlockEquiv ordinary (root (e a))))

/-- The per-unit cost for each block of propagated children. -/
@[expose] noncomputable def earlierJoinChildBlockCost {I : Type} (θ : ℝ≥0∞) (E : I → ℝ≥0∞) :
    Unit ⊕ (Σ n, Fin (n+1) → I) → ℝ≥0∞
  | .inl _ => 52/100
  | .inr ⟨n,p⟩ => 128 * θ^(n+1) * ∏ k, E (p k)

/-- The grouped child cost is summable with the propagation contraction. -/
theorem earlierJoinChildBlockCost_tsum_le {I : Type} (θ : ℝ≥0∞) (E : I → ℝ≥0∞)
    (hSmall : θ * (∑' v, E v) ≤ ENNReal.ofReal (1/4096 : ℝ)) :
    (∑' a, earlierJoinChildBlockCost θ E a) ≤ ENNReal.ofReal (9/16 : ℝ) := by
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable, tsum_fintype, Fintype.sum_unique,
    ENNReal.tsum_sigma']
  simpa only [earlierJoinChildBlockCost, mul_one] using
    twoSourceNativeStep_mass_le_of_orderBounds E 1 θ (∑' v, E v) (52/100)
      (fun n p => 128 * θ^(n+1) * ∏ k, E (p k)) le_rfl hSmall (by rw [mul_one])
      (fun n p => by rw [mul_one])

/-- Apply the selected shell price to each child block with the actual
mass of its parent. Linearity permits summing parent fibres before
charging the block's common price. -/
theorem selectedEarlierJoinChildBlock_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D / 2 * L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
      ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
      ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Type} (a : NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0)
        (E : I → ℝ≥0∞),
      ENNReal.ofReal θ * (∑' v, E v) ≤ ENNReal.ofReal (1/4096 : ℝ) →
      let M := nativeJetMass T κ ρ R R a.dirs a.measure
      M < ⊤ →
      (∀ v, nativeJetMass T κ ρ R R (ordinary v).dirs (ordinary v).measure ≤ E v) →
      ∀ p, (∑' k : earlierJoinChildBlock ordinary a p,
        let word := earlierJoinChild D g L j ordinary a (earlierJoinChildBlockEquiv ordinary a ⟨p,k⟩)
        nativeJetMass T κ ρ (R/2) (R/2) word.dirs word.measure) ≤
          earlierJoinChildBlockCost (ENNReal.ofReal θ) E p * M := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedEarlierJoinStep_linearGroupedPrices_of_wordMajorants P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j L hL D T R hz hSide κ ρ hκ hCap hρ I a ordinary E hSmall M hM hOrd p
  obtain ⟨hUnary, hConnected⟩ := hStep i g j M E hM hSmall L hL hz hSide κ ρ hκ hCap hρ
    a ordinary le_rfl hOrd
  rcases p with ⟨⟩ | ⟨n,p⟩
  · simp only [earlierJoinChildBlock, earlierJoinChildBlockCost]
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable, tsum_fintype, Fintype.sum_unique]
    exact hUnary
  · exact hConnected n p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
