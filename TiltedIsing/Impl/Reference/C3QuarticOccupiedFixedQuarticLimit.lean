-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedQuarticBudget
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarQuartic
import TiltedIsing.Impl.Reference.C3QuarticOccupiedTreeVolume
import TiltedIsing.Impl.Reference.C3QuarticOccupiedChoiceReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import Mathlib.Tactic

/-! # Fixed-word volume limit of the signed occupied quartic -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem quarticBalancedChoice_eq_tree
    (P : GMT20Parameters) (s L : ℝ) (j : ℕ) (z : ℂ)
    {r m t : ℕ} {f : Fin (r+1) → ℕ}
    (e : Fin (m+m+t) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool) (ht : t = 4) :
    let σ := jetKernelOneStepInputEnum f
    let b₀ (i : Fin m) := e (Fin.castAdd t (Fin.castAdd m i))
    let w₀ (i : Fin m) := e (Fin.castAdd t (Fin.natAdd m i))
    let b := σ.symm ∘ b₀
    let w := σ.symm ∘ w₀
    (∀ i, (β (b i).1 (b i).2).2 = true) →
    (∀ i, (β (w i).1 (w i).2).2 = false) →
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let e₄ := (finCongr (congrArg (m+m+·) ht.symm)).trans e
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let probe (x : X) k := packet7C3RetainedPositionProbe (2*s) L (s*L) a
      (β (σ.symm k).1 (σ.symm k).2) (x (σ.symm k).1 (.inl (σ.symm k).2))
    let C (x : X) := Matrix.of fun b w => ∑ k, probe x b (phiIdx k false) *
      packet7C3WardShellVacuumCovariance P (2*s) L j z k * probe x w (phiIdx k true)
    let slow (x : X) (i : Fin t) := phiGen (shiftGen (probe x (e (Fin.natAdd (m+m) i))))
    let slots := e₄.trans σ.symm
    let b₄ (i : Fin m) := slots (Fin.castAdd 4 (Fin.castAdd m i))
    let w₄ (i : Fin m) := slots (Fin.castAdd 4 (Fin.natAdd m i))
    let v₄ (i : Fin 4) := slots (Fin.natAdd (m+m) i)
    let pos (x : X) (i : JetKernelOneStepInputSlots f) := x i.1 (.inl i.2)
    let D (x : X) := packet7C3OccupiedProbeMatrix P s L j z
      (fun i => (β (b₄ i).1 (b₄ i).2).1) (fun i => (β (w₄ i).1 (w₄ i).2).1)
      (pos x ∘ b₄) (pos x ∘ w₄)
    let retained (x : X) (i : Fin 4) := phiGen (shiftGen
      (packet7C3RetainedPositionProbe (2*s) L (s*L) a (β (v₄ i).1 (v₄ i).2) (pos x (v₄ i))))
    ∀ x : X, ∀ Q : Finset (Fin (2*irDim (2*s) L)),
      gaussianMarkedTreeCoefficient A b₀ w₀ (slow x) (C x) Q =
        gaussianMarkedTreeCoefficient (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e₄)
          id id (retained x) (D x) Q := by
  subst t
  intro σ b₀ w₀ b w hb hw A e₄ a X probe C slow slots b₄ w₄ v₄ pos D retained x Q
  have he : e₄ = e := by ext i; rfl
  have hC : (C x).submatrix b₀ w₀ = D x := by
    ext i k
    have hb₄ : b₄ i = b i := by simp only [b₄, slots, he] <;> rfl
    have hw₄ : w₄ k = w k := by simp only [w₄, slots, he] <;> rfl
    simp only [Matrix.submatrix_apply, C, Matrix.of_apply, probe, D, hb₄, hw₄,
      packet7C3OccupiedProbeMatrix]
    rw [show β (σ.symm (b₀ i)).1 (σ.symm (b₀ i)).2 =
        ((β (b i).1 (b i).2).1,true) from Prod.ext rfl (hb i),
      show β (σ.symm (w₀ k)).1 (σ.symm (w₀ k)).2 =
        ((β (w k).1 (w k).2).1,false) from Prod.ext rfl (hw k)]
    rfl
  have hSlow : slow x = retained x := by funext i; simp only [retained, v₄, slots, he] <;> rfl
  simp only [gaussianMarkedTreeCoefficient, Matrix.submatrix_id_id, hC, hSlow, he, A]

/-- For a fixed labelled occupied word, the quartic volume readout has a
limit. Every balanced choice with four retained slots is taken through
its signed tree limit before the finite sum over choices. -/
theorem packet7C3OccupiedCumulant_quartic_tendsto_of_variation
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1/2) {r : ℕ} {f : Fin (r+1) → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (μ : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (μ L i).variation]
    (ν : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (ν i).variation]
    (hμ : ∀ i, Tendsto (fun L => (μ L i - ν i).variation Set.univ) atTop (𝓝 0))
    (Γ η : ℝ)
    (hGram : (packet7C3Parameters G).sqrtDisc *
      (2 * (192*2/(Real.pi^2*(packet7C3Parameters G).sqrtDisc)/2^j)) ≤ Γ)
    (hEdge : ∀ᶠ L in atTop, ∀ hT : 0 < s*L, letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
      ∀ w, ENNReal.ofReal (packet7C3Parameters G).sqrtDisc *
        (∫⁻ y, packet7C3WardVacuumEdgeMass (packet7C3Parameters G) 2 (s*L) j z w y ∂volume) ≤
          ENNReal.ofReal η) :
    let P := packet7C3Parameters G
    let c := 2*s
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let F (L : ℝ) := if h : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes c L then
      letI _positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
      let C := packet7C3WardShellVacuumCovariance P c L j z
      let V (i : Fin (r+1)) := packet7C3WardOccupiedPolynomial c L (s*L) a (β i) (μ L i)
      (L : ℂ)^6 * packet7C3OccupiedCumulantReadout C
        ((monomialBasis _).coord (packet7C3OccupiedQuarticSupport c L h.2)) V
      else 0
    Tendsto F atTop (𝓝 (limUnder atTop F)) := by
  classical
  intro P c a F
  let σ := jetKernelOneStepInputEnum f
  let Role S := firstTreeChoiceRole (fun k => (β (σ.symm k).1 (σ.symm k).2).2) S
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let probe (L : ℝ) (x : X) k := packet7C3RetainedPositionProbe c L (s*L) a
    (β (σ.symm k).1 (σ.symm k).2) (x (σ.symm k).1 (.inl (σ.symm k).2))
  let D L := packet7C3WardShellVacuumCovariance P c L j z
  let C (L : ℝ) (x : X) := Matrix.of fun b w => ∑ k,
    probe L x b (phiIdx k false) * D L k * probe L x w (phiIdx k true)
  let row (L : ℝ) (Q : Finset (Fin (2*irDim c L)))
      (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f)))) (x : X) :=
    if h : firstTreeRoleCount (Role S) .fastWhite = firstTreeRoleCount (Role S) .fastBlack then
      if firstTreeRoleCount (Role S) .external = 4 then
        let m := firstTreeRoleCount (Role S) .fastBlack
        let t := firstTreeRoleCount (Role S) .external
        let e := firstTreeBalancedRoleEnum (Role S) h
        gaussianMarkedTreeCoefficient (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e)
          (fun b : Fin m => e (Fin.castAdd t (Fin.castAdd m b)))
          (fun w : Fin m => e (Fin.castAdd t (Fin.natAdd m w)))
          (fun i : Fin t => phiGen (shiftGen (probe L x (e (Fin.natAdd (m+m) i))))) (C L x) Q
      else 0
    else 0
  let R (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f)))) (L : ℝ) :=
    if h : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes c L then
      letI _positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
      let Q := packet7C3OccupiedQuarticSupport c L h.2
      (L : ℂ)^6 * ∫ᵛ x, row L Q S x ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (s*L) (μ L i))]
    else 0
  have hNear := (eventually_gt_atTop (0 : ℝ)).and
    (eventually_minimalMode_mem c (mul_pos zero_lt_two hs) (Or.inl rfl))
  have hChoice (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f)))) :
      ∃ b, Tendsto (R S) atTop (𝓝 b) := by
    by_cases hb : firstTreeRoleCount (Role S) .fastWhite = firstTreeRoleCount (Role S) .fastBlack
    · by_cases ht : firstTreeRoleCount (Role S) .external = 4
      · let m := firstTreeRoleCount (Role S) .fastBlack
        let t := firstTreeRoleCount (Role S) .external
        let e := firstTreeBalancedRoleEnum (Role S) hb
        let e₄ := (finCongr (congrArg (m+m+·) ht.symm)).trans e
        let b (i : Fin m) := σ.symm (e (Fin.castAdd t (Fin.castAdd m i)))
        let w (i : Fin m) := σ.symm (e (Fin.castAdd t (Fin.natAdd m i)))
        have hBlack (i : Fin m) : (β (b i).1 (b i).2).2 = true := by
          have hRole := firstTreeBalancedRoleEnum_black (Role S) hb i
          change firstTreeChoiceRole _ S (e (Fin.castAdd t (Fin.castAdd m i))) = .fastBlack at hRole
          unfold firstTreeChoiceRole at hRole
          split at hRole
          · change (if (β (b i).1 (b i).2).2 then _ else _) = _ at hRole
            cases hβ : (β (b i).1 (b i).2).2 with
            | false => simp only [hβ, Bool.false_eq_true, ite_false, reduceCtorEq] at hRole
            | true => rfl
          · contradiction
        have hWhite (i : Fin m) : (β (w i).1 (w i).2).2 = false := by
          have hRole := firstTreeBalancedRoleEnum_white (Role S) hb i
          change firstTreeChoiceRole _ S (e (Fin.castAdd t (Fin.natAdd m i))) = .fastWhite at hRole
          unfold firstTreeChoiceRole at hRole
          split at hRole
          · change (if (β (w i).1 (w i).2).2 then _ else _) = _ at hRole
            cases hβ : (β (w i).1 (w i).2).2 with
            | false => rfl
            | true => simp only [hβ, ite_true, reduceCtorEq] at hRole
          · contradiction
        have hTree := packet7C3OccupiedQuarticTree_tendsto_of_variation
          G s hs j z hz e₄ β 0 hf μ ν hμ
        refine ⟨_,hTree.congr' ?_⟩
        filter_upwards [hNear] with L hL
        have h := And.intro (mul_pos hs hL.1) hL.2
        let positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
        dsimp only at ⊢
        have hMode : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L := h
        simp only [R, dite_eq_left h, dite_eq_left hMode, row, dite_eq_left hb, ite_eq_left ht]
        apply congrArg (fun b : ℂ => (L : ℂ)^6 * b)
        apply congrArg (fun g : X → ℂ => ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (s*L) (μ L i))])
        funext x
        exact (quarticBalancedChoice_eq_tree P s L j z e β ht
          hBlack hWhite x _).symm
      · refine ⟨0,tendsto_const_nhds.congr' ?_⟩
        filter_upwards [hNear] with L h
        simp only [R, dite_eq_left (And.intro (mul_pos hs h.1) h.2), row,
          dite_eq_left hb, ite_eq_right ht, VectorMeasure.integral_zero, mul_zero]
    · refine ⟨0,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hNear] with L h
      simp only [R, dite_eq_left (And.intro (mul_pos hs h.1) h.2), row,
        dite_eq_right hb, VectorMeasure.integral_zero, mul_zero]
  choose b hb using hChoice
  suffices Tendsto F atTop (𝓝 (∑ S, b S)) by
    rwa [this.limUnder_eq]
  refine (tendsto_finsetSum Finset.univ fun S _ => hb S).congr' ?_
  filter_upwards [hNear,hEdge] with L hL hEdgeL
  have h := And.intro (mul_pos hs hL.1) hL.2
  let positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
  let Q := packet7C3OccupiedQuarticSupport c L h.2
  let U := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (s*L) (μ L i))
  have hCard : Q.card = 4 := by
    apply quadSet_card
    intro he
    have hSign : (1 : ℤˣ) = -1 := congrArg Prod.snd ((irEquiv c L).injective he)
    norm_num at hSign
  have hInt (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f)))) : U.Integrable (row L Q S) := by
    by_cases hb' : firstTreeRoleCount (Role S) .fastWhite = firstTreeRoleCount (Role S) .fastBlack
    · by_cases ht : firstTreeRoleCount (Role S) .external = 4
      · have hb'' := packet7C3OccupiedChoiceReadout_integrable_and_enorm_le P s L hs hL.1 j z hz β
          (μ L) Q S Γ η hGram (hEdgeL h.1) hb' (ht.trans hCard.symm)
        simpa only [row, dite_eq_left hb', ite_eq_left ht] using hb''.1
      · simp only [row, dite_eq_left hb', ite_eq_right ht]
        exact integrable_zero _ _ _
    · simp only [row, dite_eq_right hb']
      exact integrable_zero _ _ _
  have hPoint (x : X) :
      packet7C3OccupiedCumulantReadout (D L) ((monomialBasis _).coord Q)
        (fun i => ExteriorAlgebra.ιMulti ℂ (f i)
          (fun k => packet7C3RetainedPositionProbe c L (s*L) a (β i k) (x i (.inl k)))) =
        ∑ S, row L Q S x := by
    rw [packet7C3OccupiedCumulantReadout_apply]
    simpa only [row,hCard] using packet7C3OccupiedCumulant_coord_eq_markedTrees c L (s*L) a (D L) β hf x Q
  simp only [R,F,dite_eq_left h, ← Finset.mul_sum]
  congr 1
  have hIntegral := packet7C3OccupiedCumulant_readout_eq_integral
    c L (s*L) a f β (μ L) (D L) ((monomialBasis _).coord Q)
  rw [hIntegral]
  refine (VectorMeasure.integral_finsetSum _ (fun S _ => hInt S)).symm.trans ?_
  apply congrArg (fun g : X → ℂ => ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; U])
  funext x
  exact (hPoint x).symm

end TiltedIsing.Impl.Reference
