-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootHistorySection
public import TiltedIsing.Impl.RG.WardTwoRootHistoryOrder
public import TiltedIsing.Impl.RG.WardQuotientHistoryWeight
public import TiltedIsing.Impl.RG.WardOrdinaryQuotientLine
import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters

private theorem wardPlacedQuotient_sub (T : ℝ) [Fact (0 < T)] (a b : ℝ × ℝ)
    (s t : ReferenceUVSquareTorus T) :
    referenceUV_toSquareTorus T
      ((a + referenceUV_squareCellLift T s) - (b + referenceUV_squareCellLift T t)) =
      s + (referenceUV_toSquareTorus T (a-b) - t) := by
  have hadd (x y : ℝ × ℝ) : referenceUV_toSquareTorus T (x+y) =
      referenceUV_toSquareTorus T x + referenceUV_toSquareTorus T y := rfl
  rw [referencePlanar_toSquareTorus_sub, hadd, hadd, referenceUV_squareCellLift_quotient,
    referenceUV_squareCellLift_quotient, referencePlanar_toSquareTorus_sub]
  abel

private theorem wardPlacedQuotient_oriented (T : ℝ) [Fact (0 < T)] (a b : ℝ × ℝ)
    (s t : ReferenceUVSquareTorus T) (reverse : Bool) :
    referenceUV_toSquareTorus T
      ((b + referenceUV_squareCellLift T (if reverse then t else s)) -
        (a + referenceUV_squareCellLift T (if reverse then s else t))) =
      if reverse then -(s + (referenceUV_toSquareTorus T (-(b-a)) - t))
      else s + (referenceUV_toSquareTorus T (b-a) - t) := by
  cases reverse
  · simpa only [Bool.false_eq_true, ite_false] using wardPlacedQuotient_sub T b a s t
  · simp only [ite_true]
    rw [wardPlacedQuotient_sub]
    have hNeg : referenceUV_toSquareTorus T (-(b-a)) = -referenceUV_toSquareTorus T (b-a) := rfl
    rw [hNeg]
    abel

/-- At fixed marked translations, the actual signed placed history has a
weighted section bound. Ordinary vertices use Haar measure and the cut
edge supplies a factor of the square of the incoming radius. -/
theorem selectedWardTwoRootPlacedSection_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ {L : ℝ}, 1 ≤ R*L → let T := (packet7InitialRadius D/2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {n q t m : ℕ} {J : Fin (n+2) → Type} [∀ i, Fintype (J i)]
          {O : Type} [Fintype O] [Nonempty O]
          (A : GaussianOccurrenceFamily (Fin (n+2)) (q+q+t)) (E : Fin t → GeneratorSpace m)
          (a : Finset (Fin (2*m)))
          (S : Finset (ForestPair (Fin (n+2)))) (hS : S ∈ wickSpanningTrees)
          (H : JetKernelOneStepCompatibleHistories S.toList A.blackVertex A.whiteVertex)
          (b w : Fin q → Σ i, J i)
          (hb : A.blackVertex = fun l => (b l).1) (hw : A.whiteVertex = fun l => (w l).1)
          (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
          (hd : ∀ l, (d l).length ≤ 2) (he : ∀ l, (e l).length ≤ 2)
          (y : ∀ i, J i → ℝ × ℝ) (out : O → Σ i, J i),
          ∃ σ : Fin (n+2) ≃ Fin (n+2), σ 0 = 0 ∧ σ 1 = 1 ∧
            let G := ReferenceUVSquareTorus T
            let shift (z : Fin n → G) (l : Fin (n+2)) := referenceUV_squareCellLift T
              (Fin.cons (α := fun _ => G) 0 (Fin.cons (α := fun _ => G) 0 z) (σ.symm l))
            let pos (z : Fin n → G) (l : Σ i, J i) := y l.1 l.2 + shift z l.1
            let C (z : Fin n → G) := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
              (pos z ∘ b) (pos z ∘ w) d e
            (∫⁻ z, ‖referenceUV_markedDensity A id id E (C z) a S H.val‖ₑ *
              referenceUV_torusSteinerWeight (R*T) κ (fun l => R • pos z (out l))
              ∂Measure.pi (fun _ : Fin n => (volume : Measure G))) ≤
              ((∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l)) *
                ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ t E)‖ₑ) *
              (ENNReal.ofReal (R^2) * ENNReal.ofReal (B/R)^(n+1) *
                ENNReal.ofReal (((384/Real.pi^2)*R)^(q-S.toList.length)) *
                ENNReal.ofReal ((2*R)^((∑ l, (d l).length) + ∑ l, (e l).length))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hLine⟩ := selectedWardOrdinaryQuotientLine_bounds P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap n q t m J _ O _ _ A E a S hS H b w hb hw
    χ ψ d e hd he y out
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hOne : (1 : Fin (n+2)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_one, Fin.val_zero] at this
    omega
  obtain ⟨σ, parent, order, hσ₀, hσ₁, _, hEnds⟩ :=
    wardTwoRootHistory_order S hS A.blackVertex A.whiteVertex H 1 hOne
  refine ⟨σ, hσ₀, hσ₁, ?_⟩
  intro G shift pos C
  letI : (volume : Measure G).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle T)).prod volume).IsAddRightInvariant
    infer_instance
  let tx (z : Fin n → G) := Fin.cons (α := fun _ => G) 0 (Fin.cons (α := fun _ => G) 0 z)
  let Y (l : Σ i, J i) := y l.1 l.2
  let u (z : Fin n → G) := pos z ∘ b
  let v (z : Fin n → G) := pos z ∘ w
  let bk (l : Fin (n+1)) := jetKernelOneStepHistoryBlackEmbedding H.val (order l)
  let wk (l : Fin (n+1)) := jetKernelOneStepHistoryWhiteEmbedding H.val (order l)
  let bSlot (l : Fin (n+1)) := b (bk l)
  let wSlot (l : Fin (n+1)) := w (wk l)
  let weight (l : Fin (n+1)) (z : Fin n → G) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (referenceUV_toSquareTorus (R*T) (R • u z (bk l)))
      (referenceUV_toSquareTorus (R*T) (R • v z (wk l))))
  let F (l : Fin (n+1)) (p : G) :=
    let x := referenceUV_squareCellLift T p
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) 0) *
      ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (fun _ => 0) (fun _ => x) d e (bk l) (wk l)‖ₑ
  have hF (l : Fin (n+1)) :=
    hLine i g j hz hrL κ hκ hcap χ ψ d e (bk l) (wk l)
      (show (d (bk l)).length + (e (wk l)).length ≤ 4 from (Nat.add_le_add (hd _) (he _)).trans (by norm_num))
  have hCov (l : Fin (n+1)) (z : Fin n → G) :
      weight l z * ‖C z (bk l) (wk l)‖ₑ = F l (referenceUV_toSquareTorus T (v z (wk l) - u z (bk l))) :=
    wardOrdinaryLabelledCovariance_weighted_eq_quotient D g j hL R κ hR χ ψ (u z) (v z) d e (bk l) (wk l)
  let child (l : Fin n) := σ l.succ.succ
  let par (l : Fin n) := σ ((parent l).castLE (by omega : l.val+2 ≤ n+2))
  let reversed (l : Fin n) := (bSlot l.succ).1 = child l
  let off (l : Fin n) : G :=
    let d := Y (wSlot l.succ) - Y (bSlot l.succ)
    referenceUV_toSquareTorus T (if reversed l then -d else d)
  let orient (l : Fin n) (p : G) := if reversed l then -p else p
  let F' (l : Fin n) := F l.succ ∘ orient l
  have hOr (l : Fin n) : MeasurePreserving (orient l) (volume : Measure G) volume := by
    by_cases hl : reversed l
    · have hNeg : MeasurePreserving (fun p : G => -p) volume volume :=
        (Measure.measurePreserving_neg (volume : Measure (AddCircle T))).prod
          (Measure.measurePreserving_neg (volume : Measure (AddCircle T)))
      simpa only [orient, hl, ite_true] using hNeg
    · simpa only [orient, hl, ite_false] using
        (show MeasurePreserving (fun x : G => x) volume volume from MeasurePreserving.id _)
  have hArgument (z : Fin n → G) (l : Fin n) :
      referenceUV_toSquareTorus T (v z (wk l.succ) - u z (bk l.succ)) =
        orient l (z l + (off l - tx z ((parent l).castLE (by omega)))) := by
    have h := hEnds l
    change s(A.blackVertex (bk l.succ), A.whiteVertex (wk l.succ)) = s(child l, par l) at h
    rw [hb, hw] at h
    have hpar : child l ≠ par l := by
      intro hh
      have heq := congrArg Fin.val (σ.injective hh)
      have hlt := (parent l).isLt
      simp only [Fin.val_succ, Fin.val_castLE] at heq
      omega
    let l' := (parent l).castLE (by omega : l.val+2 ≤ n+2)
    let a₀ := Y (bSlot l.succ)
    let b₀ := Y (wSlot l.succ)
    change referenceUV_toSquareTorus T
      ((b₀ + referenceUV_squareCellLift T (tx z (σ.symm (wSlot l.succ).1))) -
        (a₀ + referenceUV_squareCellLift T (tx z (σ.symm (bSlot l.succ).1)))) = _
    rcases Sym2.eq_iff.mp h with ⟨hbl, hwl⟩ | ⟨hbl, hwl⟩
    · have hrev : reversed l := hbl
      change (bSlot l.succ).1 = child l at hbl
      change (wSlot l.succ).1 = par l at hwl
      rw [hbl, hwl]
      simpa only [child, par, orient, off, hrev, ite_true, Equiv.symm_apply_apply,
        tx, Fin.cons_succ, l'] using wardPlacedQuotient_oriented T a₀ b₀ (z l) (tx z l') true
    · have hrev : ¬reversed l := hbl.trans_ne hpar.symm
      change (bSlot l.succ).1 = par l at hbl
      change (wSlot l.succ).1 = child l at hwl
      rw [hbl, hwl]
      simpa only [child, par, orient, off, hrev, ite_false, Equiv.symm_apply_apply,
        tx, Fin.cons_succ, l', Bool.false_eq_true] using
        wardPlacedQuotient_oriented T a₀ b₀ (z l) (tx z l') false
  let M := ∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l)
  let test (z : Fin n → G) : ℂ :=
    ((referenceUV_torusSteinerWeight (R*T) κ (fun l => R • pos z (out l))).toReal : ℂ)
  have hTest (z : Fin n → G) :
      ‖test z‖ₑ = referenceUV_torusSteinerWeight (R*T) κ (fun l => R • pos z (out l)) := by
    dsimp only [test]
    rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal ENNReal.ofReal_ne_top
  have hWeight (z : Fin n → G) : ‖test z‖ₑ ≤ M * ∏ l, weight l z := by
    rw [hTest]
    refine (wardHistory_quotientSteinerWeight_le_selectedLines T R κ hκ S hS 0 b w
      A.blackVertex A.whiteVertex hb hw H y (shift z) out).trans_eq ?_
    let edge (l : Fin S.toList.length) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (referenceUV_toSquareTorus (R*T) (R • pos z (b (jetKernelOneStepHistoryBlackEmbedding H.val l))))
      (referenceUV_toSquareTorus (R*T) (R • pos z (w (jetKernelOneStepHistoryWhiteEmbedding H.val l)))))
    exact congrArg (M * ·) (order.prod_comp edge).symm
  have hIntegral := wardTwoRootHistory_section_le_of_weightedLines (volume : Measure G) D g j hL hz
    A E a S H.val order χ ψ d e u v 0 0 parent off test M weight F'
    (fun l => (hF l.succ).1.comp (hOr l).measurable) B hB.le
    hWeight (fun z => (hCov 0 z).trans_le ((hF 0).2.1 _))
    (fun z l => (hCov l.succ z).trans_le (by rw [hArgument]; exact le_rfl))
    (fun l => by
      change (∫⁻ p, F l.succ (orient l p)) ≤ _
      rw [(hOr l).lintegral_comp (hF l.succ).1]
      exact (hF l.succ).2.2)
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) hIntegral
  rw [enorm_mul, hTest, mul_comm]

end TiltedIsing.Impl.RG.Weak51.WardMerger
