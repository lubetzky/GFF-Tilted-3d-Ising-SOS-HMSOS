-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTupleComparison
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorBalancedReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteCluster
import Mathlib.Tactic

/-! # Summing the actual Taylor defect over balanced role choices

The selected-line envelope is common to every role choice on the
incoming support tuple. The complete determinant and readout remain
inside each choice until the triangle inequality is applied. The
result pays for the role count by an exponential valence reserve.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem sum_roleBounds_le {n : ℕ} {colour : Fin n → Bool}
    (f : BalancedWickChoice colour → ℝ≥0∞) {B g v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v)
    (H : ℝ≥0∞) (hf : ∀ E, f E ≤ ENNReal.ofReal (B * ((max 1 g)^n * v)) * H) :
    ∑ E, f E ≤ ENNReal.ofReal (B * ((2 * max 1 g)^n * v)) * H := by
  refine (Finset.sum_le_sum fun E _ => hf E).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul' _ le_rfl
  have hc : (Fintype.card (BalancedWickChoice colour) : ℝ) ≤ 2^n := by
    exact_mod_cast card_balancedWickChoice_le colour
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2 : ℝ)^n * (B * ((max 1 g)^n * v)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hB (mul_nonneg
        (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) hv))
    _ = _ := by rw [mul_pow]; ring

/-- A readout of the full signed torus-to-lifted defect on a tuple has
the common positive support-tree envelope. The readout budget is on
the retained exterior words, so it can include a derivative moment. -/
theorem norm_taylorTupleDefect_readout_le_of_wordBounds
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ b ≤ cap ∧ 0 < K ∧
      ∀ {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → ∀ {r : ℕ}
        (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (heven : ∀ i, Even (U i).card)
        (anchor : Fin (r+1) → ℝ × ℝ),
      let X := fun g : Fin (2*taylorJetDim N) =>
        (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
      (∀ i, anchor i ∈ (U i).image X) →
      ∀ (p : Algebra (taylorJetDim N) →ₗ[ℂ] ℂ) (B : ℝ), 0 ≤ B →
      let n := ∑ i, (U i).card
      let a := tupleFamily U
      let colour := genBlack ∘ tupleGen U
      let e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace (taylorJetDim N))
      (∀ E : BalancedWickChoice colour,
        let role := firstTreeChoiceRole colour E.val
        ‖p (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
          (e ∘ firstTreeRoleExternalSlot role E.property))‖ ≤ B) →
      let ℓ := L / (2 : ℝ)^k
      let F := fun E => taylorTupleLiftIntegrand P c0 L N k z U E anchor
      let D := gaussianCovarianceJointCumulant (P.normalizedTaylorJetCov c0 L N k z)
        (fun i => diagSub _ (monomialBasis _ (U i))) -
          ∑ E : BalancedWickChoice colour, balancedWickSum a E e (F E)
      let A := (2 * max 1 ((taylorLiftGramBound P c0)^2))^n *
        (((r : ℝ) + (n : ℝ)^2 + 1) * (K / ℓ^2) *
          ∏ i, Real.exp (2*b * Real.sqrt (Metric.diam
            (↑((U i).image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))))
      let env x y := ENNReal.ofReal (taylorDefectLine C b ℓ (X x) (X y))
      ENNReal.ofReal ‖p D‖ ≤ ENNReal.ofReal (B * A) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*env x y)
            (U (firstTreeLabelledParent T j)) (U j.succ) := by
  obtain ⟨C,b,K,hC,hb,hbcap,hK,henv⟩ := P.sum_norm_taylorActualWickDefect_le_of_support c0 hc hcap
  refine ⟨C,b,K,hC,hb,hbcap,hK,?_⟩
  classical
  intro L hL N hN k z hz hℓ r U heven anchor X ha p B hB n a colour e hp ℓ F D A env
  let gram := (taylorLiftGramBound P c0)^2
  let W := ∏ i, Real.exp (2*b * Real.sqrt (Metric.diam
    (↑((U i).image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ))))
  let A₀ := (max 1 gram)^n * (((r : ℝ) + (n : ℝ)^2 + 1) * (K / ℓ^2) * W)
  let H := ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*env x y)
      (U (firstTreeLabelledParent T j)) (U j.succ)
  let G := genSite ∘ tupleGen U
  let M := P.normalizedTaylorJetCov c0 L N k z
  let J (E : BalancedWickChoice colour) := fun T h t =>
    balancedWickIntegrand M a E G G T h t - F E T h t
  have hD : D = ∑ E : BalancedWickChoice colour, balancedWickSum a E e (J E) :=
    P.gaussianCovarianceJointCumulant_taylorTuple_sub_eq_liftDefect c0 L N k z U heven anchor
  have hchoice (E : BalancedWickChoice colour) :
      ENNReal.ofReal ‖p (balancedWickSum a E e (J E))‖ ≤ ENNReal.ofReal (B * A₀) * H := by
    let role := firstTreeChoiceRole colour E.val
    let q := firstTreeRoleCount role .fastBlack
    let f := balancedWickFamily a E
    let sB := firstTreeRoleBlackSlot role E.property
    let sW := firstTreeRoleWhiteSlot role E.property
    let R := (taylorJetEquiv N).symm ∘ G
    have hslot (s : Fin q → Fin n) (hs : Function.Injective s) :
        Function.Injective (fun j => (a.owner (s j), tupleGen U (s j))) :=
      fun _ _ h => hs (tupleOcc_ext U h)
    have hq : q ≤ n := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective sB (firstTreeRoleBlackSlot_injective role E.property)
    have hmaj := henv hL hN k hz hℓ X (tupleGen U ∘ sB) (tupleGen U ∘ sW)
      f.blackVertex f.whiteVertex (R ∘ sB) (R ∘ sW) U anchor
      (hslot sB (firstTreeRoleBlackSlot_injective role E.property))
      (hslot sW (firstTreeRoleWhiteSlot_injective role E.property))
      (fun j => tupleGen_mem U (sB j)) (fun j => tupleGen_mem U (sW j))
      (fun _ => rfl) (fun _ => rfl) ha
    dsimp only at hmaj
    have hA₀ : gram^(q-r) * (((r : ℝ) + ((q-r : ℕ) : ℝ)^2 + 1) * (K / ℓ^2) * W) ≤ A₀ := by
      have hqr : q-r ≤ n := (Nat.sub_le _ _).trans hq
      have he : gram^(q-r) ≤ (max 1 gram)^n :=
        (pow_le_pow_left₀ (sq_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) hqr)
      have hn : ((q-r : ℕ) : ℝ) ≤ n := by exact_mod_cast hqr
      have hpoly : (r : ℝ) + ((q-r : ℕ) : ℝ)^2 + 1 ≤ (r : ℝ) + (n : ℝ)^2 + 1 :=
        add_le_add (add_le_add le_rfl (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)) le_rfl
      have hK' := div_nonneg hK.le (sq_nonneg ℓ)
      have hW : 0 ≤ W := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
      exact mul_le_mul he (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly hK') hW)
        (mul_nonneg (mul_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) zero_le_one)
          hK') hW) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    have hread := norm_balancedWickSum_readout_le a E e p (J E)
    dsimp only at hread hp
    refine (ENNReal.ofReal_le_ofReal (hread.trans
      (mul_le_mul_of_nonneg_right (hp E) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _)))).trans ?_
    rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hB, mul_assoc]
    apply mul_le_mul' le_rfl
    refine le_trans ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal hA₀) le_rfl)
    refine (le_of_eq ?_).trans hmaj
    apply congrArg ENNReal.ofReal
    refine Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun h _ => ?_
    have hsite (s : Fin q → Fin n) : taylorJetEquiv N ∘ (R ∘ s) = G ∘ s := by
      funext j
      exact (taylorJetEquiv N).apply_symm_apply (G (s j))
    simp only [J, balancedWickIntegrand, F, taylorTupleLiftIntegrand, dite_eq_left hT,
      hsite sB, hsite sW]
    rfl
  calc
    _ ≤ ∑ E : BalancedWickChoice colour, ENNReal.ofReal ‖p (balancedWickSum a E e (J E))‖ := by
      rw [hD, map_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ _ := sum_roleBounds_le (fun E => ENNReal.ofReal ‖p (balancedWickSum a E e (J E))‖)
      (g := gram) (v := ((r : ℝ) + (n : ℝ)^2 + 1) * (K / ℓ^2) * W) hB
      (mul_nonneg
        (mul_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) zero_le_one)
          (div_nonneg hK.le (sq_nonneg ℓ)))
        (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _))
      H hchoice

end TiltedIsing.Impl.Reference.GMT20Parameters
