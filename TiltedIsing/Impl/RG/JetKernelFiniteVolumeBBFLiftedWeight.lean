-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedSelection
import Mathlib.Tactic

/-! # Spending the spatial reserve inside each selected lift

The exponent charged in the short/long residual estimate is exactly
the exponent distributed over the endpoint diameter and tree line
weights.
-/

public section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The lifted spatial cost in the residual-block estimate multiplies
each endpoint and selected line weight with the same extra exponent. -/
theorem finiteVolumeBBF_lifted_weight_mul_reserve
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (κ c s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let child := fun i (j : Fin (a.words i).length) => z ((a.words i).get j)
    let l := fun j : Fin h.1.val.toList.length =>
      z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))
    let w := fun j : Fin h.1.val.toList.length =>
      z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))
    let L := (∑ i, Real.sqrt (s * Metric.diam (Set.range (fun j =>
      rgIntegerDisplacement (child i j))))) +
      ∑ j, Real.sqrt (s * dist (rgIntegerDisplacement (l j)) (rgIntegerDisplacement (w j)))
    finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ])) *
        Real.exp (c * L) ≤
      (∏ i, jetPositionWeight (κ + c) s (child i)) *
        ∏ j, jetKernelOneStepLineWeight (κ + c) s (l j - w j) := by
  intro child l w L
  have hdist (u v : ℤ × ℤ) :
      dist (rgIntegerDisplacement u) (rgIntegerDisplacement v) = ‖rgIntegerDisplacement (u - v)‖ := by
    rw [dist_eq_norm, show rgIntegerDisplacement (u - v) =
      rgIntegerDisplacement u - rgIntegerDisplacement v by ext <;> simp [rgIntegerDisplacement]]
  have hglue := jetKernelOneStep_weight_history a h root z κ s hκ hs
  let W (κ : ℝ) :=
    (∏ i, jetPositionWeight κ s (child i)) *
      ∏ j, jetKernelOneStepLineWeight κ s (l j - w j)
  change jetPositionWeight κ s (fun i => z (Fin.natAdd (q + q) i)) ≤ W κ at hglue
  have hq : finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (z (Fin.natAdd (q + q) i) : Q[Γ])) ≤
      jetPositionWeight κ s (fun i => z (Fin.natAdd (q + q) i)) := by
    unfold finiteVolumeJetBBFPositionWeight jetPositionWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (finiteVolumeJetDiameter_le_lift Γ _) hs)) hκ)
  refine (mul_le_mul_of_nonneg_right (hq.trans hglue) (Real.exp_pos _).le).trans_eq ?_
  change W κ * Real.exp (c * L) = W (κ + c)
  have hL : Real.exp (c * L) = W c := by
    simp only [L, ← jetKernelOneStep_diameter_eq_range, hdist, W, jetPositionWeight,
      jetKernelOneStepLineWeight, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  rw [hL]
  simp only [W, jetPositionWeight, jetKernelOneStepLineWeight, add_mul, Real.exp_add,
    Finset.prod_mul_distrib]
  ring

/-- The actual signed residual defect on one lift is bounded by
one positive tree integrand with a larger spatial exponent. The
spatial exponential is uniform in the perturbative order. -/
theorem sourceRGShellBounds_weighted_selectedLift_defect_le_of_quotientGram
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cΓ ≤ cGram →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (A B : JetLeg × Q[Γ] → H),
        let s := infraredScale D.shell k
        let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (root : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (coeff : ℂ),
        let proj := fun v : JetLeg × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))
        let G := fun l m : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
        let C := jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => z (Fin.castAdd n j))
        let C₀ := jetKernelOneStepCovariance G (fun j => z (Fin.castAdd n j))
        let I (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let R := Real.sqrt (s * (b * N / (4 * Real.sqrt 2)))
        let W := (∏ i, jetPositionWeight (κ + c) s (fun j => (z ((a.words i).get j)).2)) *
          ∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight (κ + c) s
            ((z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 -
            (z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2)
        let QW := finiteVolumeJetBBFPositionWeight Γ κ s
          (fun i => ((z (Fin.natAdd (q + q) i)).2 : Q[Γ]))
        (4 / 5 : ℝ) ^ (q + q + n) * QW *
          ‖coeff * (contractionCovarianceProduct C₀ h.2.val * (I C - I C₀))‖ ≤
          (max (250 * (K * c₁ / cGram)) 2 * Real.exp (-c * R)) *
            (‖coeff‖ * ‖contractionCovarianceProduct C₀ h.2.val‖ * W) := by
  obtain ⟨K, c, hK, hc, hres⟩ :=
    sourceRGShellBounds_selected_residual_defect_of_quotientGram D κ b cstar hκ hb hb₁ hcstar
  refine ⟨K, c, hK, hc, ?_⟩
  intro Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB r q n a h root z coeff proj G C C₀ I R W QW
  obtain ⟨S⟩ := hg.1.2
  have hbound := hres Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB a h root z
  have hw := finiteVolumeBBF_lifted_weight_mul_reserve Γ a h root (fun j => (z j).2)
    κ c s hκ.le S.scale_pos.le
  let M := ‖coeff‖ * ‖contractionCovarianceProduct C₀ h.2.val‖
  let L := (∑ i, Real.sqrt (s * Metric.diam (Set.range (fun j : Fin (a.words i).length =>
      rgIntegerDisplacement (z ((a.words i).get j)).2)))) +
    ∑ j : Fin h.1.val.toList.length, Real.sqrt (s * dist
      (rgIntegerDisplacement (z (Fin.castAdd n (Fin.castAdd q
        (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2)
      (rgIntegerDisplacement (z (Fin.castAdd n (Fin.natAdd q
        (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2))
  let E := max (250 * (K * c₁ / cGram)) 2 * Real.exp (-c * R)
  have hQW : 0 ≤ QW := (Real.exp_pos _).le
  have hE : 0 ≤ E := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  change QW * Real.exp (c * L) ≤ W at hw
  simp only [norm_mul]
  calc
    _ = ((4 / 5 : ℝ) ^ (q + q + n) * ‖I C - I C₀‖) * (QW * M) := by dsimp [M]; ring
    _ ≤ (E * Real.exp (c * L)) * (QW * M) :=
      mul_le_mul_of_nonneg_right hbound (mul_nonneg hQW (by positivity [M]))
    _ = E * (M * (QW * Real.exp (c * L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity [M])) hE

end TiltedIsing.Impl.RG
