-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.Transfer.LastModeMovingUniformWindingChart

public import TiltedIsing.Impl.Transfer.WitnessEndpointAnchoredShellWeight
import Mathlib.Tactic

/-! # Signed winding defect with a distinguished endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped InnerProductSpace Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed residual comparison for an actual lifted history, including
the source position in the output weight (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). The winding
reserve is distributed over child diameters and line lengths, and only
the marked word pays the additional anchor-to-pivot weight. -/
theorem witnessEndpoint_anchoredLift_defect_le
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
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
          (root : Fin (r + 1)) (pivot : Fin (a.words root).length)
          (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (x : ℤ × ℤ) (coeff : ℂ),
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
          (fun i : Fin (n + 1) => (Fin.cases x (fun j => (z (Fin.natAdd (q + q) j)).2) i : Q[Γ]))
        let offset := jetKernelOneStepLineWeight κ s (x - (z ((a.words root).get pivot)).2)
        (4 / 5 : ℝ) ^ (q + q + n) * QW *
          ‖coeff * (contractionCovarianceProduct C₀ h.2.val * (I C - I C₀))‖ ≤
          (max (250 * (K * c₁ / cGram)) 2 * Real.exp (-c * R)) *
            (‖coeff‖ * ‖contractionCovarianceProduct C₀ h.2.val‖ * (offset * W)) := by
  let Imax := max 1 ‖jetAdaptedMomentumInverse D‖
  obtain ⟨K, c, hK, hc, hcle, hres⟩ :=
    lastMode_selectedResidual_uniform_of_inverseBound κ b cstar Imax hκ hb hb₁ hcstar
      (le_max_left _ _) cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB r q n a h root pivot z x coeff proj G C C₀ I R W QW offset
  obtain ⟨S⟩ := hg.1.2
  have hbound := hres D (le_max_right _ _) Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB a h root z
  have hw := witnessEndpoint_anchoredWeight_le Γ a h root pivot (fun j => (z j).2) x
    κ s hκ.le S.scale_pos.le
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
  let spatial (u : ℝ) :=
    (∏ i, jetPositionWeight u s (fun j => (z ((a.words i).get j)).2)) *
      ∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight u s
        ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 -
          (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2)
  have hjoin : spatial κ * Real.exp (c * L) = W := by
    have hdist (u v : ℤ × ℤ) :
        dist (rgIntegerDisplacement u) (rgIntegerDisplacement v) =
          ‖rgIntegerDisplacement (u - v)‖ := by
      rw [dist_eq_norm, show rgIntegerDisplacement (u-v) =
        rgIntegerDisplacement u - rgIntegerDisplacement v by ext <;> simp [rgIntegerDisplacement]]
    have hexp : Real.exp (c * L) = spatial c := by
      simp only [L, ← jetKernelOneStep_diameter_eq_range, hdist, spatial, jetPositionWeight,
        jetKernelOneStepLineWeight, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
    rw [hexp]
    simp only [spatial, W, jetPositionWeight, jetKernelOneStepLineWeight, add_mul,
      Real.exp_add, Finset.prod_mul_distrib]
    ring
  have hcharged : QW * Real.exp (c * L) ≤ offset * W := by
    change QW ≤ offset * spatial κ at hw
    calc
      _ ≤ (offset * spatial κ) * Real.exp (c * L) :=
        mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
      _ = offset * W := by rw [mul_assoc, hjoin]
  simp only [norm_mul]
  calc
    _ = ((4 / 5 : ℝ) ^ (q + q + n) * ‖I C - I C₀‖) * (QW * M) := by dsimp [M]; ring
    _ ≤ (E * Real.exp (c * L)) * (QW * M) :=
      mul_le_mul_of_nonneg_right hbound (mul_nonneg hQW (by positivity [M]))
    _ = E * (M * (QW * Real.exp (c * L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcharged (by positivity [M])) hE

end TiltedIsing.Impl.Transfer
