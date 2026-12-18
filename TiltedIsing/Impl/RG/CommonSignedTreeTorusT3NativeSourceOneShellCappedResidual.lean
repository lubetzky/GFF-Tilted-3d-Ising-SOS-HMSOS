-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellUniformResidual
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The selected residual difference spends part of the spatial weight, with
constants fixed before the adapted chart. The reserve is capped before
the tree-length weight is spent. -/
theorem sourceRGShellBounds_selected_residual_defect_of_quotientGram_uniform_of_rateCap
    (Icap κ b cstar cap : ℝ) (hIcap : 1 ≤ Icap)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Icap →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → (ℝ × ℝ) → ℂ),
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
          (root : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)),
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
        let x := fun j => rgIntegerDisplacement (z j).2
        let L := (∑ v, Real.sqrt (s * Metric.diam (Set.range (fun j => x ((a.words v).get j))))) +
          ∑ j : Fin h.1.val.toList.length, Real.sqrt (s * dist
            (x (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val j))))
            (x (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))))
        let R := Real.sqrt (s * (b * N / (4 * Real.sqrt 2)))
        (4 / 5 : ℝ) ^ (q + q + n) * ‖I C - I C₀‖ ≤
          (max (250 * (K * c₁ / cGram)) 2 * Real.exp (-c * R)) * Real.exp (c * L) := by
  obtain ⟨K, a, hK, ha, hShort⟩ := sourceRGShellBounds_unitPairing_short_le_uniform_of_inverseCap Icap κ b cstar hIcap hκ hb hcstar
  let c := min a cap
  have hc : 0 < c := lt_min ha hcap
  refine ⟨K, c, hK, hc, min_le_right _ _, ?_⟩
  intro D hD Γ finP P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB r q n a h root z proj G C C₀ I x L R
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have he (l m : JetLeg × (ℤ × ℤ))
      (hDist : momentumNorm ((l.2 - m.2).1, (l.2 - m.2).2) ≤ b * N / 4) :
      ‖finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
          (l.1, (l.2 : Q[Γ])) (m.1, (m.2 : Q[Γ])) -
        τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
          jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m‖ ≤
        (K * c₁ / cGram) * Real.exp (-c * Real.sqrt (N * s)) := by
    have hGram : 0 < cGram := S.gram_pos.trans_le hcost
    refine (hShort D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram hGram g hm hg hstop l m hDist).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (div_nonneg (mul_nonneg hK.le S.line_pos.le) hGram.le)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.sqrt_nonneg _)
  have hcGram : 0 < cGram := S.gram_pos.trans_le hcost
  obtain ⟨E, hE, hE', U, V, hG, hU, hV⟩ :=
    sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
  letI := hE
  letI := hE'
  let l i := z (Fin.castAdd n (Fin.castAdd q i))
  let m j := z (Fin.castAdd n (Fin.natAdd q j))
  have hC (i j) : C i j = ⟪A (proj (l i)), B (proj (m j))⟫_ℂ := hJ _ _
  have hC₀ (i j) : C₀ i j = ⟪U (l i), V (m j)⟫_ℂ := hG _ _
  have hR : R ≤ Real.sqrt (N * s) := by
    apply Real.sqrt_le_sqrt
    rw [mul_comm N s]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have hsqrt : 1 ≤ Real.sqrt 2 := by norm_num
    calc
      _ ≤ b * N / 1 := by
        apply div_le_div_of_nonneg_left (by positivity) zero_lt_one
        linarith
      _ ≤ N := by rw [div_one]; nlinarith
  have hL : 0 ≤ L := add_nonneg
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have himage (hshort : L < R) (i j) :
      ‖C (contractionResidualBlack h.2.val i) (contractionResidualWhite h.2.val j) -
        C₀ (contractionResidualBlack h.2.val i) (contractionResidualWhite h.2.val j)‖ ≤
        (K * c₁ / cGram) * Real.exp (-c * R) := by
    let u := Fin.castAdd n (Fin.castAdd q (contractionResidualBlack h.2.val i))
    let v := Fin.castAdd n (Fin.natAdd q (contractionResidualWhite h.2.val j))
    have hd : momentumNorm (rgIntegerDisplacement ((z u).2 - (z v).2)) ≤ b * N / 4 := by
      by_contra! hd
      have hl := jetBBF_winding_charge_of_nonshort a h root (fun j => (z j).2)
        b N s hs.le u v hd.le
      exact (not_le_of_gt hshort) hl
    exact (he (z u) (z v) hd).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hR (neg_nonpos.mpr hc.le))) (by positivity [S.line_pos]))
  rw [show C = fun i j => ⟪A (proj (l i)), B (proj (m j))⟫_ℂ from Matrix.ext hC,
    show C₀ = fun i j => ⟪U (l i), V (m j)⟫_ℂ from Matrix.ext hC₀]
  apply wickResidualIntegral_lift_defect_le h.1.val a.blackVertex a.whiteVertex h.1.property h.2.val
    (by omega) (fun i => U (l i)) (fun j => V (m j)) (fun i => A (proj (l i))) (fun j => B (proj (m j)))
    (fun _ => hU _) (fun _ => hV _) (fun _ => hA _) (fun _ => hB _)
    (K * c₁ / cGram) c R L (by positivity [S.line_pos]) hc.le hL
  intro hshort i j
  rw [← hC, ← hC₀]
  exact himage hshort i j

end TiltedIsing.Impl.RG
