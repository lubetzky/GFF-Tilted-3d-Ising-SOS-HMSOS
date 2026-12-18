-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointAnchoredShellDefect
public import TiltedIsing.Impl.Transfer.WitnessEndpointRootedShellMass
import Mathlib.Tactic

/-! # Summation of the signed defect over marked-root lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped InnerProductSpace Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed residual difference for the shell in the proof of Lemma 5.47 [`lem:one-insertion-rg`]
is absolutely summable at fixed BBF datum. The marked pivot can move
relative to the source. The extra spatial cost appears exactly once,
inside the marked input row. Ordinary inputs remain translation-relative. -/
theorem witnessEndpoint_anchoredLift_defect_sum_le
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
        let G := fun l m : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
            (Fin (a.words i).length → ℤ × ℤ) → ℂ) (M : (ℤ × ℤ) → Fin (r + 1) → ℝ),
        (∀ i, i ≠ root → ∀ α x t, ‖V i α (fun j => x j + t)‖ = ‖V i α x‖) →
        let charge (v : ℤ × ℤ) (i : Fin (r + 1)) :=
          if i = root then jetKernelOneStepLineWeight κ s (-v) else 1
        let T (v : ℤ × ℤ) (i : Fin (r + 1))
          (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
          (s ^ 2)⁻¹ * jetPositionWeight (κ + c) s (fun j => (y.val j).2) *
            (charge v i * ‖V i (fun j => (y.val j).1)
              (fun j => (y.val j).2 + if i = root then v else 0)‖)
        (∀ v i, Summable (T v i)) → (∀ v i, (∑' y, T v i y) ≤ M v i) →
        Summable (fun v => ∏ i, M v i) →
        let X := Σ _ : ℤ × ℤ, {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
          (z ((a.words root).get (pivot root))).2 = 0}
        let word (z : X) := fun j => ((z.2.val j).1, (z.2.val j).2 + z.1)
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let C := fun z : X => jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => word z (Fin.castAdd n j))
        let C₀ := fun z : X => jetKernelOneStepCovariance G (fun j => word z (Fin.castAdd n j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let score := fun (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) =>
          (4 / 5 : ℝ) ^ (q + q + n) * ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
            (fun i : Fin (n + 1) => (Fin.cases (0 : ℤ × ℤ)
              (fun j => (word z (Fin.natAdd (q + q) j)).2) i : Q[Γ]))) *
              ‖jetKernelOneStepInputProduct a V (word z) *
                (contractionCovarianceProduct (C₀ z) h.2.val * (I h (C z) - I h (C₀ z)))‖
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        Summable (fun z => ∑ h, score z h) ∧
          (∑' z, ∑ h, score z h) ≤ W *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((∑' v, ∏ i, M v i) * Λ ^ r)) := by
  obtain ⟨K, c, hK, hc, hcle, hres⟩ := witnessEndpoint_anchoredLift_defect_le D κ b cstar hκ hb hb₁ hcstar cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r q n a root pivot V M hV
    charge T hTs hM hMs X word proj C C₀ I score W
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hG (t : ℤ × ℤ) (l m : JetLeg × (ℤ × ℤ)) :
      G (l.1, l.2 + t) (m.1, m.2 + t) = G l m := by
    simp only [G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, add_sub_add_right_eq_sub]
  let V' (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (z : Fin (a.words i).length → ℤ × ℤ) := (charge (z (pivot i)) i : ℂ) * V i α z
  have hcharge (v : ℤ × ℤ) (i : Fin (r + 1)) : 0 ≤ charge v i := by
    unfold charge
    split_ifs <;> simp [jetKernelOneStepLineWeight, Real.exp_nonneg]
  have hV' (i : Fin (r + 1)) (hi : i ≠ root)
      (α : Fin (a.words i).length → JetLeg)
      (z : Fin (a.words i).length → ℤ × ℤ) (t : ℤ × ℤ) : ‖V' i α (fun j => z j + t)‖ = ‖V' i α z‖ := by
    simp only [V', charge, ite_eq_right hi, Complex.ofReal_one, one_mul]
    exact hV i hi α z t
  have hrow (v : ℤ × ℤ) (i : Fin (r + 1))
      (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :
      ‖V' i (fun j => (y.val j).1) (fun j => (y.val j).2 + if i = root then v else 0)‖ =
        charge v i * ‖V i (fun j => (y.val j).1)
          (fun j => (y.val j).2 + if i = root then v else 0)‖ := by
    rw [show ‖V' i (fun j => (y.val j).1)
      (fun j => (y.val j).2 + if i = root then v else 0)‖ =
      |charge ((y.val (pivot i)).2 + if i = root then v else 0) i| *
        ‖V i (fun j => (y.val j).1)
          (fun j => (y.val j).2 + if i = root then v else 0)‖ by
            simp only [V', norm_mul, Complex.norm_real, Real.norm_eq_abs],
      abs_of_nonneg (hcharge _ _), y.property, zero_add]
    by_cases hi : i = root <;> simp [charge, hi]
  have hmass := witnessEndpoint_liftedHistoryMass_sum_le a root pivot G hG V' hV'
    (κ + c) s Λ hs hΛ hsum hline M
    (fun v i => by simpa only [hrow] using hTs v i)
    (fun v i => by simpa only [hrow] using hM v i) hMs
  have hnormV (z : X) :
      ‖jetKernelOneStepInputProduct a V' (word z)‖ =
        jetKernelOneStepLineWeight κ s (-(word z ((a.words root).get (pivot root))).2) *
          ‖jetKernelOneStepInputProduct a V (word z)‖ := by
    simp only [jetKernelOneStepInputProduct, V', norm_prod, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hcharge _ _), Finset.prod_mul_distrib, charge]
    rw [Finset.prod_ite, show (Finset.univ.filter (fun i : Fin (r + 1) => i = root)) =
      {root} by ext i; simp, Finset.prod_singleton, Finset.prod_const_one, mul_one]
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  have hscore (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      score z h ≤ W * finiteVolumeBBFLiftedHistoryMass a h G V' (κ + c) s (word z) := by
    have hh := hres Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
      A B hJ hA hB a h root (pivot root) (word z) 0 (jetKernelOneStepInputProduct a V (word z))
    dsimp only at hh
    simp only [zero_sub] at hh
    unfold score
    rw [mul_left_comm ((4 / 5 : ℝ) ^ (q + q + n)), mul_assoc (s ^ 2)⁻¹,
      finiteVolumeBBFLiftedHistoryMass_eq_root_area a h G V' (κ + c) s hs (word z), hnormV,
      mul_left_comm W]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg s))
    refine hh.trans_eq ?_
    change W * (_ * _ * (_ * _)) = W * (_ * _)
    ring
  have hpos (z : X) : 0 ≤ ∑ h, score z h := by
    refine Finset.sum_nonneg (fun h _ => ?_)
    dsimp only [score, finiteVolumeJetBBFPositionWeight]
    positivity
  have hmajor := hmass.1.mul_left W
  have hterm (z : X) : (∑ h, score z h) ≤
      W * ∑ h, finiteVolumeBBFLiftedHistoryMass a h G V' (κ + c) s (word z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _ => hscore z h)
  have habs := hmajor.of_nonneg_of_le hpos hterm
  refine ⟨habs, (habs.tsum_le_tsum hterm hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hmass.2 hW

end TiltedIsing.Impl.Transfer
