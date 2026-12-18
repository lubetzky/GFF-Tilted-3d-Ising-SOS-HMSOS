-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceUniformShellWinding
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedMass
import Mathlib.Tactic

/-! # Winding reserves for the selected lifted terms, uniform in the chart -/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The selected, signed residual determinant difference has a common
winding reserve over all adapted charts with the same inverse bound.
Short lifts spend a marked cofactor and long lifts spend the spatial
reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceShell_selectedResidual_uniform_of_inverseBound
    (κ Lmax b cstar : ℝ)
    (hκ : 0 < κ) (hLmax : 1 ≤ Lmax) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ κ ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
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
          (_root : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)),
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
  obtain ⟨K, c, hK, hc, hcκ, he⟩ :=
    coefficientRgReferenceShell_unitPairing_short_uniform_of_inverseBound κ Lmax b cstar hκ hLmax hb hcstar
  have hroot : Real.sqrt (3 * b / 4) ≤ 1 := by
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hreserve : c ≤ κ :=
    hcκ.trans ((mul_le_of_le_one_right (by positivity) hroot).trans (by linarith))
  refine ⟨K, c, hK, hc, hreserve, ?_⟩
  intro D hD Γ finP P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB r q n a h root z proj G C C₀ I x L R
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hcGram : 0 < cGram := S.gram_pos.trans_le hcost
  obtain ⟨E, hE, hE', U, V, hG, hU, hV⟩ :=
    sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
  let _ := hE
  let _ := hE'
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
    exact (he D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram hcGram g hm hg hstop (z u) (z v) hd).trans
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

/-- Multiplying the selected determinant defect by the original
tree lines and input coefficient uses the same uniform reserve
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceShell_weightedSelected_uniform_of_inverseBound
    (κ Lmax b cstar : ℝ)
    (hκ : 0 < κ) (hLmax : 1 ≤ Lmax) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ κ ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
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
          (_root : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (coeff : ℂ),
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
  obtain ⟨K, c, hK, hc, hcκ, hres⟩ :=
    coefficientRgReferenceShell_selectedResidual_uniform_of_inverseBound κ Lmax b cstar hκ hLmax hb hb₁ hcstar
  refine ⟨K, c, hK, hc, hcκ, ?_⟩
  intro D hD Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB r q n a h root z coeff proj G C C₀ I R W QW
  obtain ⟨S⟩ := hg.1.2
  have hbound := hres D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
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

/-- Summation over the complete lifted occurrences retains the
selected signed integrals and their common winding exponent
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceShell_liftedDatum_uniform_of_inverseBound
    (κ Lmax b cstar : ℝ)
    (hκ : 0 < κ) (hLmax : 1 ≤ Lmax) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ κ ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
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
            (Fin (a.words i).length → ℤ × ℤ) → ℂ) (M : Fin (r + 1) → ℝ),
        (∀ i α x t, ‖V i α (fun j => x j + t)‖ = ‖V i α x‖) →
        let T (i : Fin (r + 1))
          (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
          (s ^ 2)⁻¹ * jetPositionWeight (κ + c) s (fun j => (y.val j).2) *
            ‖V i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
        (∀ i, Summable (T i)) → (∀ i, (∑' y, T i y) ≤ M i) →
        let X := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
          (z ((a.words root).get (pivot root))).2 = 0}
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let C := fun z : X => jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => z.val (Fin.castAdd n j))
        let C₀ := fun z : X => jetKernelOneStepCovariance G (fun j => z.val (Fin.castAdd n j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let score := fun (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) =>
          (4 / 5 : ℝ) ^ (q + q + n) * ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
            (fun i => ((z.val (Fin.natAdd (q + q) i)).2 : Q[Γ]))) *
              ‖jetKernelOneStepInputProduct a V z.val *
                (contractionCovarianceProduct (C₀ z) h.2.val * (I h (C z) - I h (C₀ z)))‖
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        Summable (fun z => ∑ h, score z h) ∧
          (∑' z, ∑ h, score z h) ≤ W *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((∏ i, M i) * Λ ^ r)) := by
  obtain ⟨K, c, hK, hc, hcκ, hres⟩ :=
    coefficientRgReferenceShell_weightedSelected_uniform_of_inverseBound κ Lmax b cstar hκ hLmax hb hb₁ hcstar
  refine ⟨K, c, hK, hc, hcκ, ?_⟩
  intro D hD Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r q n a root pivot V M hV T hTs hM
    X proj C C₀ I score W
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hG (t : ℤ × ℤ) (l m : JetLeg × (ℤ × ℤ)) :
      G (l.1, l.2 + t) (m.1, m.2 + t) = G l m := by
    simp only [G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, add_sub_add_right_eq_sub]
  have hmass := finiteVolumeBBF_liftedHistoryMass_sum_le a root pivot G hG V hV
    (κ + c) s Λ hs hΛ hsum hline M hTs hM
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  have hscore (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      score z h ≤ W * finiteVolumeBBFLiftedHistoryMass a h G V (κ + c) s z.val := by
    have hh := hres D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
      A B hJ hA hB a h root z.val (jetKernelOneStepInputProduct a V z.val)
    unfold score
    rw [mul_left_comm ((4 / 5 : ℝ) ^ (q + q + n)), mul_assoc (s ^ 2)⁻¹,
      finiteVolumeBBFLiftedHistoryMass_eq_root_area a h G V (κ + c) s hs z.val, mul_left_comm W]
    dsimp only at hh
    exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (sq_nonneg s))
  have hpos : ∀ z : X, 0 ≤ ∑ h, score z h := fun z =>
    Finset.sum_nonneg (fun h _ => by dsimp [score, finiteVolumeJetBBFPositionWeight]; positivity)
  have hmajor := hmass.1.mul_left W
  have hterm (z : X) : (∑ h, score z h) ≤
      W * ∑ h, finiteVolumeBBFLiftedHistoryMass a h G V (κ + c) s z.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _ => hscore z h)
  have habs := hmajor.of_nonneg_of_le hpos hterm
  refine ⟨habs, (habs.tsum_le_tsum hterm hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hmass.2 hW

end TiltedIsing.Impl.RG
