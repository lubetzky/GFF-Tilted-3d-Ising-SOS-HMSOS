-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedResidual
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellCappedResidual
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory
open scoped InnerProductSpace
local notation "Q[" Γ "]" => ((ℤ × ℤ) ⧸ Γ)

/-- Spend the capped residual reserve inside a single lifted sourced datum. -/
theorem sourceRGShellBounds_sourcedSelectedLift_defect_le_of_quotientGram_uniform_of_rateCap
    (Icap κ b cstar cap : ℝ) (hIcap : 1 ≤ Icap)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Icap →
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
          (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (coeff : ℂ)
          {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
          {ι : Type} [Fintype ι] (eOut : ι → ℤ × ℤ),
        Set.range eOut ⊆ ⋃ i, Set.range (e i) →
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
        let W := (∏ i, Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e i) (fun j => (z ((a.words i).get j)).2))))) *
          ∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight (κ + c) s
            ((z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 -
            (z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2)
        let QW := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
          (Sum.elim (fun i => (eOut i : Q[Γ]))
            (fun i => ((z (Fin.natAdd (q + q) i)).2 : Q[Γ])))))
        (4 / 5 : ℝ) ^ (q + q + n) * QW *
          ‖coeff * (contractionCovarianceProduct C₀ h.2.val * (I C - I C₀))‖ ≤
          (max (250 * (K * c₁ / cGram)) 2 * Real.exp (-c * R)) *
            (‖coeff‖ * ‖contractionCovarianceProduct C₀ h.2.val‖ * W) := by
  obtain ⟨K, c, hK, hc, hcCap, hres⟩ :=
    sourceRGShellBounds_selected_residual_defect_of_quotientGram_uniform_of_rateCap Icap κ b cstar cap hIcap hκ hb hb₁ hcstar hcap
  refine ⟨K, c, hK, hc, hcCap, ?_⟩
  intro D hD Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB r q n a h z coeff m e ι finι eOut hOut
    proj G C C₀ I R W QW
  obtain ⟨S⟩ := hg.1.2
  have hbound := hres D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB a h 0 z
  have hw := sourcedLifted_weight_mul_reserve Γ a h 0 (fun j => (z j).2) e eOut hOut
    κ c s hκ.le hc.le S.scale_pos.le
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

/-- Sum the short- and long-lift residual comparison with one pointwise line
cost per pinned nonroot child. The finite-size constants are uniform under
the inverse-chart cap. The retained spatial reserve is bounded by the supplied cap. -/
theorem sourceRGShellBounds_sourcedLiftedDatum_weighted_defect_le_of_pinnedProfiles_of_rateCap
    (Icap κ b cstar cap : ℝ) (hIcap : 1 ≤ Icap)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Icap →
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
        ∀ Λ Pline : ℝ, 0 ≤ Λ → 0 ≤ Pline →
        (∀ l m, ‖G l m‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - m.2) ≤ Pline) →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
            (Fin (a.words i).length → ℤ × ℤ) → ℂ)
          {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
          {ι : Type} [Fintype ι] (eOut : ι → ℤ × ℤ),
        Set.range eOut ⊆ ⋃ i, Set.range (e i) →
        ∀ (pins : Finset {i : Fin (r + 1) // i ≠ root})
          (Ahat : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
            (y (pivot i)).2 = 0} → ℝ) (Nm : Fin (r + 1) → ℝ),
        ∀ (_hdom : ∀ (i : {i : Fin (r + 1) // i ≠ root}), i ∉ pins → ∀ y t,
          (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e i.val) (fun j => (y.val j).2 + t)))) *
          ‖V i.val (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖ ≤ Ahat i.val y)
        (_hAs : ∀ (i : {i : Fin (r + 1) // i ≠ root}), i ∉ pins → Summable (Ahat i.val))
        (_hN : ∀ (i : {i : Fin (r + 1) // i ≠ root}), i ∉ pins → ∑' y, Ahat i.val y ≤ Nm i.val)
        (_hAbs : ∀ i, (i = root ∨ ∃ j : pins, j.val.val = i) →
            Summable (fun p : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
              (y (pivot i)).2 = 0} × (ℤ × ℤ) =>
              (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
                (Sum.elim (e i) (fun j => (p.1.val j).2 + p.2)))) *
              ‖V i (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖))
        (_hMass : ∀ i, (i = root ∨ ∃ j : pins, j.val.val = i) →
          (∑' p : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
            (y (pivot i)).2 = 0} × (ℤ × ℤ),
            (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
              (Sum.elim (e i) (fun j => (p.1.val j).2 + p.2)))) *
            ‖V i (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖) ≤ Nm i),
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let C := fun z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
          jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
            (fun j => z (Fin.castAdd n j))
        let C₀ := fun z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
          jetKernelOneStepCovariance G (fun j => z (Fin.castAdd n j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let score := fun (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
            (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) =>
          (4 / 5 : ℝ) ^ (q + q + n) * ((s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt
            (s * quotientTupleDiameter Γ (Sum.elim (fun i => (eOut i : Q[Γ]))
              (fun i => ((z (Fin.natAdd (q + q) i)).2 : Q[Γ])))))) *
              ‖jetKernelOneStepInputProduct a V z *
                (contractionCovarianceProduct (C₀ z) h.2.val * (I h (C z) - I h (C₀ z)))‖
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        Summable (fun z => ∑ h, score z h) ∧
          (∑' z, ∑ h, score z h) ≤ W *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((∏ i, Nm i) * ((∏ _ ∈ pins, s ^ 2 * Pline) *
                  ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, Λ))) := by
  obtain ⟨K, c, hK, hc, hcCap, hres⟩ :=
    sourceRGShellBounds_sourcedSelectedLift_defect_le_of_quotientGram_uniform_of_rateCap Icap κ b cstar cap hIcap hκ hb hb₁ hcstar hcap
  refine ⟨K, c, hK, hc, hcCap, ?_⟩
  intro D hD Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ Pline hΛ hPline hPoint hsum hline r q n a root pivot V m e ι finι eOut hOut
    pins Ahat Nm hdom hAs hNm hs0 hN0 proj C C₀ I score W
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hG (t : ℤ × ℤ) (l m : JetLeg × (ℤ × ℤ)) :
      G (l.1, l.2 + t) (m.1, m.2 + t) = G l m := by
    simp only [G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, add_sub_add_right_eq_sub]
  have hmass := sourcedLiftedHistoryMass_sum_le_of_pinnedProfiles a root pivot G hG V e
    (κ + c) s Pline Λ hs hPline hΛ hPoint pins hsum hline Ahat Nm hdom hAs hNm hs0 hN0
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  have hscore (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
      (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      score z h ≤ W * sourcedLiftedHistoryMass a h G V e (κ + c) s z := by
    have hh := hres D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
      A B hJ hA hB a h z (jetKernelOneStepInputProduct a V z) e eOut hOut
    unfold score
    rw [mul_left_comm ((4 / 5 : ℝ) ^ (q + q + n)), mul_assoc (s ^ 2)⁻¹,
      sourcedLiftedHistoryMass_eq_root_area a h G V e (κ + c) s hs z, mul_left_comm W]
    dsimp only at hh
    exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (sq_nonneg s))
  have hpos : ∀ z : Fin (q + q + n) → JetLeg × (ℤ × ℤ), 0 ≤ ∑ h, score z h := fun z =>
    Finset.sum_nonneg (fun h _ => by dsimp only [score]; positivity)
  have hmajor := hmass.1.mul_left W
  have hterm (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) : (∑ h, score z h) ≤
      W * ∑ h, sourcedLiftedHistoryMass a h G V e (κ + c) s z := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _ => hscore z h)
  have habs := hmajor.of_nonneg_of_le hpos hterm
  refine ⟨habs, (habs.tsum_le_tsum hterm hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hmass.2 hW

end TiltedIsing.Impl.RG
