-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalResidual
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellUniformResidual
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import Mathlib.Tactic

/-! # Uniform physical Gram and line estimates for the sourced residual

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].
-/

public section

open MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer
local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Spend the uniform residual reserve inside a single lifted sourced datum. -/
theorem sourceRGShellBounds_sourcedSelectedLift_defect_le_of_quotientGram_uniform_of_inverseCap
    (Icap κ b cstar : ℝ) (hIcap : 1 ≤ Icap)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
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
  obtain ⟨K, c, hK, hc, hres⟩ :=
    sourceRGShellBounds_selected_residual_defect_of_quotientGram_uniform_of_inverseCap Icap κ b cstar hIcap hκ hb hb₁ hcstar
  refine ⟨K, c, hK, hc, ?_⟩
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

/-- Sum the lifted residual with the common endpoint and line masses. -/
theorem sourceRGShellBounds_sourcedLiftedDatum_weighted_defect_le_uniform_of_inverseCap
    (Icap κ b cstar : ℝ) (hIcap : 1 ≤ Icap)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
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
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
            (Fin (a.words i).length → ℤ × ℤ) → ℂ)
          {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
          {ι : Type} [Fintype ι] (eOut : ι → ℤ × ℤ),
        Set.range eOut ⊆ ⋃ i, Set.range (e i) →
        ∀ (Ahat : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0} → ℝ) (Nm : Fin (r + 1) → ℝ),
        (∀ i, i ≠ root → ∀ y t,
          (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
          ‖V i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖ ≤ Ahat i y) →
        (∀ i, i ≠ root → Summable (Ahat i)) →
        (∀ i, i ≠ root → ∑' y, Ahat i y ≤ Nm i) →
        Summable (fun p : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) //
          (y (pivot root)).2 = 0} × (ℤ × ℤ) =>
          (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e root) (fun j => (p.1.val j).2 + p.2)))) *
          ‖V root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖) →
        (∑' p : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) //
          (y (pivot root)).2 = 0} × (ℤ × ℤ),
          (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e root) (fun j => (p.1.val j).2 + p.2)))) *
          ‖V root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖ ≤ Nm root) →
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
                ((∏ i, Nm i) * Λ ^ r)) := by
  obtain ⟨K, c, hK, hc, hres⟩ :=
    sourceRGShellBounds_sourcedSelectedLift_defect_le_of_quotientGram_uniform_of_inverseCap Icap κ b cstar hIcap hκ hb hb₁ hcstar
  refine ⟨K, c, hK, hc, ?_⟩
  intro D hD Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r q n a root pivot V m e ι finι eOut hOut
    Ahat Nm hdom hAs hNm hs0 hN0 proj C C₀ I score W
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hG (t : ℤ × ℤ) (l m : JetLeg × (ℤ × ℤ)) :
      G (l.1, l.2 + t) (m.1, m.2 + t) = G l m := by
    simp only [G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, add_sub_add_right_eq_sub]
  have hmass := sourcedLiftedHistoryMass_sum_le a root pivot G hG V e (κ + c) s Λ hs hΛ
    hsum hline Ahat Nm hdom hAs hNm hs0 hN0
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

/-- Bound the physical mixed residual with constants fixed before the chart. -/
theorem sourceRGShellBounds_physicalMixedResidualMass_le_of_norm_uniform
    (H I lo κ c₁ cΓ : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    let b := (4 * H)⁻¹
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ),
      let s := infraredScale D.shell k
      let Γ := torusFirstStepModePeriodLattice T
      lo ≤ (T.scale : ℝ) * s → SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
        (ρ : ℝ), 0 < ρ →
      ∀ (V : Fin (r + 1) → JetKernel D.shell.p), (∀ i, (V i).FiniteAt (κ + c) ρ s) →
      ∀ (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
        (F : Fin (r + 1) → PlanarSourcedJetRows),
      (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
      (∀ i, Even (d.degree i + 2)) →
      ∀ (root : Fin (r + 1)), 0 < m root →
      ∀ (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
        {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ), Set.range eOut ⊆ ⋃ i, Set.range (e i) →
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
    let u (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)
    let Nm i := if m i = 0 then (d.family.words i).length.factorial * d.inputMass V (κ + c) s u i
      else (d.degree i + 2).factorial *
        (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm (e i) (F i) (κ + c) ρ s
          (d.color i) a x)).toReal
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let R := sourcedMixedResidualMass Γ d.family K G J eOut κ s
    Summable R ∧ (∑' v, R v) ≤
      (max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * (b * (T.scale : ℝ) / (4 * Real.sqrt 2))))) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
          Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ) *
        ((∏ i, Nm i) * (c₁ / cg) ^ r)) := by
  intro b cg
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hb : 0 < b := by dsimp only [b]; positivity
  have hb₁ : b ≤ 1 := by
    dsimp only [b]
    apply inv_le_one_of_one_le₀
    linarith
  obtain ⟨L, c, hL, hc, hres⟩ :=
    sourceRGShellBounds_sourcedLiftedDatum_weighted_defect_le_uniform_of_inverseCap I κ b lo hI hκ hb hb₁ hlo
  obtain ⟨cost, Λ, hcost, hbase, hΛ, hcostEq, hΛEq, hbudget⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ hH₀ hI hlo hc₁ hcΓ
  change cost = cg at hcostEq
  subst cost
  subst Λ
  refine ⟨L, c, hL, hc, ?_⟩
  intro D hD T hT k g s Γ hstop hg θ hθ r d ρ hρ V hV m e F hF heven root hroot pivot m₀ eOut hOut
    τ χ K u Nm G J R
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hradius := lastMode_outerShell_chartRadius_lt_pi D k
  have hwick : jetWickAdaptedRadius D k < Real.pi := by
    unfold jetWickAdaptedRadius
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hradius
    change 2 * s ≤ 4 * s
    linarith only [hs]
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  obtain ⟨hline, _, A, B, hJ, hA, hB⟩ :=
    hbudget T hT D hD k κ c hc.le g hwick hg τ hτ hstop
  have hweak := lastMode_sourceShellBounds_weakenWeight hκ.le (le_add_of_nonneg_right hc.le) hg
  obtain ⟨hMass, _, hdom, hRoot, _⟩ := d.mixedAnchor_profiles_of_norm Γ θ hθ
    (κ + c) ρ s hρ hs V hV m e F hF heven root hroot pivot
  let G₀ (l m : JetLeg × (ℤ × ℤ)) := τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
    jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D g).value l m
  have hG : G₀ = G := by
    funext l m
    simp only [G₀, G, finiteVolumeBBFLiftedUnitPairing, jetKernelOneStepUnitPairing,
      jetKernelOneStepJetPairing, sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, sub_zero]
  have hlS (l b : JetLeg) : Summable (fun z => ‖G₀ (l, z) (b, 0)‖ *
      jetKernelOneStepLineWeight (κ + c) s z) := by
    rw [hG]
    exact (hline l b).1
  have hlB (l b : JetLeg) : (∑' z, ‖G₀ (l, z) (b, 0)‖ *
      jetKernelOneStepLineWeight (κ + c) s z) ≤ (c₁ / cg) / s ^ 2 := by
    rw [hG]
    exact (hline l b).2
  have h := hres D hD Γ (lastMode_shellPeriodBasis T) (T.scale : ℝ) (by positivity)
    (lastMode_shellPeriodBasis_lower T hH₀ hT) τ hτ k c₁ cΓ cg g hradius hweak hbase hstop
    A B hJ hA hB (c₁ / cg) (div_nonneg hc₁.le hcost.le)
    hlS hlB d.family root pivot K e eOut hOut
    _ Nm (fun i _ => hdom i) (fun i _ => (hMass i).summable)
    (fun i _ => (hMass i).tsum_eq.le) hRoot.summable hRoot.tsum_eq.le
  dsimp only at h
  rw [show (fun l m : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
    jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D g).value l m) = G from hG] at h
  dsimp only [R, sourcedMixedResidualMass, sourcedTreeLines, sourcedResidualIntegral, J, s]
  exact h

end TiltedIsing.Impl.RG
