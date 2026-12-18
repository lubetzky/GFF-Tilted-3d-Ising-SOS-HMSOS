-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorDerivativeWords
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorQuadraticReindex
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # A localized representative on the next sampled active chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledBilinearIndex_node
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n d : ℕ} (hn : 0 < n)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) (p : Fin 2 → Q[Γ])
    (v : JetLeg × Q[Γ] → GeneratorSpace d) :
    let J := witnessEndpointSampledBilinearIndex Γ hn α anchor p
    ((finiteVolumeBBFSiteWord J).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod =
      ExteriorAlgebra.ιMulti ℂ 2 (fun l => v ((α l, JetMultiIndex.zero), anchor + p l)) := by
  intro J
  have he : Even (J.1.val + 2) := by change Even 2; decide
  unfold finiteVolumeBBFSiteWord
  rw [ite_eq_left he]
  simp only [List.map_ofFn, ExteriorAlgebra.ιMulti_apply]
  change (List.ofFn ((fun l => ExteriorAlgebra.ι ℂ (v l)) ∘
    finiteVolumeBBFSiteWordCoordinates Γ J.1 J.2)).prod = _
  rw [show finiteVolumeBBFSiteWordCoordinates Γ J.1 J.2 =
    fun l : Fin 2 => ((α l, JetMultiIndex.zero), anchor + p l) from
      (finiteVolumeBBFSiteWordCoordinates Γ 0).apply_symm_apply _]
  rfl

/-- The proof of Lemma 5.47 [`lem:one-insertion-rg`]. After extracting the phase-weighted local jet,
the rest of an arbitrary balanced marked coefficient has a balanced
representative with no undifferentiated quadratic component. The
equality holds on the next active fields. Its anchored norm is
bounded by the full incoming-spatial retained mass, with constants
chosen before the torus, twist, or insertion. -/
theorem witnessEndpoint_sampledTaylorRemainder_le :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ c →
    ∀ (D : AdaptedInfraredCutoffData) (k : ℕ)
      (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
      (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
    ∃ lift : Q[Γ] → ℤ × ℤ,
      (∀ p, (lift p : Q[Γ]) = p) ∧
      (∀ p, ‖rgIntegerDisplacement (lift p)‖ = finiteVolumeJetDistance Γ p) ∧
      ∀ (anchor : Q[Γ]) {d n : ℕ} (_hn : 0 < n)
        (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d),
        let q (a : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
          finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ)
        (∀ a χ, ψ a χ ≠ 0 → (⟨(q a χ).1, (q a χ).2⟩ : ℂ) ∈ jetAdaptedLowRegion D (k + 1)) →
        ∀ (m : FiniteVolumeBBFSiteWordIndex Γ n → ℂ) (ρ : ℝ), 0 ≤ ρ →
        (∀ j, m j ≠ 0 → InfraredBalancedLabels j.2.1) →
        let s := infraredScale D.shell
        let lifts (j : FiniteVolumeBBFSiteWordIndex Γ n) (l : Fin (j.1.val + 2)) :=
          lift ((finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2 l).2 - anchor)
        let L := witnessEndpointSampledLocalJet Γ τ anchor lifts m
        let v (l : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2
        let node (j : FiniteVolumeBBFSiteWordIndex Γ n) :=
          ((finiteVolumeBBFSiteWord j).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod
        let mass j := witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s (k + 1)) anchor
          (j.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2)
        let preMass j := witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ (s k) anchor
          (j.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2)
        ∃ R : FiniteVolumeBBFSiteWordIndex Γ n → ℂ,
          (∑ j, m j • node j) = (∑ j, L j • node j) + ∑ j, R j • node j ∧
          (∀ j, R j ≠ 0 → InfraredBalancedLabels j.2.1 ∧ ¬ witnessEndpointSampledIsQuadraticJet j) ∧
          (∑ j, mass j * ‖R j‖) ≤ (1 + 64 * B * (128 / κ ^ 2)) * ∑ j, preMass j * ‖m j‖ := by
  obtain ⟨B, c, hB, hc, hTaylor⟩ := witnessEndpoint_sampledTaylorRetainedMass_le
  refine ⟨B, c, hB, hc, ?_⟩
  intro κ hκ hκc D k Γ _ τ hτ
  obtain ⟨lift, hlift, hdist, hTaylor⟩ := hTaylor κ hκ hκc D k Γ τ hτ
  refine ⟨lift, hlift, hdist, ?_⟩
  intro anchor d n hn ψ q hψ m ρ hρ hm s lifts L v node mass preMass
  let I := FiniteVolumeBBFSiteWordIndex Γ n
  let A := Fin 2 → Fin 4
  let J (α : A) := witnessEndpointSampledBilinearIndex Γ hn α anchor
  let row (α : A) := @witnessEndpointSampledTaylorBilinearRows lastMode_commonF54SamplingKernel
    D.shell (k + 1) Γ _ τ α (fun p i => lift (p i)) (m ∘ J α)
  let b (α : A) (i a : Fin 2) := witnessEndpointSampledTaylorDerivativeWords Γ hn α anchor i a (row α i a)
  let rem (j : I) := if witnessEndpointSampledIsQuadraticJet j then 0 else m j
  let R (j : I) := rem j + ∑ α : A, ∑ i : Fin 2, ∑ a : Fin 2, b α i a j
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hmass (j : I) : 0 ≤ mass j := by
    unfold mass witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    positivity
  have hpre (j : I) : 0 ≤ preMass j := by
    unfold preMass witnessEndpointSampledRetainedPreSpatialWeight finiteVolumeJetBBFPositionWeight
    positivity
  have hwords (α : A) (i a : Fin 2) :=
    witnessEndpoint_sampledTaylorDerivativeWords_readout_mass Γ hn α anchor i a (row α i a)
      v κ ρ (s (k + 1)) hρ (hs (k + 1))
  have hloc (α : A) := hTaylor α anchor hn ψ hψ m ρ hρ
  refine ⟨R, ?_, ?_, ?_⟩
  · have hsplit (j : I) :
        m j • node j = (if witnessEndpointSampledIsQuadraticJet j then m j • node j else 0) +
            rem j • node j := by
      unfold rem
      split_ifs <;> simp
    have hL (j : I) :
        L j • node j = if witnessEndpointSampledIsQuadraticJet j then L j • node j else 0 := by
      by_cases hj : witnessEndpointSampledIsQuadraticJet j
      · rw [ite_eq_left hj]
      · simp only [L, witnessEndpointSampledLocalJet, ite_eq_right hj, zero_smul]
    have hLzero (α : A) (p : Fin 2 → Q[Γ]) (hp : p ≠ 0) : L (J α p) = 0 := by
      have hp' : ¬ ∀ l, (finiteVolumeBBFSiteWordCoordinates Γ (J α p).1 (J α p).2 l).2 = anchor := by
        intro h
        apply hp
        funext l
        have hc' := congrArg Prod.snd (congrFun ((finiteVolumeBBFSiteWordCoordinates Γ 0).apply_symm_apply
          (fun l : Fin 2 => ((α l, JetMultiIndex.zero), anchor + p l))) l)
        exact add_left_cancel (hc'.symm.trans ((h l).trans (add_zero _).symm))
      simp [L, witnessEndpointSampledLocalJet, witnessEndpointSampledAnchorCoefficient, hp']
    simp only [R, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
    rw [show (∑ j : I, m j • node j) =
      (∑ j : I, if witnessEndpointSampledIsQuadraticJet j then m j • node j else 0) +
        ∑ j : I, rem j • node j by simp only [← Finset.sum_add_distrib, ← hsplit]]
    conv in (∑ j, L j • node j) =>
      apply_congr
      · skip
      · rw [hL]
    rw [witnessEndpoint_sampledSum_bilinearIndex Γ hn anchor,
      witnessEndpoint_sampledSum_bilinearIndex Γ hn anchor]
    have hLsum (α : A) : (∑ p : Fin 2 → Q[Γ], L (J α p) • node (J α p)) =
        L (J α 0) • node (J α 0) := by
      rw [Finset.sum_eq_single 0]
      · intro p _ hp
        rw [hLzero α p hp, zero_smul]
      · simp
    have hsort : (∑ j : I, ∑ α : A, ∑ i : Fin 2, ∑ a : Fin 2, b α i a j • node j) =
        ∑ α : A, ∑ i : Fin 2, ∑ a : Fin 2, ∑ j : I, b α i a j • node j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    rw [hsort]
    have hchannel (α : A) :
        (∑ p, m (J α p) • node (J α p)) =
          (∑ p, L (J α p) • node (J α p)) +
          ∑ i : Fin 2, ∑ a : Fin 2, ∑ j : I, b α i a j • node j := by
      rw [hLsum α]
      apply sub_eq_iff_eq_add'.mp
      simp only [node, J, sampledBilinearIndex_node]
      exact (hloc α).1.trans (by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro a _
        exact (hwords α i a).1.symm)
    change ((∑ α : A, ∑ p, m (J α p) • node (J α p)) + ∑ j : I, rem j • node j) = _
    simp only [hchannel, Finset.sum_add_distrib]
    abel
  · intro j hj
    have hrem (hnz : rem j ≠ 0) :
        InfraredBalancedLabels j.2.1 ∧ ¬ witnessEndpointSampledIsQuadraticJet j := by
      unfold rem at hnz
      split_ifs at hnz with h
      · exact (hnz rfl).elim
      · exact ⟨hm j hnz, h⟩
    have hderiv (α : A) (i a : Fin 2) (hnz : b α i a j ≠ 0) :
        InfraredBalancedLabels j.2.1 ∧ ¬ witnessEndpointSampledIsQuadraticJet j := by
      have hLabel : InfraredBalancedLabels α := by
        by_contra hα
        apply hnz
        have hJ (p : Fin 2 → Q[Γ]) : m (J α p) = 0 := by
          apply Classical.byContradiction
          intro hnz'
          apply hα
          have hsupp := hm (J α p) hnz'
          have hαeq : (J α p).2.1 = α := by
            funext l
            exact congrArg (fun y : JetLeg × Q[Γ] => y.1.1)
              (congrFun ((finiteVolumeBBFSiteWordCoordinates Γ 0).apply_symm_apply
                (fun l : Fin 2 => ((α l, JetMultiIndex.zero), anchor + p l))) l)
          rwa [hαeq] at hsupp
        simp [b, witnessEndpointSampledTaylorDerivativeWords, row, witnessEndpointSampledTaylorBilinearRows,
          Function.comp_apply, hJ]
      obtain ⟨_, hd, hα⟩ := (hwords α i a).2.2 j hnz
      exact ⟨hα hLabel, fun h => by rw [h.2] at hd; omega⟩
    by_contra hnz
    apply hj
    have hz₁ : rem j = 0 := Classical.byContradiction fun h => hnz (hrem h)
    have hz₂ (α : A) (i a : Fin 2) : b α i a j = 0 :=
      Classical.byContradiction fun h => hnz (hderiv α i a h)
    simp only [R, hz₁, hz₂, Finset.sum_const_zero, add_zero]
  · let M := ∑ j : I, preMass j * ‖m j‖
    let K := B * (128 / κ ^ 2)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (hpre j) (norm_nonneg _)
    have hremMass (j : I) : mass j * ‖rem j‖ ≤ preMass j * ‖m j‖ := by
      unfold rem
      split_ifs
      · rw [norm_zero, mul_zero]
        exact mul_nonneg (hpre j) (norm_nonneg _)
      · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        let x : Fin (j.1.val + 2 + 1) → Q[Γ] :=
          Fin.cons anchor (fun l => (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2 l).2)
        have hpos : 0 ≤ finiteVolumeJetDiameter Γ x := NNReal.coe_nonneg _
        have hsp : finiteVolumeJetBBFPositionWeight Γ κ (s k / 2) x ≤
            finiteVolumeJetBBFPositionWeight Γ κ (s k) x :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith [hs k]) hpos)) hκ.le)
        unfold mass preMass witnessEndpointSampledRetainedAnchorWeight
          witnessEndpointSampledRetainedPreSpatialWeight
        rw [show s (k + 1) = s k / 2 from infraredScale_succ D.shell k]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsp (inv_nonneg.mpr (sq_nonneg _))) (norm_nonneg _)
    have hderivMass (α : A) (i a : Fin 2) : (∑ j : I, mass j * ‖b α i a j‖) ≤ K * M := by
      refine (hwords α i a).2.1.trans ?_
      have h := (hloc α).2 i a
      let w (p : Fin 2 → Q[Γ]) := finiteVolumeJetBBFPositionWeight Γ κ (s (k + 1)) (Fin.cons 0 p)
      have hw (p) : 0 ≤ w p := Real.exp_nonneg _
      have heq : ENNReal.ofReal (ρ ^ 2 / s (k + 1)) *
          (∑ p, (ENNReal.ofReal (s (k + 1)) * ENNReal.ofReal (w p)) * ‖row α i a p‖ₑ) =
          ENNReal.ofReal (ρ ^ 2 * ∑ p, w p * ‖row α i a p‖) := by
        rw [Finset.mul_sum, ENNReal.ofReal_mul (sq_nonneg ρ),
          ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (hw p) (norm_nonneg _)), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [ENNReal.ofReal_mul (hw p), ofReal_norm]
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (hs _).le)]
        rw [div_mul_cancel₀ _ (hs _).ne']
        exact mul_assoc _ _ _

      rw [← ENNReal.ofReal_mul hK] at h
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hM)).mp (heq.symm.le.trans h)
    have hsum : (∑ j : I, mass j * ‖R j‖) ≤ M +
        ∑ α : A, ∑ i : Fin 2, ∑ a : Fin 2, ∑ j : I, mass j * ‖b α i a j‖ := by
      calc
        _ ≤ ∑ j : I, (preMass j * ‖m j‖ +
            ∑ α : A, ∑ i : Fin 2, ∑ a : Fin 2, mass j * ‖b α i a j‖) := by
          apply Finset.sum_le_sum
          intro j _
          refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hmass j)).trans ?_
          rw [mul_add]
          refine add_le_add (hremMass j) ?_
          change mass j * ‖∑ α : A, ∑ i : Fin 2, ∑ a : Fin 2, b α i a j‖ ≤ _
          calc
            _ ≤ mass j * ∑ α : A, ∑ i : Fin 2, ∑ a : Fin 2, ‖b α i a j‖ :=
              mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _))) (hmass j)
            _ = _ := by simp only [Finset.mul_sum]
        _ = _ := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    refine hsum.trans ?_
    calc
      _ ≤ M + ∑ _ : A, ∑ _ : Fin 2, ∑ _ : Fin 2, K * M :=
        add_le_add le_rfl (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun a _ => hderivMass α i a)
      _ = _ := by
        simp only [A, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, K]
        ring

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The initial phase-weighted jet is controlled
by the incoming anchored mass. Removing it preserves balance and costs
at most twice the incoming mass, before any shell is integrated. -/
theorem witnessEndpoint_sampledInitialJet_and_sub_mass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (anchor : Q[Γ]) (κ ρ s : ℝ) (hκ : 0 ≤ κ)
    (lift : (i : FiniteVolumeBBFSiteWordIndex Γ n) → Fin (i.1.val + 2) → ℤ × ℤ)
    (m : FiniteVolumeBBFSiteWordIndex Γ n → ℂ)
    (hm : ∀ i, m i ≠ 0 → InfraredBalancedLabels i.2.1) :
    let I := FiniteVolumeBBFSiteWordIndex Γ n
    let L := witnessEndpointSampledLocalJet Γ τ anchor lift m
    let mass (f : I → ℂ) := ∑ j, witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor
      (j.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2) * ‖f j‖
    mass L ≤ mass m ∧ mass (m - L) ≤ 2 * mass m ∧
      (∀ i, L i ≠ 0 → InfraredBalancedLabels i.2.1) ∧
      (∀ i, (m - L) i ≠ 0 → InfraredBalancedLabels i.2.1) := by
  intro I L mass
  have hmass : mass L ≤ mass m :=
    witnessEndpoint_sampledLocalJet_mass_le Γ τ hτ anchor κ ρ s hκ lift m
  have hbalanced (i : I) (hi : L i ≠ 0) : InfraredBalancedLabels i.2.1 := by
    by_contra h
    apply hi
    by_cases hq : witnessEndpointSampledIsQuadraticJet i
    · unfold L witnessEndpointSampledLocalJet
      rw [ite_eq_left hq]
      unfold witnessEndpointSampledAnchorCoefficient
      dsimp only
      split_ifs
      · refine Finset.sum_eq_zero fun x _ => ?_
        let y := finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2
        let j : I := ⟨i.1, (finiteVolumeBBFSiteWordCoordinates Γ i.1).symm (fun l => ((y l).1, x l))⟩
        have hj : j.2.1 = i.2.1 := by
          funext l
          exact congrArg (fun z : JetLeg × Q[Γ] => z.1.1) (congrFun
            ((finiteVolumeBBFSiteWordCoordinates Γ i.1).apply_symm_apply (fun l => ((y l).1, x l))) l)
        have hz : m j = 0 := by
          apply Classical.byContradiction
          intro hne
          exact h (hj ▸ hm j hne)
        change m j * _ = _
        rw [hz, zero_mul]
      · rfl
    · exact ite_eq_right hq
  refine ⟨hmass, ?_, hbalanced, ?_⟩
  · calc
      _ ≤ mass m + mass L := by
        unfold mass
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le (m j) (L j)) (by
          unfold witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
          positivity)
      _ ≤ _ := by linarith
  · intro i hi
    by_contra h
    have h₁ : m i = 0 := Classical.byContradiction fun hne => h (hm i hne)
    have h₂ : L i = 0 := Classical.byContradiction fun hne => h (hbalanced i hne)
    exact hi (by simp only [Pi.sub_apply, h₁, h₂, sub_zero])

end TiltedIsing.Impl.Transfer
