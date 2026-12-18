-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedWord

/-! # The mixed lift identity on the gauged shell pairing -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Restrict the positive lifted-history mass to one quotient word and
drop the decay weights, which are each at least one. -/
theorem sourcedTreeInput_summable_of_liftedMass
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hmass : Summable (fun v : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
      ∑ h, sourcedLiftedHistoryMass a h g K e κ s v))
    (w : Fin (q + q + n) → JetLeg × Q[Γ])
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    Summable (fun v : SourcedWordFiber Γ w =>
      ‖jetKernelOneStepInputProduct a K v.val * sourcedTreeLines a g h v.val‖) := by
  have hm := (hmass.comp_injective
    (Subtype.val_injective : Function.Injective (Subtype.val : SourcedWordFiber Γ w → _))).mul_left (s ^ 2)
  refine hm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
  let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  have hnonneg (u : H) : 0 ≤ sourcedLiftedHistoryMass a u g K e κ s v.val := by
    unfold sourcedLiftedHistoryMass jetKernelOneStepHistoryLineWeight jetKernelOneStepLineWeight
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (s := Finset.univ) (f := fun u : H =>
      sourcedLiftedHistoryMass a u g K e κ s v.val) (fun u _ => hnonneg u) (Finset.mem_univ h))
    (by positivity))
  rw [sourcedLiftedHistoryMass_eq_root_area a h g K e κ s hs v.val, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul, norm_mul]
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_mul_of_one_le_of_one_le <;> apply Finset.one_le_prod₀ <;> intro i _ <;>
    apply Real.one_le_exp_iff.mpr <;> exact mul_nonneg hκ (Real.sqrt_nonneg _)

/-- The exact mixed-lift shell identity with the physical shell pairing.
The absolute planar majorant and relative or absolute input row sums are
the inputs of the signed Fubini argument. -/
theorem sourceRGShellBounds_mixedDatum_sub_periodized_eq_scoreSum_of_input_of_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (Kq : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (root : Fin (r + 1)) {m : Fin (r + 1) → ℕ}
    (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ) (hroot : m root ≠ 0)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (htranslate : ∀ i, m i = 0 → ∀ β y t, K i β (fun j => y j + t) = K i β y)
    (hbulk : ∀ i, m i = 0 → ∀ β (u : Fin (a.words i).length → Q[Γ]),
      let Y := {y : Fin (a.words i).length → ℤ × ℤ //
        y (pivot i) = 0 ∧ ∀ j, (y j : Q[Γ]) = u j - u (pivot i)}
      Summable (fun y : Y => ‖K i β y.val‖) ∧
        HasSum (fun y : Y => K i β y.val) (Kq i β u))
    (hsource : ∀ i, m i ≠ 0 → ∀ β (u : Fin (a.words i).length → Q[Γ]),
      let Y := {y : Fin (a.words i).length → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = u j}
      Summable (fun y : Y => ‖K i β y.val‖) ∧
        HasSum (fun y : Y => K i β y.val) (Kq i β u))
    (hκ : 0 ≤ κ) (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :
    let s := infraredScale D.shell k
    let F := fun l m : JetLeg => fun x : ℤ × ℤ => τ (infraredLabelFlavor l.1) x *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)
    let G := fun l m : JetLeg × (ℤ × ℤ) => F l.1 m.1 (l.2 - m.2)
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (Summable (fun v : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
      ∑ h, sourcedLiftedHistoryMass a h G K e κ s v)) →
    jetKernelOneStepNormalizedContraction a J Kq α x -
      (∑' y : {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val) =
      jetKernelOneStepDatumNormalization a *
        (∑ z : Fin (q + q) → JetLeg × Q[Γ],
          ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
            sourcedMixedWordScore Γ a K G root m (jetKernelOneStepCovariance J z) v.val) := by
  intro s F G J hmass
  let B (z : Fin (q + q) → JetLeg × Q[Γ])
      (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) : ℝ :=
    ∏ i : Fin h.1.val.toList.length,
      ∑' y : ℤ × ℤ, ‖F (z (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i))).1
        (z (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i))).1 y‖
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  refine sourcedMixedContraction_sub_periodized_eq_scoreSum_of_tree Γ a heven K Kq G J
    root m hroot pivot htranslate α x B
    (fun z => sourcedMixedInputProduct_hasSum_of_rows Γ a K Kq m pivot htranslate
      hbulk hsource (Fin.append z (fun i => (α i, x i)))) (fun z h v => ?_)
    (fun z h => sourcedTreeInput_summable_of_liftedMass Γ a G K e κ s hκ hs hmass
      (Fin.append z (fun i => (α i, x i))) h)
    (fun z h v => sourceRGShellBounds_sourcedResidualIntegral_le_one τ hτ D k κ c₁ cΓ cGram
      g hg hcost a h v.val)
  obtain ⟨h1, h2, h3⟩ :=
    sourceRGShellBounds_selectedTree_hasSum Γ τ hτ D k κ c₁ cΓ cGram g hm hg a h root v.val
  have hlab (j : Fin (q + q)) : (v.val (Fin.castAdd n j)).1 = (z j).1 := by
    have := congrArg Prod.fst (congrFun v.property (Fin.castAdd n j))
    simpa only [Function.comp_apply, Fin.append_left] using this
  have hz : (fun i => ((v.val (Fin.castAdd n i)).1, ((v.val (Fin.castAdd n i)).2 : Q[Γ]))) =
      z := by
    funext i
    simpa only [Function.comp_apply, Fin.append_left] using
      congrFun v.property (Fin.castAdd n i)
  refine ⟨h1, ?_, ?_⟩
  · have e : contractionCovarianceProduct (jetKernelOneStepCovariance J z) h.2.val =
        contractionCovarianceProduct (jetKernelOneStepCovariance J
          (fun i => ((v.val (Fin.castAdd n i)).1, ((v.val (Fin.castAdd n i)).2 : Q[Γ]))))
          h.2.val := by
      rw [hz]
    rw [e]
    exact h2
  · refine h3.trans (le_of_eq ?_)
    simp only [B, hlab, F, s]

/-- The lifted unit contraction periodizes the physical unit contraction
on all retained legs. Internal character factors cancel against the
covariance and only the representative phases of retained legs survive. -/
theorem sourcedUnitContraction_periodized_eq_gauged_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) (D : AdaptedInfraredCutoffData)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w y, ‖τ w y‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (s cGram : ℝ) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let H := jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
    let F := jetKernelOneStepNormalizedContraction a H K α
    let Kg := fun i β y => (∏ j, χ (β j) (y j)) * K i β y
    Summable (fun y => ‖F y‖) →
    (∑' y : {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
      jetKernelOneStepNormalizedContraction a (finiteVolumeBBFLiftedUnitPairing D τ g s cGram)
        Kg α y.val) =
      (∏ i, finiteVolumeBBFLegGauge Γ τ (α i).1 (x i)) *
        finiteVolumeRelativePeriodization Γ
          (fun i => (χ (α i)).compAddMonoidHom Γ.subtype) F x := by
  intro χ H F Kg hF
  have hχ (l : JetLeg) (y : ℤ × ℤ) : ‖χ l y‖ = 1 := by
    unfold χ
    split_ifs <;> simp [AddChar.inv_apply', hτ]
  have hG : finiteVolumeBBFLiftedUnitPairing D τ g s cGram =
      fun l m => (χ l.1 l.2)⁻¹ * (χ m.1 m.2)⁻¹ * H l m := by
    funext l m
    let w := infraredLabelFlavor l.1.1
    let w' := infraredLabelFlavor m.1.1
    let δ := l.2 - m.2
    have htrans : H (l.1, δ) (m.1, 0) = H l m := by
      unfold H jetKernelOneStepUnitPairing jetKernelOneStepJetPairing
      have ht := (sourceRGShellPairing D g).translate (-m.2) l m
      rw [← ht]
      simp only [δ, sub_eq_add_neg, add_neg_cancel]
    change τ w δ * H (l.1, δ) (m.1, 0) = _
    rw [htrans]
    by_cases h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧ w = w'
    · have hm : ¬ m.1.1.val % 2 = 0 := by omega
      have hχl : χ l.1 l.2 = (τ w l.2)⁻¹ := by simp only [χ, ite_eq_left h.1, AddChar.inv_apply', w]
      have hχm : χ m.1 m.2 = τ w m.2 := by simp only [χ, ite_eq_right hm, h.2.2, w']
      have hδ : τ w δ = τ w l.2 * (τ w m.2)⁻¹ := by
        simp only [δ, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
      rw [hχl, hχm, hδ, inv_inv]
    · have h0 : (sourceRGShellPairing D g).value l m = 0 := by
        unfold sourceRGShellPairing jetKernelOneStepShellPairingData jetKernelOneStepShellPairing
        exact ite_eq_right h
      simp only [H, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, h0, mul_zero]
  rw [hG]
  have hout := (sourcedNormalizedContraction_gauged_lifts_hasSum Γ a heven H K χ hχ α x hF).tsum_eq
  refine hout.trans ?_
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : (α i).1.val % 2 = 0 <;>
    simp only [χ, finiteVolumeBBFLegGauge, hi, ite_true, ite_false, AddChar.inv_apply']

end TiltedIsing.Impl.RG
