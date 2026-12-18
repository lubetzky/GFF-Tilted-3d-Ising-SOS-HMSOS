-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerPinnedDefect
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSummation
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSummation
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import Mathlib.Tactic

/-! # Rooted activity of spatially ordered Taylor remainders

The ordered word has the support and weight of the exterior basis
vector. Its sign has norm one, so the patch estimate can pin the head
of the sorted word with the original constants.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

variable {N : ℕ}

local notation "G" => Fin (2 * taylorJetDim N)

private noncomputable def orderedWordSign (rank : TaylorTrimLeg N → ℕ) (S : Finset G) : ℂ :=
  (((Equiv.Perm.sign (taylorTrimBasisRankPerm rank S) : ℤˣ) : ℤ) : ℂ)

private theorem norm_orderedWordSign (rank : TaylorTrimLeg N → ℕ) (S : Finset G) :
    ‖orderedWordSign rank S‖ = 1 := by
  unfold orderedWordSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign (taylorTrimBasisRankPerm rank S)) with h | h <;> simp [h]

private theorem orderedWord_coord_ne_zero (rank : TaylorTrimLeg N → ℕ) (S : Finset G) :
    (monomialBasis (taylorJetDim N)).repr
      ((taylorTrimOrderedBasisWord rank S).map TaylorTrimLeg.field).prod S ≠ 0 := by
  rw [taylorTrimOrderedBasisWord_prod, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]
  change orderedWordSign rank S ≠ 0
  exact norm_ne_zero_iff.mp (by rw [norm_orderedWordSign]; norm_num)

variable (rank : TaylorTrimLeg N → ℕ)

private theorem orderedWord_support (S : Finset G) :
    taylorWordGridSupport (taylorTrimOrderedBasisWord rank S) = S.image jetPoint := by
  classical
  let word := taylorTrimOrderedBasisWord rank S
  obtain ⟨_, he⟩ := coord_taylorWord_ne_zero_support word S (orderedWord_coord_ne_zero rank S)
  have h := word_support_image word id
  rw [he] at h
  simpa [Function.comp_def, word] using h.symm

private theorem orderedWord_weight (L : ℝ) (k : ℕ) (κ ρ : ℝ) (S : Finset G) :
    wordWeight L k κ ρ (taylorTrimOrderedBasisWord rank S) = monomialWeight L k κ ρ S :=
  (wordWeight_eq L k κ ρ _ S (orderedWord_coord_ne_zero rank S)).symm

private theorem norm_mul_orderedWordSign (u : ℂ) (S : Finset G) :
    ‖u * orderedWordSign rank S‖ = ‖u‖ := by rw [norm_mul, norm_orderedWordSign, mul_one]

private noncomputable def orderedAnchor (x : Fin N × Fin N) (S : Finset G) : Fin N × Fin N :=
  ((taylorTrimOrderedBasisWord rank S).head?.map TaylorTrimLeg.point).getD x

private noncomputable def orderedSupport (x : Fin N × Fin N) (S : Finset G) :
    Finset (Fin N × Fin N) := insert (orderedAnchor rank x S) (S.image jetPoint)

private theorem orderedSupport_eq (x : Fin N × Fin N) (S : Finset G) (hS : S ≠ ∅) :
    orderedSupport rank x S = S.image jetPoint := by
  apply Finset.insert_eq_of_mem
  have hn : taylorTrimOrderedBasisWord rank S ≠ [] := by
    intro he
    have hl := congrArg List.length he
    exact hS (Finset.card_eq_zero.mp (by simpa only [taylorTrimOrderedBasisWord, List.length_ofFn, List.length_nil] using hl))
  rw [← orderedWord_support rank]
  obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hn
  simp [orderedAnchor, hbs, taylorWordGridSupport]

private theorem sum_orderedPatchMass_le (L : ℝ) (k : ℕ) (κ : ℝ) {ρ K : ℝ}
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (Y : Algebra (taylorJetDim N)) (δ : ℝ)
    (hY : ∀ g, mass L k κ ρ Y g ≤ δ) (x y : Fin N × Fin N) :
    (∑ S ∈ Finset.univ.filter (fun S => y ∈ orderedSupport rank x S),
      patchMass L k κ ρ K ((monomialBasis (taylorJetDim N)).repr Y S) S) ≤
        (9 * K * Fintype.card (Bool × (ℤˣ × TaylorJetOrder))) * δ := by
  classical
  let u (S : Finset G) := (monomialBasis (taylorJetDim N)).repr Y S
  have h :
      (∑ S ∈ Finset.univ.filter (fun S => y ∈ orderedSupport rank x S), patchMass L k κ ρ K (u S) S) =
        (9 * K) * ∑ S ∈ Finset.univ.filter (fun S : Finset G => y ∈ S.image jetPoint),
          basisMass L k κ ρ (u S) S := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst S
      simp [patchMass]
    · simp only [orderedSupport_eq rank x S hS, patchMass, hS, ite_false]
  change (∑ S ∈ Finset.univ.filter (fun S => y ∈ orderedSupport rank x S),
    patchMass L k κ ρ K (u S) S) ≤ _
  rw [h, mul_assoc (9 * K) _ δ]
  exact mul_le_mul_of_nonneg_left (sum_pinned_grid_mass_le L k κ hρ Y δ hY y)
    (show 0 ≤ 9 * K by positivity)

private noncomputable def orderedPatchCost (L : ℝ) (k : ℕ) (κ ρ K : ℝ) (u : ℂ)
    (x : Fin N × Fin N) (S : Finset G) (j : Fin N × Fin N) : ℝ :=
  let ℓ := L / (2 : ℝ) ^ (k+1)
  patchMass L k κ ρ K u S * taylorAnchorKernel (κ / 16) ℓ N (samplePoint ℓ N (orderedAnchor rank x S)) j

private theorem ordered_remainder_mass_le (c0 L : ℝ) (hL : 0 < L) (k : ℕ) {κ ρ K : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (u : ℂ) (S : Finset G) (g : G)
    (hterm : ∀ ps, taylorTrimPatches (taylorTrimOrderedBasisWord rank S) = some ps →
      ∀ p ∈ ps, ∀ j i, ‖ζ⁻¹ ^ ((p.word j i).length / 2) * (u * patchScalar c0 L k p j i)‖ *
        wordWeight L (k+1) κ ρ (p.word j i) ≤
        K * (‖u‖ * wordWeight L k κ (7 * ρ / 8) (taylorTrimOrderedBasisWord rank S)) *
          taylorAnchorKernel (κ / 16) (L / 2^(k+1)) N
            (samplePoint (L / 2^(k+1)) N p.anchor.point) j) :
    let x := jetPoint g
    mass L (k+1) κ ρ (siteRescaleEven ζ⁻¹ (u • (taylorTrimWord c0 L k (taylorTrimOrderedBasisWord rank S)).2)) g ≤
      4 * (if g ∈ S then basisMass L k κ (7 * ρ / 8) u S else 0) +
        ∑ j, if x ∈ orderedSupport rank x S ∨ j = x then orderedPatchCost rank L k κ (7 * ρ / 8) K u x S j else 0 := by
  classical
  dsimp only
  let x := jetPoint g
  let w := taylorTrimOrderedBasisWord rank S
  have hρ' : 0 ≤ 7 * ρ / 8 := by positivity
  rw [taylorTrimWord_remainder_eq_patches]
  cases hp : taylorTrimPatches w with
  | none =>
    change mass L (k+1) κ ρ
      (siteRescaleEven ζ⁻¹ (u • ((taylorTrimOrderedBasisWord rank S).map TaylorTrimLeg.field).prod)) g ≤ _
    rw [taylorTrimOrderedBasisWord_prod, smul_smul]
    change mass L (k+1) κ ρ (siteRescaleEven ζ⁻¹ ((u * orderedWordSign rank S) • monomialBasis _ S)) g ≤ _
    have hm := mass_rescale_basis_le L hL k κ ρ hκ hρ ζ hζ (u * orderedWordSign rank S) S g
    simp only [basisMass, norm_mul_orderedWordSign rank] at hm
    apply hm.trans
    apply le_add_of_nonneg_right
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact mul_nonneg (patchMass_nonneg L k κ hρ' hK u S) (by unfold taylorAnchorKernel; positivity)
    · exact le_rfl
  | some ps =>
    by_cases hS : S = ∅
    · subst S
      have hw : w = [] := by simp [w, taylorTrimOrderedBasisWord]
      rw [hw] at hp
      simp [taylorTrimPatches] at hp
      subst ps
      change mass L (k+1) κ ρ (siteRescaleEven ζ⁻¹ (u • (List.nil : List (Algebra (taylorJetDim N))).sum)) g ≤ _
      simp [mass, orderedPatchCost, patchMass]
    · have hb := patchList_mass_le c0 L k κ hρ ζ u g w ps hp (orderedAnchor rank x S)
        (fun p hp' => by
          have hh := patch_anchor_eq_head (taylorTrimPatch_support w ps hp p hp' x 0).1
          simp only [orderedAnchor, ← show w = taylorTrimOrderedBasisWord rank S from rfl, hh,
            Option.getD_some]) K hK (hterm ps hp)
      have hs : taylorWordGridSupport w = orderedSupport rank x S :=
        (orderedWord_support rank S).trans (orderedSupport_eq rank x S hS).symm
      rw [hs, show wordWeight L k κ (7 * ρ / 8) w = _ from orderedWord_weight rank _ _ _ _ S] at hb
      apply hb.trans
      simp only [orderedPatchCost, patchMass, hS, ite_false, basisMass]
      apply le_add_of_nonneg_left
      split_ifs
      · exact mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (monomialWeight_nonneg _ _ _ hρ' _))
      · norm_num

/-- The full signed Taylor remainder is bounded in the next-shell
rooted diameter norm, uniformly in the shell, period and grid size.
The smaller input valence base reserves room for field transport. -/
theorem taylorJetDiameterPhysicalActivity_trimOrdered_le (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
        ∀ {N : ℕ} (rank : TaylorTrimLeg N → ℕ), 0 < N → (L / (2 : ℝ)^(k+1)) / N ≤ H →
        ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        ∀ (Y : Algebra (taylorJetDim N)) (δ : ℝ), 0 ≤ δ →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) Y g ≤ ENNReal.ofReal δ) →
        ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
          (siteRescaleEven ζ⁻¹ (taylorTrimLinearOrdered c0 L k rank false Y)) g ≤ ENNReal.ofReal (B * δ) := by
  classical
  obtain ⟨κmax, hκmax, hterm⟩ := patch_activity_bound c0 hc
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨K, hK, hterm⟩ := hterm κ hκ
  obtain ⟨C, hC, hpinned⟩ := sum_pinned_taylorAnchorKernel_le
    (a := κ / 16) (by linarith [hκ.1]) hH
  let D : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  refine ⟨4 + (9 * K * D) * C, by dsimp [D]; positivity, ?_⟩
  intro k L hL N rank hN hm ρ hρ ζ hζ Y δ hδ hY g
  have hL' : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  have hρ' : 0 ≤ 7 * ρ / 8 := by positivity
  have hmass (p : Fin (2 * taylorJetDim N)) : mass L k κ (7 * ρ / 8) Y p ≤ δ :=
    (ENNReal.ofReal_le_ofReal_iff hδ).mp ((ofReal_mass L k κ hρ' Y p).trans_le (hY p))
  rw [← ofReal_mass _ _ _ hρ]
  apply ENNReal.ofReal_le_ofReal
  let x := jetPoint g
  let u (S : Finset (Fin (2 * taylorJetDim N))) := (monomialBasis (taylorJetDim N)).repr Y S
  let A (S : Finset (Fin (2 * taylorJetDim N))) := basisMass L k κ (7 * ρ / 8) (u S) S
  let cost (S : Finset (Fin (2 * taylorJetDim N))) := orderedPatchCost rank L k κ (7 * ρ / 8) K (u S) x S
  have hpatchsum := hpinned (ℓ := L / (2 : ℝ)^(k+1)) (by positivity) hN hm
    (orderedSupport rank x) (orderedAnchor rank x) (fun S => Finset.mem_insert_self _ _)
    (fun S => patchMass L k κ (7 * ρ / 8) K (u S) S)
    (fun S => patchMass_nonneg L k κ hρ' hK.le (u S) S)
    cost ((9 * K * D) * δ) (sum_orderedPatchMass_le rank L k κ hρ' hK.le Y δ hmass x) (fun _ _ => le_rfl) x
  let rem (S : Finset (Fin (2 * taylorJetDim N))) :=
    siteRescaleEven ζ⁻¹ ((u S * orderedWordSign rank S) • (taylorTrimWord c0 L k (taylorTrimOrderedBasisWord rank S)).2)
  have hy : siteRescaleEven ζ⁻¹ (taylorTrimLinearOrdered c0 L k rank false Y) = ∑ S, rem S := by
    conv_lhs => rw [← (monomialBasis (taylorJetDim N)).sum_repr Y]
    simp only [map_sum, map_smul, taylorTrimLinearOrdered, Module.Basis.constr_basis, Bool.false_eq_true,
      ite_false, u, rem, orderedWordSign, mul_smul]
  rw [hy]
  calc
    _ ≤ ∑ S, (4 * (if g ∈ S then A S else 0) + ∑ j, if x ∈ orderedSupport rank x S ∨ j = x
        then cost S j else 0) := by
      apply (mass_sum_le _ _ _ _ _ hρ _).trans
      refine Finset.sum_le_sum fun S _ => ?_
      have hm := ordered_remainder_mass_le rank c0 L hL' k hκ.1.le hρ hK.le ζ hζ
        (u S * orderedWordSign rank S) S g
        (fun ps hp p hp' j i => hterm k hL hN (taylorTrimOrderedBasisWord rank S) ps hp p hp' j i
          (u S * orderedWordSign rank S) ζ hζ ρ hρ)
      simpa only [rem, A, cost, orderedPatchCost, patchMass, basisMass,
        norm_mul_orderedWordSign rank] using hm
    _ = 4 * mass L k κ (7 * ρ / 8) Y g +
        ∑ S, ∑ j, if x ∈ orderedSupport rank x S ∨ j = x then cost S j else 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass, Finset.sum_filter]
      rfl
    _ ≤ _ := by
      have hh := add_le_add (mul_le_mul_of_nonneg_left (hmass g) (by norm_num : (0 : ℝ) ≤ 4)) hpatchsum
      linarith only [hh]

/-- The inverse-square sampler defect summed over ordered basis supports.
The input is controlled by the rooted activity on the original shell. -/
private theorem ordered_pinned_scaled_defect_le
    (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax, ∃ B : ℝ, 0 < B ∧
      ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ k : ℕ,
        1 ≤ L / (2 : ℝ)^k → (L / (2 : ℝ)^k) / N ≤ H →
        ∀ (rank : TaylorTrimLeg N → ℕ) (x : Fin N × Fin N)
        (ρ : ℝ), 0 ≤ ρ → ∀ (Y : Algebra (taylorJetDim N)) (δ : ℝ),
        (∀ g, mass L k κ ρ Y g ≤ δ) →
        ∀ (y : Finset (Fin (2 * taylorJetDim N)) → ℝ × ℝ)
        (X : Finset (Fin (2 * taylorJetDim N)) →
          Set (AddCircle (L / (2 : ℝ)^k) × AddCircle (L / (2 : ℝ)^k)))
        (R : Finset (Fin (2 * taylorJetDim N)) → TaylorReplacement)
        (plus : Finset (Fin (2 * taylorJetDim N)) → Bool)
        (r : Finset (Fin (2 * taylorJetDim N)) → ℕ),
        (∀ S, Bornology.IsBounded (X S)) →
        (∀ S, taylorTorusPoint (L / (2 : ℝ)^k)
          (samplePoint (L / (2 : ℝ)^k) N (orderedAnchor rank x S)) ∈ X S) →
        (∀ S, taylorTorusPoint (L / (2 : ℝ)^k) (y S) ∈ X S) →
        (∀ S, r S ≤ 2) → ∀ g,
        let ℓ := L / (2 : ℝ)^k
        let d := fun S => nearestTaylorDisplacement ℓ (y S - samplePoint ℓ N (orderedAnchor rank x S))
        (∑ S, ∑ j, if g ∈ orderedSupport rank x S ∨ j = g then
          patchMass L k κ ρ 1 ((monomialBasis (taylorJetDim N)).repr Y S) S *
          (Real.exp (κ * Real.sqrt (Metric.diam (X S))))⁻¹ *
          (‖d S‖ / 2)^r S * Real.exp (κ * Real.sqrt
            (Metric.diam (insert (taylorTorusPoint ℓ (samplePoint ℓ N j)) (X S)) / 2)) *
          ‖(R S).row c0 L N k (plus S) ((2 : ℝ)^k • samplePoint ℓ N (orderedAnchor rank x S)) ((2 : ℝ)^k • d S) j -
            (((ℓ / N)^2 : ℝ) : ℂ) * (R S).signedPlanarAverage c0 ℓ
              (if plus S then samplePoint ℓ N (orderedAnchor rank x S) - samplePoint ℓ N j else samplePoint ℓ N j - samplePoint ℓ N (orderedAnchor rank x S))
              (if plus S then d S else -d S)‖ else 0) ≤ δ * (B / ℓ^2) := by
  classical
  obtain ⟨κmax, hmax, hb⟩ := TaylorReplacement.sum_pinned_scaled_defect_le c0 hc H hH
  refine ⟨κmax, hmax, ?_⟩
  intro κ hκ
  obtain ⟨B, hB, hb⟩ := hb κ hκ
  let D : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  refine ⟨(9 * D) * B, by dsimp [D]; positivity, ?_⟩
  intro L hL N hN k hℓ hm rank x ρ hρ Y δ hY y X R plus r hX hx hy hr g
  have hs := hb hL hN k hℓ hm (orderedSupport rank x) (orderedAnchor rank x)
    (fun S => Finset.mem_insert_self _ _)
    (fun S => patchMass L k κ ρ 1 ((monomialBasis (taylorJetDim N)).repr Y S) S)
    (fun S => patchMass_nonneg L k κ hρ (by norm_num) _ S)
    ((9 * D) * δ)
    (by simpa only [mul_one] using
      (sum_orderedPatchMass_le rank L k κ (K := 1) hρ (by norm_num) Y δ hY x))
    y X R plus r hX hx hy hr g
  dsimp only at hs ⊢
  calc
    _ ≤ ((9 * D) * δ) * (B / (L / (2 : ℝ)^k)^2) := hs
    _ = δ * ((9 * D * B) / (L / (2 : ℝ)^k)^2) := by ring

/-- A Taylor-trimmed word produces at most three sampled patches. -/
theorem taylorTrimPatches_length_le_three {N : ℕ} (word : List (TaylorTrimLeg N))
    (ps : List (TaylorTrimPatch N)) (h : taylorTrimPatches word = some ps) :
    ps.length ≤ 3 := by
  match word with
  | [] =>
    simp only [taylorTrimPatches, Option.some.injEq] at h
    subst ps
    simp
  | [_] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [taylorTrimPatches] at h
  | [a, b] =>
    simp only [taylorTrimPatches] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;>
      first | contradiction | (subst ps; simp)
  | [a, b, c, d] =>
    simp only [taylorTrimPatches] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;>
      first | contradiction | (subst ps; simp)

end TiltedIsing.Impl.Reference.GMT20Parameters
