-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedSummation
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedSummation
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSummation
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedCarry
import Mathlib.Tactic

/-! # Absolute order mass under Taylor localization -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

private theorem ofReal_mass_smul {N : ℕ} (L : ℝ) (k : ℕ) (κ ρ : ℝ)
    (Y : Algebra (taylorJetDim N)) (a : ℂ) (g : Fin (2*taylorJetDim N)) :
    ENNReal.ofReal (mass L k κ ρ (a • Y) g) =
      ENNReal.ofReal ‖a‖ * ENNReal.ofReal (mass L k κ ρ Y g) := by
  unfold mass
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, mul_assoc,
    ← Finset.mul_sum, ENNReal.ofReal_mul (norm_nonneg _)]

private theorem tsum_ofReal_mass_map_le {N : ℕ} (L : ℝ) (k : ℕ) (κ ρ : ℝ)
    (hρ : 0 ≤ ρ) (Y : ℕ → Algebra (taylorJetDim N)) (M : Algebra (taylorJetDim N))
    (F : Algebra (taylorJetDim N) →ₗ[ℂ] Algebra (taylorJetDim N))
    (hM : ∀ S, (∑' n, ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr (Y n) S‖) ≤
      ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr M S‖)
    (g : Fin (2*taylorJetDim N)) :
    (∑' n, ENNReal.ofReal (mass L k κ ρ (F (Y n)) g)) ≤
      ∑ S, ENNReal.ofReal (mass L k κ ρ
        (F ((monomialBasis (taylorJetDim N)).repr M S • monomialBasis (taylorJetDim N) S)) g) := by
  let B := monomialBasis (taylorJetDim N)
  let m (Z : Algebra (taylorJetDim N)) := ENNReal.ofReal (mass L k κ ρ Z g)
  have hstep n : m (F (Y n)) ≤ ∑ S, ENNReal.ofReal ‖B.repr (Y n) S‖ * m (F (B S)) := by
    conv_lhs => rw [← B.sum_repr (Y n)]
    rw [map_sum]
    simp only [map_smul]
    refine (ENNReal.ofReal_le_ofReal (mass_sum_le _ _ L k κ hρ g)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => by
      unfold mass
      exact Finset.sum_nonneg fun T _ => mul_nonneg (norm_nonneg _)
        (monomialWeight_nonneg L k κ hρ T))]
    exact Finset.sum_congr rfl fun S _ => ofReal_mass_smul L k κ ρ (F (B S)) _ g
  refine (ENNReal.tsum_le_tsum hstep).trans ?_
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp_rw [ENNReal.tsum_mul_right, map_smul, ofReal_mass_smul]
  exact Finset.sum_le_sum fun S _ => mul_le_mul' (hM S) le_rfl

/-- The spatial Taylor remainder bounds the positive sum over endpoint
orders by the same patch estimate on an incoming support majorant. -/
theorem taylorJetDiameterPhysicalActivity_trimOrdered_mass_le (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
        ∀ {N : ℕ} (rank : TaylorTrimLeg N → ℕ), 0 < N → (L / (2 : ℝ)^(k+1)) / N ≤ H →
        ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        ∀ (Y : ℕ → Algebra (taylorJetDim N)) (M : Algebra (taylorJetDim N)),
          (∀ S, (∑' n, ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr (Y n) S‖) ≤
            ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr M S‖) →
          ∀ (δ : ℝ), 0 ≤ δ →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) M g ≤ ENNReal.ofReal δ) →
        ∀ g, (∑' n, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
          (siteRescaleEven ζ⁻¹ (taylorTrimLinearOrdered c0 L k rank false (Y n))) g) ≤
            ENNReal.ofReal (B * δ) := by
  classical
  obtain ⟨κmax, hκmax, hterm⟩ := patch_activity_bound c0 hc
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨K, hK, hterm⟩ := hterm κ hκ
  obtain ⟨C, hC, hpinned⟩ := sum_pinned_taylorAnchorKernel_le
    (a := κ / 16) (by linarith [hκ.1]) hH
  let D : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  refine ⟨4 + (9 * K * D) * C, by dsimp [D]; positivity, ?_⟩
  intro k L hL N rank hN hm ρ hρ ζ hζ Y M hM δ hδ hY g
  have hL' : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  have hρ' : 0 ≤ 7 * ρ / 8 := by positivity
  have hmass (p : Fin (2 * taylorJetDim N)) : mass L k κ (7 * ρ / 8) M p ≤ δ :=
    (ENNReal.ofReal_le_ofReal_iff hδ).mp ((ofReal_mass L k κ hρ' M p).trans_le (hY p))

  let x := jetPoint g
  let u (S : Finset (Fin (2 * taylorJetDim N))) := (monomialBasis (taylorJetDim N)).repr M S
  let A (S : Finset (Fin (2 * taylorJetDim N))) := basisMass L k κ (7 * ρ / 8) (u S) S
  let cost (S : Finset (Fin (2 * taylorJetDim N))) := orderedPatchCost rank L k κ (7 * ρ / 8) K (u S) x S
  have hpatchsum := hpinned (ℓ := L / (2 : ℝ)^(k+1)) (by positivity) hN hm
    (orderedSupport rank x) (orderedAnchor rank x) (fun S => Finset.mem_insert_self _ _)
    (fun S => patchMass L k κ (7 * ρ / 8) K (u S) S)
    (fun S => patchMass_nonneg L k κ hρ' hK.le (u S) S)
    cost ((9 * K * D) * δ) (sum_orderedPatchMass_le rank L k κ hρ' hK.le M δ hmass x) (fun _ _ => le_rfl) x
  let rem (S : Finset (Fin (2 * taylorJetDim N))) :=
    siteRescaleEven ζ⁻¹ ((u S * orderedWordSign rank S) • (taylorTrimWord c0 L k (taylorTrimOrderedBasisWord rank S)).2)
  let F := (siteRescaleEven ζ⁻¹).comp (taylorTrimLinearOrdered c0 L k rank false)
  simp_rw [← ofReal_mass L (k+1) κ hρ]
  refine (tsum_ofReal_mass_map_le L (k+1) κ ρ hρ Y M F hM g).trans ?_
  have hFm (S : Finset (Fin (2*taylorJetDim N))) :
      F ((monomialBasis (taylorJetDim N)).repr M S • monomialBasis (taylorJetDim N) S) = rem S := by
    simp only [F, LinearMap.comp_apply, map_smul, taylorTrimLinearOrdered, Module.Basis.constr_basis,
      Bool.false_eq_true, ite_false, rem, u, orderedWordSign, mul_smul]
  simp only [hFm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => by
    unfold mass
    exact Finset.sum_nonneg fun T _ => mul_nonneg (norm_nonneg _)
      (monomialWeight_nonneg L (k+1) κ hρ T))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ S, (4 * (if g ∈ S then A S else 0) + ∑ j, if x ∈ orderedSupport rank x S ∨ j = x
        then cost S j else 0) := by
      refine Finset.sum_le_sum fun S _ => ?_
      have hm := ordered_remainder_mass_le rank c0 L hL' k hκ.1.le hρ hK.le ζ hζ
        (u S * orderedWordSign rank S) S g
        (fun ps hp p hp' j i => hterm k hL hN (taylorTrimOrderedBasisWord rank S) ps hp p hp' j i
          (u S * orderedWordSign rank S) ζ hζ ρ hρ)
      simpa only [rem, A, cost, orderedPatchCost, patchMass, basisMass,
        norm_mul_orderedWordSign rank] using hm
    _ = 4 * mass L k κ (7 * ρ / 8) M g +
        ∑ S, ∑ j, if x ∈ orderedSupport rank x S ∨ j = x then cost S j else 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass, Finset.sum_filter]
      rfl
    _ ≤ _ := by
      have hh := add_le_add (mul_le_mul_of_nonneg_left (hmass g) (by norm_num : (0 : ℝ) ≤ 4)) hpatchsum
      linarith only [hh]

/-- The positive moments of the nonempty supports can be represented by one
polynomial with exactly the summed rooted activity. -/
theorem taylorOrderSupportMass_of_activity {N : ℕ} (L : ℝ) (k : ℕ) (κ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (Y : ℕ → Algebra (taylorJetDim N)) {D : ℝ≥0∞}
    (hD : D ≠ ⊤)
    (hY : ∀ g, (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (Y n) g) ≤ D) :
    ∃ M : Algebra (taylorJetDim N),
      (monomialBasis (taylorJetDim N)).repr M ∅ = 0 ∧
      (∀ S : Finset (Fin (2*taylorJetDim N)), S.Nonempty →
        (∑' n, ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr (Y n) S‖) =
          ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr M S‖) ∧
      ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ M g =
        ∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (Y n) g := by
  classical
  let B := monomialBasis (taylorJetDim N)
  let G := Fin (2*taylorJetDim N)
  let c (X : Algebra (taylorJetDim N)) (S : Finset G) := ENNReal.ofReal ‖B.repr X S‖
  let m (S : Finset G) := ∑' n, c (Y n) S
  let w (S : Finset G) := ENNReal.ofReal (monomialWeight L k κ ρ S)
  have hw S : w S ≠ 0 := by
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    unfold monomialWeight
    positivity
  have ha (X : Algebra (taylorJetDim N)) (g : G) :
      taylorJetDiameterPhysicalActivity L N k κ ρ X g =
        ∑ S ∈ Finset.univ.filter (fun S : Finset G => g ∈ S), c X S * w S := by
    rw [← ofReal_mass L k κ hρ.le]
    unfold mass
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => mul_nonneg (norm_nonneg _)
      (monomialWeight_nonneg L k κ hρ.le S))]
    simp only [c, w, B, ENNReal.ofReal_mul (norm_nonneg _)]
    rfl
  have hs (g : G) :
      (∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (Y n) g) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset G => g ∈ S), m S * w S := by
    simp only [ha, ← ENNReal.tsum_mul_right, m]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  have hfin (S : Finset G) (hS : S.Nonempty) : m S ≠ ⊤ := by
    obtain ⟨g,hg⟩ := hS
    have hle := (Finset.single_le_sum
      (f := fun T : Finset G => m T * w T) (fun _ _ => bot_le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ S,hg⟩)).trans ((hs g).symm.trans_le (hY g))
    intro ht
    exact hD (top_le_iff.mp (by simpa only [ht, ENNReal.top_mul (hw S)] using hle))
  let M := B.equivFun.symm (fun S : Finset G => if S.Nonempty then ((m S).toReal : ℂ) else 0)
  have hM (S : Finset G) : B.repr M S = if S.Nonempty then ((m S).toReal : ℂ) else 0 := by
    rw [← Module.Basis.equivFun_apply]
    exact congrFun (B.equivFun.apply_symm_apply _) S
  have hm (S : Finset G) (hS : S.Nonempty) : c M S = m S := by
    simp only [c, hM, ite_eq_left hS, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hfin S hS)]
  refine ⟨M, ?_, fun S hS => (hm S hS).symm, ?_⟩
  · change B.repr M ∅ = 0
    rw [hM]
    simp
  intro g
  rw [ha, hs]
  exact Finset.sum_congr rfl fun S hS => congrArg (· * w S)
    (hm S ⟨g,(Finset.mem_filter.mp hS).2⟩)

/-- Localization removes the vacuum before applying the absolute order bound.
Only the controlled nonempty support activity enters the patch estimate. -/
theorem taylorJetDiameterPhysicalActivity_trimOrdered_mass_le_of_activity
    (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
      ∀ {N : ℕ} (rank : TaylorTrimLeg N → ℕ), 0 < N → (L / (2 : ℝ)^(k+1)) / N ≤ H →
      ∀ {ρ : ℝ}, 0 < ρ → ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      ∀ (Y : ℕ → Algebra (taylorJetDim N)) (δ : ℝ), 0 ≤ δ →
      (∀ g, (∑' n, taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) (Y n) g)
        ≤ ENNReal.ofReal δ) →
      ∀ g, (∑' n, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
        (siteRescaleEven ζ⁻¹ (taylorTrimLinearOrdered c0 L k rank false (Y n))) g) ≤
          ENNReal.ofReal (B * δ) := by
  classical
  obtain ⟨κmax,hκmax,htrim⟩ := taylorJetDiameterPhysicalActivity_trimOrdered_mass_le c0 hc H hH
  refine ⟨κmax,hκmax,fun κ hκ => ?_⟩
  obtain ⟨B,hB,htrim⟩ := htrim κ hκ
  refine ⟨B,hB,?_⟩
  intro k L hL N rank hN hm ρ hρ ζ hζ Y δ hδ hY g
  obtain ⟨M,hM0,hM,hMb⟩ := taylorOrderSupportMass_of_activity L k κ
    (by positivity : 0 < 7*ρ/8) Y ENNReal.ofReal_ne_top hY
  let basis := monomialBasis (taylorJetDim N)
  let Y₀ n := Y n - basis.coord ∅ (Y n) • basis ∅
  have hcoord n S : basis.repr (Y₀ n) S = if S.Nonempty then basis.repr (Y n) S else 0 := by
    by_cases hS : S = ∅
    · subst S
      simp [Y₀, Module.Basis.coord_apply, Module.Basis.repr_self]
    · simp [Y₀, Finset.nonempty_iff_ne_empty.mpr hS, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hS, Finsupp.sub_apply, Finsupp.smul_apply]
  have hmajor S : (∑' n, ENNReal.ofReal ‖basis.repr (Y₀ n) S‖) ≤ ENNReal.ofReal ‖basis.repr M S‖ := by
    by_cases hS : S.Nonempty
    · simp only [hcoord, ite_eq_left hS]
      exact (hM S hS).le
    · simp [hcoord, hS]
  have htrimEq n : taylorTrimLinearOrdered c0 L k rank false (Y₀ n) =
      taylorTrimLinearOrdered c0 L k rank false (Y n) := by
    simp only [Y₀, map_sub, map_smul, basis, monomialBasis_empty, taylorTrimLinearOrdered_one,
      smul_zero, sub_zero]
  simpa only [htrimEq] using
    htrim k hL rank hN hm hρ.le ζ hζ Y₀ M hmajor δ hδ (fun i => (hMb i).trans_le (hY i)) g

end TiltedIsing.Impl.Reference.GMT20Parameters
