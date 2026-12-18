-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarLinear
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedCarry
import Mathlib.Tactic

/-! # A planar restart estimate with fixed valence and spatial weights

The identity carry has the dyadic engineering gain. The contracted
linear term has a valence gain, and the remaining connected terms are
quadratic in the full input activity.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem scale_unscale {d : ℕ} (f : Fin (2*d) → ℂ) (hf : ∀ j, f j ≠ 0)
    (Y : Algebra d) :
    siteScaleBy f (siteScaleBy (fun j => (f j)⁻¹) Y) = Y := by
  let b := monomialBasis d
  apply b.ext_elem
  intro S
  change b.coord S (siteScaleBy f (siteScaleBy (fun j => (f j)⁻¹) Y)) = b.coord S Y
  rw [coord_siteScaleBy, coord_siteScaleBy, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [mul_inv_cancel₀ (hf _), Finset.prod_const_one, one_mul, b]

private theorem map_basisTsum_eq_first_add_of_kill_scalar {d e : ℕ}
    (F : Algebra d →ₗ[ℂ] Algebra e) (hF : F 1 = 0) (Q : ℕ → Algebra d)
    (hQ : ∀ S, S.Nonempty → Summable fun n => (monomialBasis d).coord S (Q n)) :
    F (basisTsum (monomialBasis d) Q) =
      F (Q 0) + F (basisTsum (monomialBasis d) (fun r => Q (r+1))) := by
  let m := monomialBasis d
  let U := basisTsum m Q - (Q 0 + basisTsum m (fun r => Q (r+1)))
  have hscalar : U = m.coord ∅ U • (1 : Algebra d) := by
    classical
    apply m.ext_elem
    intro S
    change m.coord S U = m.coord S (m.coord ∅ U • (1 : Algebra d))
    by_cases hS : S = ∅
    · subst S
      rw [← monomialBasis_empty, map_smul]
      change m.coord ∅ U = m.coord ∅ U • m.coord ∅ (m ∅)
      rw [Module.Basis.coord_apply m ∅ (m ∅), Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · have hcoeff : m.coord S U = 0 := by
        simp only [U, map_sub, map_add, coord_basisTsum]
        have h := (hQ S (Finset.nonempty_iff_ne_empty.mpr hS)).tsum_eq_zero_add
        rw [h, sub_self]
      rw [hcoeff, map_smul, ← monomialBasis_empty]
      simp [m, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hS]
  have hU : F U = 0 := by rw [hscalar, map_smul, hF, smul_zero]
  simpa only [U, map_sub, map_add, sub_eq_zero] using hU

/-- With a single valence base at all scales, a small complete planar
input gives a strict carry plus a controlled contribution from the
local input and the nonlinear tail. Only the nonconstant coordinates
of the planar logarithm are needed for this estimate. -/
theorem taylorOrderedPlanarRestart_le_of_activity (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ q ρmin : ℝ, 0 < q ∧ q < 1 ∧ 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
        ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
        ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ (k : ℕ) {z ζ : ℂ},
          ‖z‖ ≤ 1/2 → ‖ζ-1‖ ≤ 1/96 → (2 : ℝ)^k ≤ L → (L / (2 : ℝ)^k) / N ≤ H →
          ∀ (V W : Algebra (taylorJetDim N)),
          (∀ S, (monomialBasis (taylorJetDim N)).repr V S ≠ 0 →
            Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
              ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
          taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false W = 0 →
          let Y := V + W
          (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card) →
          ∀ {δ e : ℝ}, 0 ≤ δ → 0 ≤ e → δ+e ≤ ε →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ W g ≤ ENNReal.ofReal (e*(L/N)^2)) →
          ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
            (P.taylorOrderedPlanarRestart c0 L N k z ζ Y) g ≤
              ENNReal.ofReal ((q*δ + (1-q)*e + K*(δ+e)^2)*(L/N)^2) := by
  obtain ⟨κL,hκL,hlin⟩ := P.taylorSupportPlanarOrder_zero_sub_le c0 hc
  obtain ⟨κT,ρT,hκT,hρT,htail⟩ := P.taylorPlanarRestart_tail_le_of_activity c0 hc hH
  obtain ⟨κB,hκB,htrim⟩ := taylorJetDiameterPhysicalActivity_trimOrdered_le c0 hc H hH
  refine ⟨min κL (min κT κB),lt_min hκL (lt_min hκT hκB),?_⟩
  intro κ hκ
  obtain ⟨B,hB,htrim⟩ := htrim κ ⟨hκ.1,hκ.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  let q₀ : ℝ := (2 : ℝ)^(-(15/16 : ℝ))
  have hq₀ : 0 < q₀ := by dsimp [q₀]; positivity
  have hq₁ : q₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let q := (1+q₀)/2
  let σ := max 1 (Real.sqrt (B / (1-q)))
  have hσ : 1 ≤ σ := le_max_left _ _
  have hδgain : B * (σ^2)⁻¹ ≤ 1-q := by
    have hq : 0 < 1-q := by dsimp [q]; linarith
    have hsq : B / (1-q) ≤ σ^2 := by
      rw [← Real.sq_sqrt (div_nonneg hB.le hq.le)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
    have h := (div_le_iff₀ hq).mp hsq
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < σ^2)]
    nlinarith only [h]
  let G := max 1 ((taylorLiftGramBound P c0)^2)
  let R := max ρT (16*σ*G)
  refine ⟨q,R,by dsimp [q]; linarith,by dsimp [q]; linarith,(show (1 : ℝ) ≤ 2 by norm_num).trans (hρT.trans (le_max_left _ _)),?_⟩
  intro ρ hρ
  have hρ' : 0 ≤ ρ := (by norm_num : (0 : ℝ) ≤ 2).trans (hρT.trans ((le_max_left _ _).trans hρ))
  have hR : 16*σ*G ≤ ρ := (le_max_right _ _).trans hρ
  have hG : 1 ≤ G := le_max_left _ _
  have hσG : 1 ≤ σ*G := one_le_mul_of_one_le_of_one_le hσ hG
  have hlam : 1 ≤ 7*ρ/8 := by linarith
  have hreserve : 7*ρ/8 + σ*G ≤ ρ := by linarith
  obtain ⟨ε,K,hε,hK,htail⟩ := htail κ
    ⟨hκ.1,hκ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    ρ ((le_max_left _ _).trans hρ)
  refine ⟨ε,K,hε,hK,?_⟩
  intro L hL N hN k z ζ hz hζ hsize hm V W hV hW Y hY δ e hδ he hδe hVm hWm g
  let A := (L/N)^2
  let f := taylorJetGeneratorScale N k
  let Q := fun r => P.taylorSupportPlanarOrder c0 L N k z r (siteScaleBy f Y)
    (taylorCommonGridAnchor L N k r)
  let R₀ := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank false
  let T := basisTsum (monomialBasis (taylorJetDim N)) (fun r => Q (r+1))
  let x := siteScaleBy (fun i => (f i)⁻¹) (Q 0 - siteScaleBy f Y)
  let v := taylorJetGridAverage N (siteRescaleEven ζ⁻¹ V)
  let c := taylorJetGridAverage N (siteRescaleEven ζ⁻¹ (R₀ x))
  let τ := taylorJetGridAverage N (siteRescaleEven ζ⁻¹
    (R₀ (siteScaleBy (fun i => (f i)⁻¹) T)))
  have hf (i) : f i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (taylorJetFieldScale_pos k
      ((taylorJetEquiv N).symm (genSite i)).2).ne'
  have hinv (Z : Algebra (taylorJetDim N)) :
      siteScaleBy (fun i => (f i)⁻¹) (siteScaleBy f Z) = Z := by
    simpa only [inv_inv] using scale_unscale (fun i => (f i)⁻¹) (fun i => inv_ne_zero (hf i)) Z
  have hYm i : taylorJetDiameterPhysicalActivity L N k κ ρ Y i ≤ ENNReal.ofReal ((δ+e)*A) := by
    refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
      ((add_le_add (hVm i) (hWm i)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hYs S (hne : (monomialBasis (taylorJetDim N)).repr (siteScaleBy f Y) S ≠ 0) :
      S.Nonempty ∧ Even S.card := by
    apply hY
    intro hzero
    apply hne
    rw [← Module.Basis.coord_apply, coord_siteScaleBy, Module.Basis.coord_apply]
    rw [hzero, mul_zero]
  have hv i : taylorJetDiameterPhysicalActivity L N (k+1) κ ρ v i ≤ ENNReal.ofReal (q₀*δ*A) := by
    apply taylorJetDiameterPhysicalActivity_gridAverage_le L hN
    intro j
    refine ((taylorJetDiameterPhysicalActivity_carry_le_of_support hL N k hκ.1.le ζ hζ V hV j).trans
      (mul_le_mul' le_rfl (hVm j))).trans_eq ?_
    rw [← ENNReal.ofReal_mul hq₀.le, mul_assoc]
  have hc₁ i : taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8) x i ≤
      ENNReal.ofReal ((σ^2)⁻¹*(δ+e)*A) := by
    rw [taylorJetDiameterPhysicalActivity_eq_pinned, scale_unscale _ hf]
    have hh := hlin κ ⟨hκ.1,hκ.2.trans (min_le_left _ _)⟩ hσ hlam hreserve
      hL N k hz (siteScaleBy f Y) hYs i
    dsimp only at hh
    refine (mul_le_mul' le_rfl hh).trans ?_
    rw [← mul_left_comm, ← taylorJetDiameterPhysicalActivity_eq_pinned L N k κ ρ Y i]
    refine (mul_le_mul' le_rfl (hYm i)).trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (zero_lt_one.trans_le hσ)),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hmesh : (L / (2 : ℝ)^(k+1)) / N ≤ H := by
    rw [pow_succ]
    exact (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hL.le (by positivity)
        (le_mul_of_one_le_right (by positivity) (by norm_num))) (Nat.cast_nonneg _)).trans hm
  have hct i : taylorJetDiameterPhysicalActivity L N (k+1) κ ρ c i ≤
      ENNReal.ofReal ((1-q)*(δ+e)*A) := by
    apply taylorJetDiameterPhysicalActivity_gridAverage_le L hN
    intro j
    refine (htrim k hsize taylorTrimLegLexRank hN hmesh hρ' ζ hζ x _ (by positivity) hc₁ j).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc B, ← mul_assoc B]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδgain (add_nonneg hδ he)) (sq_nonneg _)
  obtain ⟨hsum,hτ⟩ := htail hL hN k hz hζ hsize hm Y (add_nonneg hδ he) hδe hYm
  have hrestart : P.taylorOrderedPlanarRestart c0 L N k z ζ Y = v+c+τ := by
    let F := R₀.comp (siteScaleBy (fun i => (f i)⁻¹)).toLinearMap
    have hF : F 1 = 0 := by
      change R₀ (siteScaleBy (fun i => (f i)⁻¹) 1) = 0
      rw [map_one]
      exact taylorTrimLinearOrdered_one taylorTrimLegLexRank c0 L k
    have hsplit := map_basisTsum_eq_first_add_of_kill_scalar F hF Q hsum
    have hfirst : F (Q 0) = V + R₀ x := by
      change R₀ (siteScaleBy (fun i => (f i)⁻¹) (Q 0)) = _
      have hsplit₀ : Q 0 = siteScaleBy f Y + (Q 0 - siteScaleBy f Y) := by abel
      conv_lhs => rw [hsplit₀, map_add, hinv]
      have hRW : R₀ W = 0 := hW
      have hRV : R₀ V = V :=
        taylorTrimLinearOrdered_eq_self_of_irrelevant taylorTrimLegLexRank c0 L k V hV
      change R₀ (Y+x) = V + R₀ x
      rw [map_add]
      change R₀ (V+W) + R₀ x = _
      rw [map_add, hRW, add_zero, hRV]
    unfold taylorOrderedPlanarRestart
    change taylorJetGridAverage N (siteRescaleEven ζ⁻¹ (F (basisTsum (monomialBasis (taylorJetDim N)) Q))) = _
    rw [hsplit, hfirst]
    simp only [v,c,τ,F,T,LinearMap.comp_apply, AlgHom.toLinearMap_apply,map_add]
  rw [hrestart]
  refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
    ((add_le_add ((taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
      (add_le_add (hv g) (hct g))) (hτ g)).trans_eq ?_)
  have hq' : 0 ≤ 1-q := by dsimp [q]; linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp [q]
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters
