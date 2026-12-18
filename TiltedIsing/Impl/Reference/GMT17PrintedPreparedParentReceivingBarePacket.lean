-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareSector
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareUnary
import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointAdmission
import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopControl
import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumClasses
import TiltedIsing.Impl.RG.JetKernelOneStepWickPhysicalMass
import Mathlib.Tactic

/-! # Tested signed determinants for the unary bare seed addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann
open scoped ENNReal InnerProductSpace

/-- The actual product-top Gram control and bare admission dominate the
pinned complete signed-contraction integrands for every unary contour
and its original mask, on one bare interval. -/
theorem printedPreparedTopBare_pinnedMajorant (D : InfraredShellData) :
    let g : JetKernelOneStepPairingData chartCellFermi :=
      (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    ∃ r T : ℝ, 0 < r ∧ 0 < T ∧ (∀ x y, ‖g.value x y‖ ≤ T ^ 2) ∧
      ∀ a : ℝ, |a| < r → ∀ e : BareEndpoint, ∀ i : JetKernelOneStepCanonicalSelfIndex,
        let d := i.datum
        let pin : Fin d.external := ⟨0, by
          have hd := d.nonconstant
          change 2 ≤ d.external at hd
          omega⟩
        Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position //
          (v (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0} =>
          jetKernelOneStepCompleteMajorant d.family g.value
            (jetKernelOneStepMaskedInput d.family d.mask (fun _ => printedPreparedBareTerm a e))
            T (fun _ _ => 1) v.val) := by
  intro g
  obtain ⟨κ, c₁, cΓ, hκ, _, _, hG⟩ := chartTwoStartUnit_productTopShellControl D
  obtain ⟨G⟩ := hG (0 : JetFlowLocalVector)
  let gramNormedGroup := G.normedGroup
  let gramInnerSpace := G.innerSpace
  let s := infraredScale D 0
  let ε : ConditionalRGDegreeParameter := ⟨1 / 2, by norm_num, by norm_num⟩
  let θ : {r : ℝ // 0 < r} := ⟨κ, hκ⟩
  obtain ⟨r, C, hr, _, hbare⟩ := chartPhysicalBare_admitted ε D.dStar (κ / Real.sqrt 2)
    (div_pos hκ (Real.sqrt_pos_of_pos (by norm_num)))
  have hθ : (⟨Real.sqrt 2 * (κ / Real.sqrt 2), by positivity⟩ : {r : ℝ // 0 < r}) = θ := by
    apply Subtype.ext
    dsimp only [θ]
    field_simp
  let A (l : JetLeg) := Real.sqrt (cΓ * s) * s ^ l.2.order
  have hA (l : JetLeg) : 0 ≤ A l :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  let T := 1 + ∑ l, A l
  have hT : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ => hA l)
  have hAT (l : JetLeg) : A l ≤ T :=
    (Finset.single_le_sum (f := A) (fun l _ => hA l) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hCov (x y : JetLeg × Position) : ‖g.value x y‖ ≤ T ^ 2 := by
    change ‖((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value x y‖ ≤ T ^ 2
    rw [G.gram, sq]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul ((G.left_bound x).trans (hAT x.1))
        ((G.right_bound y).trans (hAT y.1)) (norm_nonneg _) hT.le)
  refine ⟨r, T, hr, hT, hCov, ?_⟩
  intro a ha e i
  have hbare' := (hbare a ha).2.2
  rw [hθ] at hbare'
  have hV : wickJoinedNormAt (chartCellBare a) κ 1 s < ⊤ := by
    rw [← chartPhysicalBare_toJetKernel a, show s = D.dStar.val by simp [s, infraredScale]]
    exact ((wickJoinedNormAt_toJetKernel_le_endpointNorm (chartPhysicalBare a)
      ε D.dStar θ 1 (by norm_num) (by norm_num [ε])).trans hbare').trans_lt ENNReal.ofReal_lt_top
  have hK : (printedPreparedBareTerm a e).FiniteAt κ 1 s := by
    apply (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le G.scale_pos.le).trans_lt
    rw [← printedPreparedBareTerm_joinedMass a κ 1 s] at hV
    exact (ENNReal.le_tsum e).trans_lt hV
  exact jetWickPhysical_pinned_majorant_summable i.datum g G.left G.right κ 1 s
    c₁ cΓ T zero_lt_one G.kappa_nonneg G.scale_pos G.line_pos.le G.gram_pos
    hT.le G.gram G.left_bound G.right_bound G.line_summable G.line_bound
    (fun _ => printedPreparedBareTerm a e) (fun _ => hK)

private theorem unary_matching_connected {m n : ℕ}
    (A : GaussianOccurrenceFamily (Fin 1) (m + m + n)) (σ : Equiv.Perm (Fin m)) :
    (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ := by
  ext i j
  cases Subsingleton.elim i j
  simp

private theorem unary_masked_wick_sum {p : Fin 2 → Momentum} {m n : ℕ}
    (A : GaussianOccurrenceFamily (Fin 1) (m + m + n)) (K : JetKernel p)
    (mask : (j : Fin 1) → (Fin (A.words j).length → JetLeg) → Prop)
    (g : (JetLeg × Position) → (JetLeg × Position) → ℂ)
    (v : Fin (m + m + n) → JetLeg × Position) :
    (∑ σ : Equiv.Perm (Fin m), A.wickSign *
      jetWickMatchingTerm A g (jetKernelOneStepMaskedInput A mask (fun _ => K)) σ v) =
        pairNormalization m * (if mask 0 (fun j => (v ((A.words 0).get j)).1) then
          K.value (m + m + n) (fun j => (v j).1) (fun j => (v j).2) *
            (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd n j))).det else 0) := by
  calc
    _ = (jetKernelOneStepInputProduct A
          (jetKernelOneStepMaskedInput A mask (fun _ => K)) v * A.wickSign) *
        (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd n j))).det := by
      rw [Matrix.det_apply', Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [jetWickMatchingTerm, ite_eq_left (unary_matching_connected A σ)]
      unfold gaussianMomentCoefficient
      ring
    _ = _ := by
      rw [unary_input_mul_wickSign A K mask v]
      split_ifs <;> simp [mul_assoc]

private theorem unary_packet_summable
    {p : Fin 2 → Momentum} {m N n : ℕ} (hd : N = n + 2)
    (A : GaussianOccurrenceFamily (Fin 1) (m + m + N))
    (heven : ∀ j, Even (A.words j).length) (g : JetKernelOneStepPairingData p)
    (mask : (j : Fin 1) → (Fin (A.words j).length → JetLeg) → Prop)
    (K : JetKernel p) (T : ℝ) (hT : 0 < T) (hcov : ∀ l r, ‖g.value l r‖ ≤ T ^ 2)
    {R : ℝ} (φ : JetLowFamily R N)
    (hφ : ∀ l, Summable (fun x => ‖φ.jetValue (Fin.cast hd.symm 0) l x‖))
    (hpin : Summable (fun v : {v : Fin (m + m + N) → JetLeg × Position //
      (v (Fin.natAdd (m + m) (Fin.cast hd.symm 0))).2 = 0} =>
        jetKernelOneStepCompleteMajorant A g.value
          (jetKernelOneStepMaskedInput A mask (fun _ => K)) T (fun _ _ => 1) v.val))
    (π : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin m)) :
    Summable (fun v : Fin (m + m + N) → JetLeg × Position =>
      jetWickMatchingTerm A g.value (jetKernelOneStepMaskedInput A mask (fun _ => K)) σ v *
        ∏ j : Fin N, φ.jetValue (π j)
          (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2) := by
  subst N
  have h := jetWickMatchingTerm_permutedLowForm_summable A heven g mask (fun _ => K)
    σ T hT hcov φ (by intro l; simpa only [Fin.cast_eq_self] using hφ l) π.symm hpin
  apply (h.congr ?_).of_norm
  intro v
  congr 2
  rw [← Equiv.prod_comp π]
  simp

/-- The canonical masked raw test at a lower-valence unary bare
address is the signed complete determinant evaluated with the original
occurrence mask and ordered retained packets. The product-top majorant
justifies the exchange of the finite Wick sum and the full spatial sum. -/
theorem printedPreparedTopUnary_lowForm (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r → ∀ (e : BareEndpoint)
      (i : JetKernelOneStepCanonicalSelfIndex) (n : ℕ)
      (hd : i.datum.external = n + 2) (q : Probe 1 (n + 2)),
      let d := i.datum
      let m := d.pairs
      let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
      let K := printedPreparedBareTerm a e
      let φ := preparedParentCellProbe D q
      let ψ : JetLowFamily (chartCellSamplingRadius D 1) d.external := fun j => φ (Fin.cast hd j)
      ((printedPreparedTopOutput D a).term (.inr (.inl (i, e)))).lowForm n φ =
        (printedPreparedFibreFactor (n + 2) *
          printedPreparedFibreFactor (m + m + d.external) * pairNormalization m) *
          ∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
            ∑' v : Fin (m + m + d.external) → JetLeg × Position,
              if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
                K.value (m + m + d.external) (fun j => (v j).1) (fun j => (v j).2) *
                  (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))).det *
                  ∏ j : Fin d.external, ψ.jetValue (π j)
                    (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2
              else 0 := by
  obtain ⟨r, T, hr, hT, hcov, hpin⟩ := printedPreparedTopBare_pinnedMajorant D
  refine ⟨r, hr, ?_⟩
  intro a ha e i n hd q d m g K φ ψ
  let G : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let heven (j : Fin 1) : Even (d.family.words j).length := (d.length j).symm ▸ d.even j
  let P (π : Equiv.Perm (Fin d.external)) (v : Fin (m + m + d.external) → JetLeg × Position) :=
    ∏ j : Fin d.external, ψ.jetValue (π j)
      (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2
  let F (σ : Equiv.Perm (Fin m)) (v : Fin (m + m + d.external) → JetLeg × Position) :=
    jetWickMatchingTerm d.family g (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) σ v
  have hφ := preparedParentCellProbe_summableFirst D le_rfl q
  have hψ (l : JetLeg) : Summable (fun x => ‖ψ.jetValue (Fin.cast hd.symm 0) l x‖) := by
    simpa only [ψ, JetLowFamily.jetValue, Fin.cast_cast, Fin.cast_eq_self] using hφ l
  have hpin' : Summable (fun v : {v : Fin (m + m + d.external) → JetLeg × Position //
      (v (Fin.natAdd (m + m) (Fin.cast hd.symm 0))).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family g
          (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) T (fun _ _ => 1) v.val) := by
    have hpEq : Fin.cast hd.symm 0 = (⟨0, by
        have hnn := d.nonconstant
        change 2 ≤ d.external at hnn
        omega⟩ : Fin d.external) := Fin.ext rfl
    rw [hpEq]
    exact hpin a ha e i
  have h := jetWick_output_wick_sum hd d.family d.nonconstant heven G d.mask
    (fun _ => K) T hT hcov ψ hψ hpin'
  have hψ_eq : (fun j => ψ (Fin.cast hd.symm j)) = φ := by
    funext j
    simp [ψ]
  rw [hψ_eq] at h
  change (JetKernel.oneStepMaskedContraction G d.family d.nonconstant heven d.mask
    (fun _ => K)).lowForm n φ = _
  refine h.trans ?_
  have hnorm : jetKernelOneStepDatumNormalization d.family =
      (d.external.factorial : ℂ) / ((m + m + d.external).factorial : ℂ) := by
    rw [jetKernelOneStepDatumNormalization, Fin.prod_univ_one,
      jetKernelOneStep_single_word_length d.family]
    rfl
  have hfac : ((n + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 2)
  have hnorm' : (((n + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family) =
      printedPreparedFibreFactor (m + m + d.external) := by
    rw [hnorm, printedPreparedFibreFactor, show d.external.factorial = (n + 2).factorial by rw [hd]]
    field_simp
  have hs (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin m)) :
      Summable (fun v => F σ v * P π v) :=
    unary_packet_summable (m := m) hd d.family heven G d.mask K T hT hcov ψ hψ hpin' π σ
  let U (v : Fin (m + m + d.external) → JetLeg × Position) :=
    if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
      K.value (m + m + d.external) (fun j => (v j).1) (fun j => (v j).2) *
        (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))).det
    else 0
  have hdet (v : Fin (m + m + d.external) → JetLeg × Position) :
      (∑ σ : Equiv.Perm (Fin m), d.family.wickSign * F σ v) = pairNormalization m * U v :=
    unary_masked_wick_sum (m := m) (n := d.external) d.family K d.mask g v
  have hsum (π : Equiv.Perm (Fin d.external)) :
      d.family.wickSign * (∑ σ : Equiv.Perm (Fin m), ∑' v, F σ v * P π v) =
        pairNormalization m * ∑' v, U v * P π v := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin m), ∑' v, (d.family.wickSign * F σ v) * P π v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← tsum_mul_left]
        exact tsum_congr fun v => (mul_assoc _ _ _).symm
      _ = ∑' v, ∑ σ : Equiv.Perm (Fin m), (d.family.wickSign * F σ v) * P π v := by
        symm
        apply Summable.tsum_finsetSum
        intro σ _
        simpa only [mul_assoc] using (hs π σ).mul_left d.family.wickSign
      _ = _ := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro v
        rw [← Finset.sum_mul, hdet, mul_assoc]
  have hU (π : Equiv.Perm (Fin d.external)) (v : Fin (m + m + d.external) → JetLeg × Position) :
      U v * P π v =
        if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
          K.value (m + m + d.external) (fun j => (v j).1) (fun j => (v j).2) *
            (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))).det * P π v
        else 0 := by
    unfold U
    split_ifs <;> simp
  have hOut (π : Equiv.Perm (Fin d.external)) :
      (((n + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family *
        d.family.wickSign) * (∑ σ : Equiv.Perm (Fin m), ∑' v, F σ v * P π v) =
        (printedPreparedFibreFactor (m + m + d.external) * pairNormalization m) *
          ∑' v, U v * P π v := by
    rw [hnorm', mul_assoc, hsum π, mul_assoc]
  let b := printedPreparedFibreFactor (m + m + d.external) * pairNormalization m
  let c := printedPreparedFibreFactor (n + 2)
  change c * (∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
    ((((n + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family *
      d.family.wickSign) * ∑ σ : Equiv.Perm (Fin m), ∑' v, F σ v * P π v)) = _
  calc
    _ = c * (∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
        (b * ∑' v, U v * P π v)) :=
      congrArg (c * ·) (Finset.sum_congr rfl fun π _ =>
        congrArg ((Equiv.Perm.sign π : ℂ) * ·) (hOut π))
    _ = (c * b) * ∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
        ∑' v, U v * P π v := by
      rw [mul_assoc c b]
      apply congrArg (c * ·)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      ring
    _ = (c * b) * ∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
        ∑' v : Fin (m + m + d.external) → JetLeg × Position,
          if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
            K.value (m + m + d.external) (fun j => (v j).1) (fun j => (v j).2) *
              (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))).det * P π v
          else 0 :=
      congrArg ((c * b) * ·) (Finset.sum_congr rfl fun π _ =>
        congrArg ((Equiv.Perm.sign π : ℂ) * ·) (tsum_congr (hU π)))
    _ = _ := congrArg (fun z : ℂ => z * _) (mul_assoc c _ _).symm

end TiltedIsing.Impl.Reference.GMT17Printed
