-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowSum
public import TiltedIsing.Impl.Reference.GMT17NativeKernelCoordinates
import all TiltedIsing.Impl.Reference.GMT17NativeTopWindowSum
import all TiltedIsing.Impl.Reference.GMT17NativeTopClipping
import all TiltedIsing.Impl.Reference.GMT17NativeTopClippedReadout
import all TiltedIsing.Impl.Reference.GMT17NativeKineticMomentBound
import TiltedIsing.Impl.Reference.GMT17NativeFourierJet
import Mathlib.Tactic

/-! # Rooted output support of the actual clipped finite integration -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann
open GMT20Parameters TiltedIsing.Impl.RG SiteCluster

private theorem topClippedCoord_zero_of_outside {n d₀ : ℕ} {d : ℝ}
    (hperiod : 2 * d₀ ≤ n + 2) (hinj : d₀ < n + 2) (hd : d ≤ d₀)
    (v : ℝ) (s : ℕ) (S : Finset (Fin (2 * (2 * pairCount n)))) (γ : Fin 4)
    (hroot : chargedExternalLeg n (0, γ) ∈ S)
    (hout : ¬ S ⊆ (liftedChargedWindow d₀).image (reduceChargedLeg n)) :
    (monomialBasis (2 * pairCount n)).coord S (topClippedLogCoefficient n v s d) = 0 := by
  rw [topClippedLogCoefficient_coord_eq_window n d₀ hperiod hinj v s d hd S γ hroot]
  rw [Finset.sum_eq_zero]
  · simp
  · intro τ hτ
    have hsub : Finset.univ.biUnion (fun i => (τ i).image (reduceChargedLeg n)) ⊆
        (liftedChargedWindow d₀).image (reduceChargedLeg n) := by
      intro g hg
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
      exact Finset.image_subset_image
        (Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hτ i)) hi
    have hz : topWindowTerm n v s S τ = 0 := by
      by_contra hn
      exact hout ((topTupleTerm_support n v s (fun i => (τ i).image (reduceChargedLeg n))
        S hn).trans hsub)
    simp [hz]

private theorem chargedMonomialBasis_eq_ιMulti (n : ℕ)
    (S : Finset (Fin (2 * (2 * pairCount n)))) :
    monomialBasis (2 * pairCount n) S = ExteriorAlgebra.ιMulti ℂ S.card
      (fun i => Pi.single (S.orderEmbOfFin rfl i) 1) := by
  rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family]
  congr 1
  funext i
  simp only [Function.comp_apply, Pi.basisFun_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Set.powersetCard.ofCard]

private theorem liftedKernel_return_basis_zero_of_missing (n : ℕ) {k : ℕ}
    (w : Fin k → Leg) (S : Finset (Fin (2 * (2 * pairCount n)))) (j : Fin k)
    (hmiss : chargedExternalLeg n (w j) ∉ S) :
    liftedKernel n w (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
      (monomialBasis (2 * pairCount n) S)) = 0 := by
  rw [chargedMonomialBasis_eq_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  by_cases hS : S.card = k
  · subst k
    rw [liftedKernel_ιMulti_same]
    apply mul_eq_zero_of_right
    refine Matrix.det_eq_zero_of_column_eq_zero j ?_
    intro i
    simp only [Matrix.of_apply, Function.comp_apply, projected_liftedLegEval]
    have hi : S.orderEmbOfFin rfl i ∈ S := S.orderEmbOfFin_mem rfl i
    simp [show S.orderEmbOfFin rfl i ≠ chargedExternalLeg n (w j) from fun h => hmiss (h ▸ hi)]
  · exact liftedKernel_ιMulti_ne n w _ hS

/-- Once the period contains the lifted input window, a rooted
coefficient of the actual finite clipped integration vanishes if
an outgoing leg is outside the image of that window. -/
theorem topClippedReturnedKernel_zero_of_outside_window {n d₀ : ℕ} {d : ℝ}
    (hperiod : 2 * d₀ ≤ n + 2) (hinj : d₀ < n + 2) (hd : d ≤ d₀)
    (v : ℝ) (s : ℕ) {k : ℕ} (w : Fin k → Leg) (i j : Fin k)
    (γ : Fin 4) (hroot : w i = (0, γ))
    (hout : chargedExternalLeg n (w j) ∉ (liftedChargedWindow d₀).image (reduceChargedLeg n)) :
    phaseStrippedKernel n (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
      (topClippedLogCoefficient n v s d)) w = 0 := by
  let b := monomialBasis (2 * pairCount n)
  let V := topClippedLogCoefficient n v s d
  let P := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
  let L := (liftedKernel n w).comp P.toLinearMap
  rw [phaseStrippedKernel_eq_liftedKernel_div]
  have hzero : L V = 0 := by
    have hV : V = ∑ S, b.coord S V • b S := (b.sum_repr V).symm
    rw [show L V = L (∑ S, b.coord S V • b S) from congrArg L hV, map_sum]
    apply Finset.sum_eq_zero
    intro S _
    rw [map_smul]
    by_cases hi : chargedExternalLeg n (w i) ∈ S
    · by_cases hj : chargedExternalLeg n (w j) ∈ S
      · rw [hroot] at hi
        have hz : b.coord S V = 0 :=
          topClippedCoord_zero_of_outside hperiod hinj hd v s S γ hi (fun h => hout (h hj))
        rw [hz, zero_smul]
      · have hz : L (b S) = 0 := liftedKernel_return_basis_zero_of_missing n w S j hj
        rw [hz, smul_zero]
    · have hz : L (b S) = 0 := liftedKernel_return_basis_zero_of_missing n w S i hi
      rw [hz, smul_zero]
  change L V / _ = 0
  rw [hzero, zero_div]

/-- A word with distinct retained generators reads exactly one
charged coordinate. Multiplication by the lifted coefficient of
that ordered basis word retains the output sign and seam phases. -/
theorem liftedKernel_chargedReturn_eq_coord_of_injective (n : ℕ) {k : ℕ} (w : Fin k → Leg)
    (hw : Function.Injective (fun i => chargedExternalLeg n (w i)))
    (V : Algebra (2 * pairCount n)) :
    let S := Finset.univ.image (fun i => chargedExternalLeg n (w i))
    let b := monomialBasis (2 * pairCount n)
    let P := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
    liftedKernel n w (P V) = b.coord S V * liftedKernel n w (P (b S)) := by
  classical
  let S := Finset.univ.image (fun i => chargedExternalLeg n (w i))
  let b := monomialBasis (2 * pairCount n)
  let P := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
  let L := (liftedKernel n w).comp P.toLinearMap
  change L V = b.coord S V * L (b S)
  have hV : V = ∑ U, b.coord U V • b U := (b.sum_repr V).symm
  conv_lhs => rw [hV]
  rw [map_sum, Finset.sum_eq_single S, map_smul, smul_eq_mul]
  · intro U _ hUS
    rw [map_smul, smul_eq_mul]
    apply mul_eq_zero_of_right
    by_cases hU : U.card = k
    · have hS : S.card = U.card := by
        rw [hU, Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
      have hnsub : ¬ S ⊆ U := fun h =>
        hUS (Finset.eq_of_subset_of_card_le h hS.ge).symm
      change ¬ (∀ g ∈ S, g ∈ U) at hnsub
      push Not at hnsub
      obtain ⟨g, hg, hgU⟩ := hnsub
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
      exact liftedKernel_return_basis_zero_of_missing n w U j hgU
    · change liftedKernel n w (P (b U)) = 0
      rw [show b U = monomialBasis (2 * pairCount n) U from rfl,
        chargedMonomialBasis_eq_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
      exact liftedKernel_ιMulti_ne n w _ hU
  · simp

/-- The phase-stripped ordered word of the actual clipped
coefficient, expressed as the fixed signed charged window sum. -/
theorem topClippedReturnedKernel_eq_window_of_injective {n D : ℕ} {d : ℝ}
    (hperiod : 2 * D ≤ n + 2) (hD : D < n + 2) (hd : d ≤ D)
    (v : ℝ) (s : ℕ) {k : ℕ} (w : Fin k → Leg) (i : Fin k) (γ : Fin 4)
    (hroot : w i = (0, γ)) (hw : Function.Injective (fun j => chargedExternalLeg n (w j))) :
    let S := Finset.univ.image (fun j => chargedExternalLeg n (w j))
    let P := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
    phaseStrippedKernel n (P (topClippedLogCoefficient n v s d)) w =
      (((s + 1).factorial : ℂ)⁻¹ •
        ∑ τ ∈ Fintype.piFinset (fun _ : Fin (s + 1) => (liftedChargedWindow D).powerset),
          if ENNReal.ofReal (1 + Metric.diam ((fun g : Leg × Bool => realPosition g.1.1) ''
            (↑(Finset.univ.biUnion τ) : Set (Leg × Bool)))) < ENNReal.ofReal (1 + d)
          then topWindowTerm n v s S τ else 0) *
        phaseStrippedKernel n (P (monomialBasis (2 * pairCount n) S)) w := by
  classical
  let S := Finset.univ.image (fun j => chargedExternalLeg n (w j))
  have hS : chargedExternalLeg n (0, γ) ∈ S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg (chargedExternalLeg n) hroot⟩
  dsimp only
  rw [phaseStrippedKernel_eq_liftedKernel_div, phaseStrippedKernel_eq_liftedKernel_div,
    liftedKernel_chargedReturn_eq_coord_of_injective n w hw,
    topClippedLogCoefficient_coord_eq_window n D hperiod hD v s d hd S γ hS, mul_div_assoc]

private theorem mem_relativePositions_abs (n : ℕ) (x : Position) :
    x ∈ relativePositions n ↔ |x.1| ≤ (n : ℤ) + 2 ∧ |x.2| ≤ (n : ℤ) + 2 := by
  simp only [abs_le]
  unfold relativePositions
  exact Finset.mem_product.trans (and_congr Finset.mem_Icc Finset.mem_Icc)

private theorem window_reduceSite_unique {n D : ℕ} (hD : D < n + 2)
    {x y : Position} (hx : x ∈ relativePositions n)
    (hsmall : |y.1| ≤ (D : ℤ) ∧ |y.2| ≤ (D : ℤ)) (he : reduceSite n x = reduceSite n y) :
    x = y := by
  have hx' := (mem_relativePositions_abs n x).mp hx
  have haxis (x y : ℤ) (hx : |x| ≤ (n : ℤ) + 2) (hy : |y| ≤ (D : ℤ))
      (he : (x : ZMod (side n)) = (y : ZMod (side n))) : x = y := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y (side n)).mp he
    have hs : ((side n : ℕ) : ℤ) = 2 * ((n : ℤ) + 2) := by simp [side]
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
    have hb : (y - x).natAbs < (side n : ℤ).natAbs := by omega
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hb
    omega
  exact Prod.ext (haxis x.1 y.1 hx'.1 hsmall.1 (congrArg Prod.fst he))
    (haxis x.2 y.2 hx'.2 hsmall.2 (congrArg Prod.snd he))

/-- The positions in the common lattice box, with no period boundary. -/
def topReadoutBox (D : ℕ) : Finset Position :=
  (Finset.Icc (-(D : ℤ)) D).product (Finset.Icc (-(D : ℤ)) D)

private theorem mem_topReadoutBox (D : ℕ) (x : Position) :
    x ∈ topReadoutBox D ↔ |x.1| ≤ (D : ℤ) ∧ |x.2| ≤ (D : ℤ) := by
  simp only [abs_le]
  unfold topReadoutBox
  exact Finset.mem_product.trans (and_congr Finset.mem_Icc Finset.mem_Icc)

private theorem chargedExternalLeg_outside_of_not_mem_box {n D : ℕ} (hD : D < n + 2)
    (a : Leg) (ha : a.1 ∈ relativePositions n) (hout : a.1 ∉ topReadoutBox D) :
    chargedExternalLeg n a ∉ (liftedChargedWindow D).image (reduceChargedLeg n) := by
  intro hm
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hm
  have hs := congrArg genSite he
  rw [genSite_reduceChargedLeg, genSite_chargedExternalLeg,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hs
  have hb' := (mem_liftedChargedWindow D b).mp hb
  have hxy := window_reduceSite_unique hD ha hb' hs.1.symm
  exact hout ((mem_topReadoutBox D a.1).mpr (hxy ▸ hb'))

private theorem sum_liftWeight_eq_box {n D : ℕ} (hD : D < n + 2) (F : Position → ℂ)
    (hzero : ∀ x ∈ relativePositions n, x ∉ topReadoutBox D → F x = 0) :
    (∑ x ∈ relativePositions n, liftWeight n x * F x) = ∑ x ∈ topReadoutBox D, F x := by
  have hsub : topReadoutBox D ⊆ relativePositions n := by
    intro x hx
    rw [mem_relativePositions_abs]
    have h := (mem_topReadoutBox D x).mp hx
    omega
  rw [← Finset.sum_subset hsub (fun x hx hx' => by rw [hzero x hx hx', mul_zero])]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := (mem_topReadoutBox D x).mp hx
  have h₁ : |x.1| ≠ (n : ℤ) + 2 := by omega
  have h₂ : |x.2| ≠ (n : ℤ) + 2 := by omega
  simp [liftWeight, h₁, h₂]

/-- The actual clipped pair is extracted by two finite sums on the
same lifted box. All retained positions have boundary weight one. -/
theorem topClippedPair_eq_box {n D : ℕ} {d : ℝ}
    (hperiod : 2 * D ≤ n + 2) (hD : D < n + 2) (hd : d ≤ D)
    (v : ℝ) (s : ℕ) :
    let Y := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
      (topClippedLogCoefficient n v s d)
    topClippedPair n v s d =
      (∑ x₂ ∈ topReadoutBox D, ∑ x₃ ∈ topReadoutBox D, ∑ x₄ ∈ topReadoutBox D,
        ∑ σ : Equiv.Perm (Fin 4), quarticPermutationTerm n Y x₂ x₃ x₄ σ,
       -Complex.I * ∑ r ∈ topReadoutBox D,
        ((r.1 : ℂ) * Complex.I * positionCharacter (fermiPoint 0) r) * rootedQuadratic n Y 0 r) := by
  let Y := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
    (topClippedLogCoefficient n v s d)
  dsimp only [topClippedPair]
  have hz {k : ℕ} (w : Fin k → Leg) (i j : Fin k) (γ : Fin 4)
      (hroot : w i = (0, γ)) (hr : (w j).1 ∈ relativePositions n)
      (hout : (w j).1 ∉ topReadoutBox D) : phaseStrippedKernel n Y w = 0 :=
    topClippedReturnedKernel_zero_of_outside_window hperiod hD hd v s w i j γ hroot
      (chargedExternalLeg_outside_of_not_mem_box hD (w j) hr hout)
  have hzero (x₂ x₃ x₄ : Position) (j : Fin 4)
      (hr : (![0, x₂, x₃, x₄] : Fin 4 → Position) j ∈ relativePositions n)
      (ho : (![0, x₂, x₃, x₄] : Fin 4 → Position) j ∉ topReadoutBox D) :
      (∑ σ : Equiv.Perm (Fin 4), quarticPermutationTerm n Y x₂ x₃ x₄ σ) = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    unfold quarticPermutationTerm
    dsimp only
    rw [hz (localizedQuarticWord x₂ x₃ x₄ σ) 0 j (σ 0) rfl hr ho, mul_zero, zero_mul]
  apply Prod.ext
  · change ell n Y = _
    let F (x₂ x₃ x₄ : Position) : ℂ :=
      ∑ σ : Equiv.Perm (Fin 4), quarticPermutationTerm n Y x₂ x₃ x₄ σ
    change ell n Y = ∑ x₂ ∈ topReadoutBox D, ∑ x₃ ∈ topReadoutBox D,
      ∑ x₄ ∈ topReadoutBox D, F x₂ x₃ x₄
    have hsum : ell n Y = ∑ x₂ ∈ relativePositions n, liftWeight n x₂ *
        (∑ x₃ ∈ relativePositions n, liftWeight n x₃ *
          (∑ x₄ ∈ relativePositions n, liftWeight n x₄ * F x₂ x₃ x₄)) := by
      simp only [ell, F, mul_assoc, Finset.mul_sum]
    rw [hsum, sum_liftWeight_eq_box hD (fun x₂ =>
      ∑ x₃ ∈ relativePositions n, liftWeight n x₃ *
        (∑ x₄ ∈ relativePositions n, liftWeight n x₄ * F x₂ x₃ x₄)) (by
      intro x₂ hr ho
      apply Finset.sum_eq_zero
      intro x₃ _
      have hh : (∑ x₄ ∈ relativePositions n, liftWeight n x₄ * F x₂ x₃ x₄) = 0 := by
        apply Finset.sum_eq_zero
        intro x₄ _
        rw [show F x₂ x₃ x₄ = 0 from hzero x₂ x₃ x₄ 1 hr ho, mul_zero]
      rw [hh, mul_zero])]
    apply Finset.sum_congr rfl
    intro x₂ _
    rw [sum_liftWeight_eq_box hD (fun x₃ =>
      ∑ x₄ ∈ relativePositions n, liftWeight n x₄ * F x₂ x₃ x₄) (by
      intro x₃ hr ho
      apply Finset.sum_eq_zero
      intro x₄ _
      rw [show F x₂ x₃ x₄ = 0 from hzero x₂ x₃ x₄ 2 hr ho, mul_zero])]
    apply Finset.sum_congr rfl
    intro x₃ _
    exact sum_liftWeight_eq_box hD _ (fun x₄ hr ho => hzero x₂ x₃ x₄ 3 hr ho)
  · change ratio n Y = _
    rw [ratio, kineticA_eq_moment]
    congr 1
    simp only [mul_assoc]
    apply sum_liftWeight_eq_box hD
    intro r hr ho
    have hr' : -r ∈ relativePositions n := by
      simpa only [mem_relativePositions_abs, Prod.fst_neg, Prod.snd_neg, abs_neg] using hr
    have ho' : -r ∉ topReadoutBox D := by
      simpa only [mem_topReadoutBox, Prod.fst_neg, Prod.snd_neg, abs_neg] using ho
    have hh := hz (![ (0, 0), (-r, 0)] : Fin 2 → Leg) 0 1 0 rfl hr' ho'
    simp only [rootedQuadratic, hh, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Native
