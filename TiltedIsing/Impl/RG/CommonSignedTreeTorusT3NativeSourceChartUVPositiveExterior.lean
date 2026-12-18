-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceActiveSymbolTest
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrderPolynomial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTwoSlotParity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlanarRestartImageSlice
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternatingReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartDiscSum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

private theorem activeExteriorMap_coord_eq_zero {d : ℕ} (T : Finset (Fin d))
    (S : Finset (Fin (2*d))) (Z : Algebra d)
    (hS : ¬ ∀ i ∈ S, finiteVolumeActiveModeProjection T (Pi.basisFun ℂ (Fin (2*d)) i) =
      Pi.basisFun ℂ (Fin (2*d)) i) :
    (monomialBasis d).coord S (ExteriorAlgebra.map (finiteVolumeActiveModeProjection T) Z) = 0 := by
  classical
  let b := Pi.basisFun ℂ (Fin (2*d))
  let P := finiteVolumeActiveModeProjection T
  let c := (monomialBasis d).coord S
  have hb (i : Fin (2 * d)) : P (b i) = b i ∨ P (b i) = 0 := by
    by_cases hi : i.val < d
    · let j : Fin d := ⟨i.val, hi⟩
      have he : b i = blackVector j := by
        change (Pi.basisFun ℂ (Fin (2 * d))) i = blackVector j
        rw [Pi.basisFun_apply]
        rfl
      rw [he]
      by_cases hj : j ∈ T <;> simp [P, hj]
    · let j : Fin d := ⟨i.val - d, by omega⟩
      have he : (⟨d + j.val, by omega⟩ : Fin (2 * d)) = i := by
        apply Fin.ext
        change d + (i.val - d) = i.val
        omega
      change P ((Pi.basisFun ℂ (Fin (2 * d))) i) = (Pi.basisFun ℂ (Fin (2 * d))) i ∨
        P ((Pi.basisFun ℂ (Fin (2 * d))) i) = 0
      rw [Pi.basisFun_apply, ← he]
      change P (whiteVector j) = whiteVector j ∨ P (whiteVector j) = 0
      by_cases hj : j ∈ T <;> simp [P, hj]
  have hmon (U : Finset (Fin (2*d))) :
      ExteriorAlgebra.map P (monomialBasis d U) =
        if ∀ i ∈ U, P (b i) = b i then monomialBasis d U else 0 := by
    let f := U.orderEmbOfFin (rfl : U.card = U.card)
    have hword : monomialBasis d U = ExteriorAlgebra.ιMulti ℂ U.card (b ∘ f) := by
      rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family,
        Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rfl
    by_cases ha : ∀ i ∈ U, P (b i) = b i
    · rw [if_pos ha, hword, ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext j
      exact ha _ (Finset.orderEmbOfFin_mem _ _ _)
    · rw [if_neg ha, hword, ExteriorAlgebra.map_apply_ιMulti]
      push Not at ha
      obtain ⟨i,hi,hn⟩ := ha
      obtain ⟨j,hj⟩ : ∃ j, f j = i := by
        have hh : i ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hi
        exact hh
      exact (ExteriorAlgebra.ιMulti ℂ U.card).map_coord_zero j
        (show P (b (f j)) = 0 by rw [hj]; exact (hb i).resolve_left hn)
  have hlin : c.comp (ExteriorAlgebra.map P).toLinearMap = 0 := by
    apply (monomialBasis d).ext
    intro U
    change c (ExteriorAlgebra.map P (monomialBasis d U)) = 0
    rw [hmon]
    split_ifs with ha
    · have hne : U ≠ S := fun h => hS (h ▸ ha)
      simp [c, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
    · rw [map_zero]
  exact LinearMap.congr_fun hlin Z

/-- Centered even projected inputs are determined by their positive even
coordinates that use surviving modes. -/
theorem activeExteriorMap_eq_of_positiveEven_coords {d : ℕ} (T : Finset (Fin d))
    (V W : Algebra d) :
    let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection T)
    GrassmannEven (P V) → GrassmannEven (P W) →
    grassmannScalarPart d (P V) = 0 → grassmannScalarPart d (P W) = 0 →
    (∀ S : Finset (Fin (2*d)), 2 ≤ S.card → Even S.card →
      (∀ i ∈ S, finiteVolumeActiveModeProjection T (Pi.basisFun ℂ (Fin (2*d)) i) =
        Pi.basisFun ℂ (Fin (2*d)) i) →
      (monomialBasis d).coord S (P V) = (monomialBasis d).coord S (P W)) →
    P V = P W := by
  classical
  intro P hV hW hzV hzW h
  apply (monomialBasis d).ext_elem
  intro S
  by_cases he : Even S.card
  · by_cases hs : 2 ≤ S.card
    · by_cases ha : ∀ i ∈ S, finiteVolumeActiveModeProjection T (Pi.basisFun ℂ (Fin (2*d)) i) =
          Pi.basisFun ℂ (Fin (2*d)) i
      · exact h S hs he ha
      · exact (activeExteriorMap_coord_eq_zero T S V ha).trans
          (activeExteriorMap_coord_eq_zero T S W ha).symm
    · have hempty : S = ∅ := by
        apply Finset.card_eq_zero.mp
        have ⟨k,hk⟩ := he
        omega
      subst S
      exact hzV.trans hzW.symm
  · exact (hV S he).trans (hW S he).symm

/-- The finite exterior readout preserves the parity of the decoded rows. -/
theorem sourcedJetChartPolynomial_even_of_decodeOdd
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m d : ℕ}
    (src : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (cap : ℕ)
    (wave : JetLeg → (ℤ × ℤ) ⧸ Γ → GeneratorSpace d) (V : SourcedJetChart Γ)
    (hOdd : ∀ n a x, ¬Even (n + 2) → sourcedJetChartDecode Γ src 2 κ ρ s V n a x = 0) :
    GrassmannEven (sourcedJetChartPolynomial Γ src κ ρ s cap wave V) := by
  simp only [sourcedJetChartPolynomial, LinearMap.coe_mk, AddHom.coe_mk]
  refine grassmannEven_sum _ _ fun n _ => grassmannEven_sum _ _ fun a _ =>
    grassmannEven_sum _ _ fun x _ => ?_
  exact (grassmann_smul_iMulti_even_scalar n.val _ _
    (fun hn => by rw [hOdd n.val a x hn, zero_div])).1

private theorem barePlanarHistory_degree_even
    {r : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput} (h : UVPlaneFastTupleHistory P) :
    Even h.degree := by
  classical
  let slots := FirstTreeInputSlot (vacuumBarePlanarWords P)
  let role := firstTreeChoiceRole (fun i => !(firstTreeInputSlotLabel (vacuumBarePlanarWords P) i).2) h.1.val
  have hCard := Fintype.card_congr (firstTreeBalancedRoleEnum role h.1.property)
  simp only [Fintype.card_fin] at hCard
  have hEq (v : Fin (r+1)) : (vacuumBarePlanarWords P v).length = 2 * (P v).edges.card := by
    simp [vacuumBarePlanarWords, List.length_flatMap, List.map_const, List.sum_replicate, Nat.mul_comm]
  have hSlots : Fintype.card slots = 2 * (∑ v, (P v).edges.card) := by
    simp only [slots, FirstTreeInputSlot, Fintype.card_sigma, Fintype.card_fin, hEq, Finset.mul_sum]
  change _ + _ + h.degree = Fintype.card slots at hCard
  have hCount := hCard.trans hSlots
  exact even_iff_two_dvd.mpr (by omega)

/-- The zero-image seed has only even rows, already in the absolute chart
before projecting onto the surviving modes. -/
theorem physicalFieldBarePlanarSmoothChart_zeroImageSeed_decode_odd
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {m : ℕ}
    (src : Fin m → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {R B : ℝ} (X : CoefficientRgFiniteSource E) (hX : ‖X‖ ≤ R) :
    let Γ := torusFirstStepModePeriodLattice T
    let I (l : ℕ) (e : Fin (l+1) → E) :=
      Σ (k : ℕ) (owner : Fin (l+1) → Fin (k+1)) (u : VacuumPlanarTuple T (Subtype.val ∘ e) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let row (i : PhysicalT3RootedSourceIndex E I) :=
      physicalFieldBarePlanarSmoothChart D β ξ w G S O (Subtype.val ∘ i.2.1)
        i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val (Nat.sub_add_cancel i.2.2.2.2.2.property) src κ ρ s hρ hs
    let keep : Set (PhysicalT3RootedSourceIndex E I) := {i | i.2.2.2.2.1.val.2 = 0}
    let carry := sourcedJetHalfCarry Γ src 2 κ ρ s hκ hρ hs
    let seed := sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs)
      (carry (∑' i : keep, physicalT3RootedSourceTerm row X i.val))
    PhysicalT3RootedSourceBudget R B row →
    ∀ n a x, ¬Even (n+2) → sourcedJetChartDecode Γ src 2 κ ρ (s/2) seed n a x = 0 := by
  intro Γ I row keep carry seed hBudget n a x hn
  let term (i : keep) := physicalT3RootedSourceTerm row X i.val
  have hSum : Summable term :=
    ((physicalT3_rootedSourceTerm_summable_norm_of_budget row hBudget hX).subtype keep).of_norm
  change sourcedJetChartDecode Γ src 2 κ ρ (s/2)
    (sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs) (carry (∑' i, term i))) n a x = 0
  rw [carry.map_tsum hSum]
  refine (sourcedJetChartAlternating_decode_tsum Γ src 2 κ ρ (s/2) hρ (half_pos hs)
    (fun i : keep => carry (term i)) (carry.hasSum hSum.hasSum).summable a x).trans ?_
  refine (tsum_congr (g := fun _ : keep => (0 : ℂ)) ?_).trans tsum_zero
  intro i
  dsimp only
  rw [sourcedJetChartAlternating_decode]
  have hZero (a : Fin (n+2) → JetLeg) z :
      sourcedJetChartDecode Γ src 2 κ ρ (s/2) (carry (term i)) n a z = 0 := by
    dsimp only [carry]
    rw [sourcedJetHalfCarry_decode]
    have he := barePlanarHistory_degree_even i.val.2.2.2.2.2.val
    have hij : i.val.2.2.2.2.2.val.degree - 2 ≠ n := by
      intro heq
      have hh := congrArg (· + 2) heq
      rw [Nat.sub_add_cancel i.val.2.2.2.2.2.property] at hh
      exact hn (hh ▸ he)
    have hRow : sourcedJetChartDecode Γ src 2 κ ρ s (row i.val) n a z = 0 := by
      dsimp only [row, physicalFieldBarePlanarSmoothChart]
      rw [sourcedJetChartOfDegree_decode]
      simp only [sourcedJetRowsOfDegree, dite_eq_right hij, Pi.zero_apply]
    change sourcedJetChartDecode Γ src 2 κ ρ s
      ((∏ v, X (i.val.2.1 v)) • row i.val) n a z = 0
    simp only [sourcedJetChartDecode, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    change (∏ v, X (i.val.2.1 v)) * sourcedJetChartDecode Γ src 2 κ ρ s (row i.val) n a z = 0
    rw [hRow, mul_zero]
  simp only [jetKernelOneStepAlternating, hZero, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3
