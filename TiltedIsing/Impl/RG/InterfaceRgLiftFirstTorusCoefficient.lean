-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstSmallCoefficient
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstChosenCoefficient

/-! # The complete Step 4 torus coefficient with the small-pattern branch -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

/-- A black tile of the connected window supplies a lift center in the covered region. -/
theorem liftFirst_exists_liftCenter {n a b : ℕ+}
    (W : Finset (PeriodicTile n a b)) (hW : PeriodicBlackAnchored W)
    (hc : ((honeycombTorus n a b).induce (periodicPatternSupport n a b W : Set _)).Connected) :
    ∃ center : DiagonalPoint, flatTorusProjection n a b center ∈
      torusCoveredRegion n a b (periodicTilePattern n a b W : Set _) := by
  have hne : W.Nonempty := by
    by_contra hn
    have h₀ : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨v⟩ := hc.nonempty
    simpa [h₀, periodicPatternSupport] using v.property
  obtain ⟨q, hq⟩ := hne
  obtain ⟨e, he, _, hcode⟩ := periodicBlackTile_exists_edge q (hW q hq)
  exact ⟨triangleCenter e.1, selectedTile_centroid_mem_region W e he (hcode ▸ hq) e.1 (Or.inl rfl)⟩

/-- The canonical cutoff leaves room for the full lifted sheet and one adjacent layer. -/
theorem liftFirst_smallSheet_enoughRoom (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n : ℕ+} (hn : 1000 ≤ (n : ℕ)) :
    6 * (periodicLocalityCutoff K hK * (n : ℕ) + 2) < (n : ℕ) := by
  have hnR : (1000 : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
  have hcut := mul_le_mul_of_nonneg_right (periodicLocalityCutoff_le K hK)
    (Nat.cast_nonneg (α := ℝ) (n : ℕ))
  linarith

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
variable {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ))
variable (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
variable (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
variable (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)

-- Statement (Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- The small-diameter branch uses the geometric planar lift. For larger
-- patterns the sum is evaluated on a containing torus matching whenever
-- one exists. The signed sum always indexes one exact final group.
def interfaceRgTorusCoefficientLiftFirst (P : RGTorusPattern T) : ℝ :=
  let W := hmsosRgPattern T n a b hΛ P.val
  let hc := hmsosRgPattern_connected T n a b hΛ P
  let hn' : 3 ≤ (n : ℕ) := by omega
  if hs : IsSmallCanonicalPattern K hK W then
    let hcenter := liftFirst_exists_liftCenter W (hmsosRgPattern_black T n a b hΛ P.val) hc
    auxiliaryLiftFirstSmallCoefficient U hn' W hc hcenter.choose (periodicLocalityCutoff K hK * (n : ℕ))
      (liftFirst_smallSheet_enoughRoom K hK hn) hs hcenter.choose_spec t β hβ L hL R hR
  else interfaceRgTorusExtendableCoefficientLiftFirst U hn' t β L hL R hR T hΛ P

/-- On every pattern in a torus matching, the complete Step 4 reader
and the torus-extendable reader have the same signed value. -/
theorem interfaceRgTorusCoefficientLiftFirst_eq_of_contained
    (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : RGTorusPattern T) (hP : hmsosRgPattern T n a b hΛ P.val ⊆ canonicalMatchingTiles M) :
    interfaceRgTorusCoefficientLiftFirst U K hK hn t β hβ L hL R hR T hΛ P =
      interfaceRgTorusExtendableCoefficientLiftFirst U (by omega : 3 ≤ (n : ℕ)) t β L hL R hR T hΛ P := by
  unfold interfaceRgTorusCoefficientLiftFirst
  dsimp only
  split
  · rename_i hs
    let W := hmsosRgPattern T n a b hΛ P.val
    let hc := hmsosRgPattern_connected T n a b hΛ P
    let c := liftFirst_exists_liftCenter W (hmsosRgPattern_black T n a b hΛ P.val) hc
    exact (auxiliaryLiftFirstSmallCoefficient_eq_on_matching U (by omega) W hc c.choose
      (periodicLocalityCutoff K hK * (n : ℕ)) (liftFirst_smallSheet_enoughRoom K hK hn)
      hs c.choose_spec t β hβ L hL R hR M hP).trans
        (interfaceRgTorusExtendableCoefficientLiftFirst_eq_on_matching U (by omega) t β hβ
          L hL R hR T hΛ M P hP).symm
  · rfl

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 1 of the proof of Proposition 4.15 [`st:interface-completion-bounds`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- Uniformly above a common inverse-temperature threshold, the complete
-- torus reader has strictly positive completion on every matching and
-- its completion is the exact footprint-independent primitive weight.
theorem interfaceRgTorusCompletionLiftFirst_pos_and_eq_primitive :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
      (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ)) (T : RGTorusShape)
      (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
      (M : RGTorusPerfectEdgeMatching T),
      let Z := rgTorusPatternCompletion
        (interfaceRgTorusCoefficientLiftFirst U K hK hn t β hβ L hL R hR T hΛ) M.val
      0 < Z ∧ ENNReal.ofReal Z =
        interfaceRgAuxiliaryPrimitiveWeight U t T n a b (by omega : 3 ≤ (n : ℕ)) hΛ M := by
  obtain ⟨t₀, h₀⟩ := interfaceRgTorusExtendableCompletionLiftFirst_pos_and_eq_primitive U
  refine ⟨t₀, ?_⟩
  intro t ht β hβ L hL R hR n a b hn T hΛ M
  let hn' : 3 ≤ (n : ℕ) := by omega
  dsimp only
  rw [interfaceRgTorusCompletion_eq_of_coefficients M.val _
    (interfaceRgTorusExtendableCoefficientLiftFirst U hn' t β L hL R hR T hΛ)]
  · exact h₀ t ht β hβ L hL R hR hn' T hΛ M
  · intro P hP
    let M' := interfaceRgDecodeMatching T n a b hΛ M
    have hQ := (interfaceRgTorusPattern_containment_of_matching_image T n a b hΛ M' M.val
      (interfaceRgDecodeMatching_tiles T n a b hΛ M) P).mp hP
    exact interfaceRgTorusCoefficientLiftFirst_eq_of_contained U K hK hn t β hβ L hL R hR
      T hΛ M' P hQ

omit L in
/-- At the source enlargement scales, the complete reader agrees with
the coefficient required by the base-family field on every
represented physical pattern. -/
theorem interfaceRgTorusCoefficientLiftFirst_eq_chosen
    (hL' : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR' : (2 : ℝ) ≤ (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ))
    (P : RGTorusPattern T) (hP : InterfaceRgPatternRepresented T hΛ P) :
    interfaceRgTorusCoefficientLiftFirst U K hK hn t β hβ _ hL' _ hR' T hΛ P =
      interfaceRgChosenCoefficientLiftFirst U ((by decide : (3 : ℕ) ≤ 1000).trans hn) β t T hΛ P := by
  obtain ⟨M, hM⟩ := hP
  rw [sosPhysicalImageReference_descend M] at hM
  have hQ := (interfaceRgTorusPattern_containment_of_matching_image T n a b hΛ M.val _
    (interfaceRgMatchingEdges_image T n a b hΛ M.val) P).mp hM
  exact (interfaceRgTorusCoefficientLiftFirst_eq_of_contained U K hK hn t β hβ
    _ hL' _ hR' T hΛ M.val P hQ).trans
    (interfaceRgTorusExtendableCoefficientLiftFirst_eq_chosen U ((by decide : (3 : ℕ) ≤ 1000).trans hn) β t hβ
      hL' hR' T hΛ P ⟨M, by rwa [sosPhysicalImageReference_descend M]⟩)

end
end TiltedIsing.Impl.RG
