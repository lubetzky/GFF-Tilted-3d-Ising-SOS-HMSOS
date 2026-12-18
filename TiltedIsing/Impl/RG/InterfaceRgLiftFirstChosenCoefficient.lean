-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySelectedCompletion
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleChoice
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCoefficientAgreement
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleAuxiliaryMatching
import TiltedIsing.Impl.RG.InterfaceRgAdmissiblePhysicalCompletion
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedAnalysis

/-! # The lift-first coefficient on represented torus patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))

private theorem sectorCoefficient_eq_onTorus
    (M : HoneycombTorusMatching (diagonalLattice n a b))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P : RGTorusPattern T) (hP : hmsosRgPattern T n a b hΛ P.val ⊆ canonicalMatchingTiles M) :
    let S := interfaceMatchingSectorOf n a b hn M
    let s := U.sectorEquiv.symm S
    ∀ hperiod : rgPeriodLattice T.basis =
        diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂,
      auxiliaryLiftFirstRgSectorCoefficient U s t β L hL R hR T hperiod P =
        auxiliaryLiftFirstCoefficientOnTorus U hn M t β L hL R hR
          (hmsosRgPattern T n a b hΛ P.val) := by
  intro S s hperiod
  let Q := hmsosRgPattern T n a b hΛ P.val
  let TileOf (D : InterfaceMatchingSector) := PeriodicTile D.n D.Θ₁ D.Θ₂
  let hS : U.sectorEquiv s = S := U.sectorEquiv.apply_symm_apply S
  have coords (D : InterfaceMatchingSector) (hD : D = S)
      (hDΛ : rgPeriodLattice T.basis = diagonalLattice D.n D.Θ₁ D.Θ₂) :
      let QD := hmsosRgPattern T D.n D.Θ₁ D.Θ₂ hDΛ P.val
      QD = Q.map (Equiv.cast (congrArg TileOf hD.symm)).toEmbedding ∧
        QD = cast (congrArg (fun D => Finset (TileOf D)) hD.symm) Q ∧
        QD ⊆ canonicalMatchingTiles D.matching := by
    subst D
    exact ⟨Finset.map_refl.symm, rfl, hP⟩
  obtain ⟨hmap, hcast, hsub⟩ := coords (U.sectorEquiv s) hS hperiod
  unfold auxiliaryLiftFirstRgSectorCoefficient auxiliaryLiftFirstCoefficientOnTorus
  dsimp only
  by_cases h : AuxiliarySectorVerticalActive (U.sectorEquiv s)
  · rw [ite_eq_left h, ite_eq_left h, auxiliaryLiftFirstActiveTileCoefficient_eq_tileSummandSum U s t β L hL R hR _ hsub]
    exact congrArg (fun W => ∑' B, auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR W B) hmap
  · rw [ite_eq_right h, ite_eq_right h]
    unfold auxiliaryReferenceCoefficientOnTorus
    exact congrArg (auxiliaryReferenceTileCoefficient U s t) hcast

/-- The lift-first chosen coefficient on the represented part of the
prescribed-sector torus (Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). The zero value off that
domain is for this reader. The all-sector family also needs a planar
extension rule. The scales are bounded below by two at low temperatures. -/
def interfaceRgChosenCoefficientLiftFirst
    (β t : ℝ) (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P : RGTorusPattern T) : ℝ :=
  if h : InterfaceRgPatternRepresented T hΛ P then
    auxiliaryLiftFirstCoefficientOnTorus U hn h.choose.val t β
      (max 2 ⌈β ^ (1 / 10 : ℝ)⌉₊) (le_max_left _ _)
      (max 2 (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ)) (le_max_left _ _)
      (hmsosRgPattern T n a b hΛ P.val)
  else 0

/-- For a represented pattern, the lift-first reader equals the coefficient
on any containing physical matching at the manuscript scales. -/
theorem interfaceRgChosenCoefficientLiftFirst_eq_on_matching
    (β t : ℝ) (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : (2 : ℝ) ≤ (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ))
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (M : RootingVolumeTorusTiling n a b) (P : RGTorusPattern T)
    (hP : P.val ⊆ (coefficientRgPhysicalSectorEquiv n a b hΛ M).val.val) :
    let S := interfaceMatchingSectorOf n a b hn M.val
    let s := U.sectorEquiv.symm S
    ∀ hperiod : rgPeriodLattice T.basis =
        diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂,
      interfaceRgChosenCoefficientLiftFirst U hn β t T hΛ P =
        auxiliaryLiftFirstRgSectorCoefficient U s t β _ hL _ hR T hperiod P := by
  intro S s hperiod
  have hex : InterfaceRgPatternRepresented T hΛ P :=
    ⟨M, (interfaceRgMatchingEdges_eq_physicalSector hΛ M).symm ▸ hP⟩
  have contained (N : RootingVolumeTorusTiling n a b)
      (hN : P.val ⊆ (coefficientRgPhysicalSectorEquiv n a b hΛ N).val.val) :
      hmsosRgPattern T n a b hΛ P.val ⊆ canonicalMatchingTiles N.val := by
    have hedges := interfaceRgMatchingEdges_eq_physicalSector hΛ N
    rw [sosPhysicalImageReference_descend N] at hedges
    exact (interfaceRgTorusPattern_containment_of_matching_image T n a b hΛ N.val _
      (interfaceRgMatchingEdges_image T n a b hΛ N.val) P).mp (hedges.symm ▸ hN)
  have hN := contained hex.choose
    (interfaceRgMatchingEdges_eq_physicalSector hΛ hex.choose ▸ hex.choose_spec)
  let Q := hmsosRgPattern T n a b hΛ P.val
  have scales (L' : ℕ) (hL' : 2 ≤ L') (R' : ℝ) (hR' : 2 ≤ R')
      (eL : L' = ⌈β ^ (1 / 10 : ℝ)⌉₊) (eR : R' = (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ)) :
      auxiliaryLiftFirstCoefficientOnTorus U hn hex.choose.val t β L' hL' R' hR' Q =
        auxiliaryLiftFirstCoefficientOnTorus U hn hex.choose.val t β _ hL _ hR Q := by
    subst L'
    subst R'
    rfl
  unfold interfaceRgChosenCoefficientLiftFirst
  rw [dite_eq_left hex, scales _ _ _ _ (max_eq_right hL) (max_eq_right hR),
    sectorCoefficient_eq_onTorus U hn M.val t β _ hL _ hR T hΛ P (contained M hP) hperiod]
  exact auxiliaryLiftFirstCoefficientOnTorus_eq_of_commonWindow U hn hex.choose.val M.val
    t β hB _ hL _ hR _ hN (contained M hP) (hmsosRgPattern_connected T n a b hΛ P)

/-- The chosen lift-first coefficients give the physical image mass on the
whole selected sector. The threshold is uniform in the chosen RG family,
the torus parameters and the matching. -/
theorem interfaceImageMass_eq_liftFirstChosenCompletion_on_selectedTorus :
    ∀ᶠ β : ℝ in atTop, ∀ (F : RGAdmissible (ℝ × ℝ)) {n a b : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (hd : (n, a, b) ∈ F.diagonalTori)
      (M : RootingVolumeTorusTiling n a b),
      let T := coefficientRgSelectedDiagonalTorus F n a b hd
      let hΛ := coefficientRgSelectedDiagonalTorus_lattice F n a b hd
      ENNReal.ofReal (rgTorusPatternCompletion
        (interfaceRgChosenCoefficientLiftFirst U hn β β T hΛ)
        (coefficientRgPhysicalSectorEquiv n a b hΛ M).val.val) =
          interfaceImageMass U β hn M := by
  filter_upwards [interfaceImageMass_eq_liftFirstRgCompletion_on_selectedTorus U,
    historyBudget_tendsto_atTop.eventually_ge_atTop (C₀ : ℝ)] with β hcomp hB
  intro F n a b hn hd M
  dsimp only
  obtain ⟨hL, hR, hmatch⟩ := hcomp F hn hd
  have hmass := (hmatch M).2.2
  refine (congrArg ENNReal.ofReal (interfaceRgTorusCompletion_eq_of_coefficients _ _ _ ?_)).trans hmass
  intro P hP
  exact interfaceRgChosenCoefficientLiftFirst_eq_on_matching U hn β β
    (mul_le_mul_of_nonneg_left hB (by norm_num)) hL hR _ _ M P hP _

/-- The torus-extendable branch of the lift-first Step 4 coefficient
(Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). The caller supplying the planar extension rule
must use this reader on every pattern occurring in a torus matching. -/
def interfaceRgTorusExtendableCoefficientLiftFirst
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P : RGTorusPattern T) : ℝ :=
  let Q := hmsosRgPattern T n a b hΛ P.val
  if h : ∃ M : HoneycombTorusMatching (diagonalLattice n a b), Q ⊆ canonicalMatchingTiles M then
    auxiliaryLiftFirstCoefficientOnTorus U hn h.choose t β L hL R hR Q
  else 0

/-- The torus-extendable reader has the same coefficient on every
containing reference, including auxiliary sectors. -/
theorem interfaceRgTorusExtendableCoefficientLiftFirst_eq_on_matching
    (t β : ℝ) (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (M : HoneycombTorusMatching (diagonalLattice n a b)) (P : RGTorusPattern T)
    (hP : hmsosRgPattern T n a b hΛ P.val ⊆ canonicalMatchingTiles M) :
    interfaceRgTorusExtendableCoefficientLiftFirst U hn t β L hL R hR T hΛ P =
      auxiliaryLiftFirstCoefficientOnTorus U hn M t β L hL R hR
        (hmsosRgPattern T n a b hΛ P.val) := by
  have he : ∃ N : HoneycombTorusMatching (diagonalLattice n a b),
      hmsosRgPattern T n a b hΛ P.val ⊆ canonicalMatchingTiles N := ⟨M, hP⟩
  unfold interfaceRgTorusExtendableCoefficientLiftFirst
  rw [dite_eq_left he]
  exact auxiliaryLiftFirstCoefficientOnTorus_eq_of_commonWindow U hn he.choose M
    t β hB L hL R hR _ he.choose_spec hP (hmsosRgPattern_connected T n a b hΛ P)

/-- The all-matching branch supplies the coefficient of the 
base contract on every represented physical pattern. -/
theorem interfaceRgTorusExtendableCoefficientLiftFirst_eq_chosen
    (β t : ℝ) (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : (2 : ℝ) ≤ (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ))
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P : RGTorusPattern T) (hP : InterfaceRgPatternRepresented T hΛ P) :
    interfaceRgTorusExtendableCoefficientLiftFirst U hn t β _ hL _ hR T hΛ P =
      interfaceRgChosenCoefficientLiftFirst U hn β t T hΛ P := by
  obtain ⟨M, hM⟩ := hP
  have hE := interfaceRgMatchingEdges_eq_physicalSector hΛ M
  rw [sosPhysicalImageReference_descend M] at hM hE
  have hQ := (interfaceRgTorusPattern_containment_of_matching_image T n a b hΛ M.val _
    (interfaceRgMatchingEdges_image T n a b hΛ M.val) P).mp hM
  let S := interfaceMatchingSectorOf n a b hn M.val
  let s := U.sectorEquiv.symm S
  have hs : rgPeriodLattice T.basis =
      diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ := by
    rw [U.sectorEquiv.apply_symm_apply S]
    exact hΛ
  rw [interfaceRgTorusExtendableCoefficientLiftFirst_eq_on_matching U hn t β hB
      _ hL _ hR T hΛ M.val P hQ,
    interfaceRgChosenCoefficientLiftFirst_eq_on_matching U hn β t hB hL hR
      T hΛ M P (hE ▸ hM) hs,
    sectorCoefficient_eq_onTorus U hn M.val t β _ hL _ hR T hΛ P hQ hs]

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 1 of the proof of Proposition 4.15 [`st:interface-completion-bounds`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- A common lower bound on the weight temperature is chosen before
-- the torus, geometry scales and matching. The coefficient has
-- strictly positive completion on every perfect matching.
theorem interfaceRgTorusExtendableCompletionLiftFirst_pos_and_eq_primitive :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (β : ℝ) (_ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
      (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
      (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
      (M : RGTorusPerfectEdgeMatching T),
      let Z := rgTorusPatternCompletion
        (interfaceRgTorusExtendableCoefficientLiftFirst U hn t β L hL R hR T hΛ) M.val
      0 < Z ∧ ENNReal.ofReal Z = interfaceRgAuxiliaryPrimitiveWeight U t T n a b hn hΛ M := by
  obtain ⟨t₀, h₀⟩ := interfaceLiftFirstRgSectorCompletion_pos U
  obtain ⟨t₁, h₁⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_rgCompletion U
  refine ⟨max t₀ t₁, ?_⟩
  intro t ht β hB L hL R hR n a b hn T hΛ M
  let A := interfaceRgDecodeMatching T n a b hΛ M
  let S := interfaceMatchingSectorOf n a b hn A
  let s := U.sectorEquiv.symm S
  have hS : U.sectorEquiv s = S := U.sectorEquiv.apply_symm_apply S
  let hp : rgPeriodLattice T.basis =
      diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ := by
    rw [hS]
    exact hΛ
  have edges (D : InterfaceMatchingSector) (hD : D = S)
      (hDΛ : rgPeriodLattice T.basis = diagonalLattice D.n D.Θ₁ D.Θ₂) :
      interfaceRgMatchingEdges T D.n D.Θ₁ D.Θ₂ hDΛ D.matching = M.val := by
    subst D
    exact interfaceRgMatchingEdges_decode T n a b hΛ M
  have hpos := h₀ t ((le_max_left _ _).trans ht) s β L hL R hR T hp
  have hprimitive := h₁ t ((le_max_right _ _).trans ht) s β L hL R hR T hp
  dsimp only at hpos hprimitive
  rw [edges (U.sectorEquiv s) hS hp] at hpos hprimitive
  dsimp only
  rw [interfaceRgTorusCompletion_eq_of_coefficients M.val _
    (auxiliaryLiftFirstRgSectorCoefficient U s t β L hL R hR T hp)]
  · exact ⟨hpos, hprimitive.symm⟩
  · intro P hP
    have hQ := (interfaceRgTorusPattern_containment_of_matching_image T n a b hΛ A M.val
      (interfaceRgDecodeMatching_tiles T n a b hΛ M) P).mp hP
    rw [interfaceRgTorusExtendableCoefficientLiftFirst_eq_on_matching U hn t β hB
      L hL R hR T hΛ A P hQ,
      sectorCoefficient_eq_onTorus U hn A t β L hL R hR T hΛ P hQ hp]

end
end TiltedIsing.Impl.RG
