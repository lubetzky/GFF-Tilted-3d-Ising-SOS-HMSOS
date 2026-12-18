-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffJointWindow
public import TiltedIsing.Impl.Ising.JointCutoffWindowMargin
public import TiltedIsing.Impl.Ising.RestrictedGasTransport
public import TiltedIsing.Impl.Ising.RestrictedGasFiniteCarrierTransport
public import TiltedIsing.Impl.Ising.ContourKernelMixingTransport
import Mathlib.Tactic

/-! # The conditional window law of a finite-cylinder interface as a finite contour gas

For an erased interface `I` of the finite cylinder of height `N`, the compatible contour families
of `eq:ising-one-sheet-gas` (eq. (6.39) [`eq:ising-U-size`]) are in weight- and
observable-preserving bijection with the allowed families of the finite-height contour gas on the
matching cylinder of any compatible matching, restricted to the contours compatible with the
descended reference configuration of `I`. Hence the finite-cylinder window law of the joint
observation of the proof of Proposition 6.26 [`prop:ising-joint-cutoff`] is the finite-height gas window law
`matchingSectorFiniteHeightReferenceWindowPMF` transported along the window map.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory
open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

/-- The finite-height contour embedding into the common matching-cylinder carrier. -/
def isingFiniteHeightContourEmbedding {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ) :
    IsingContour n Θ₁ Θ₂ N ↪ MatchingSectorContour n Θ₁ Θ₂ M :=
  (isingFiniteHeightContourEquiv M hM N).toEmbedding.trans (Function.Embedding.subtype _)

theorem isingFiniteHeightContourEmbedding_apply {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ) (γ : IsingContour n Θ₁ Θ₂ N) :
    isingFiniteHeightContourEmbedding M hM N γ =
      isingContourToMatchingSector n Θ₁ Θ₂ N M hM γ := rfl

/-- The reference configuration of an erased interface on the matching cylinder. -/
def isingErasureInterfaceReference {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool :=
  (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM).reference

theorem isingErasureInterfaceReference_mk {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (c : Cube) :
    isingErasureInterfaceReference I M hM (QuotientAddGroup.mk c) = I.1.1 c := by
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let τ : Cube → Bool := I.1.1
  have hperiod : ∀ v ∈ matchingPeriodLattice P, Function.Periodic τ v := by
    intro v hv c₀
    have hper : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v := by
      apply (Lozenge.mem_physicalLattice n Θ₁ Θ₂ v).mp
      rw [← contourSectorLattice_eq_physicalLattice n Θ₁ Θ₂ M hM]
      exact hv
    exact (TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ N τ I.1.2
      (show TiltedIsing.InPeriodLattice n Θ₁ Θ₂ ((c₀ + v) - c₀) by simpa using hper)).symm
  change finiteCylinderConfigDescend P τ (QuotientAddGroup.mk c) = τ c
  exact finiteCylinderConfigDescend_mk P τ hperiod c

/-- The finite-height gas carrier of the matching cylinder. -/
abbrev jointWindowGas (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : ContourGasCarrier :=
  cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)

/-- A common-carrier contour is allowed by the interface-compatible finite-height cutoff exactly
when it is the image of a finite-height Ising contour avoiding the interface. -/
theorem mem_finiteHeightReferenceCutoff_iff {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (η : MatchingSectorContour n Θ₁ Θ₂ M) :
    η ∈ matchingSectorFiniteHeightReferenceCutoff M hM N
        (isingErasureInterfaceReference I M hM) ↔
      ∃ γ : IsingContour n Θ₁ Θ₂ N,
        isingFiniteHeightContourEmbedding M hM N γ = η ∧
          ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1) := by
  classical
  let e := isingFiniteHeightContourEquiv M hM N
  let Fi := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM
  have hcompat (γ : IsingContour n Θ₁ Θ₂ N) :
      matchingSectorContourCompatibleWithReference Fi.reference
          (isingContourToMatchingSector n Θ₁ Θ₂ N M hM γ) ↔
        ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1) := by
    rw [MatchingCylinderFiniteInterface.compatible_iff_support,
      isingContourInterfaceContact_iff_common N N I M hM γ]
  letI : Finite (IsingContour n Θ₁ Θ₂ N) := isingContours_finite n Θ₁ Θ₂ N
  letI : Finite (MatchingSectorFiniteHeightContour M N) :=
    Finite.of_injective e.symm e.symm.injective
  letI : Fintype (MatchingSectorFiniteHeightContour M N) := Fintype.ofFinite _
  unfold matchingSectorFiniteHeightReferenceCutoff
  constructor
  · intro h
    obtain ⟨ξ, hξ, hξη⟩ := Finset.mem_map.mp h
    have hξc : matchingSectorContourCompatibleWithReference
        (isingErasureInterfaceReference I M hM) ξ.1 := (Finset.mem_filter.mp hξ).2
    refine ⟨e.symm ξ, ?_, ?_⟩
    · change (e (e.symm ξ)).1 = η
      rw [e.apply_symm_apply]
      exact hξη
    · rw [← hcompat]
      change matchingSectorContourCompatibleWithReference Fi.reference (e (e.symm ξ)).1
      rw [e.apply_symm_apply]
      exact hξc
  · rintro ⟨γ, hγη, hγ⟩
    refine Finset.mem_map.mpr ⟨e γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (hcompat γ).mpr hγ
    · exact hγη

/-- The allowed finite-height gas families over the interface-compatible cutoff. -/
abbrev jointWindowGasFamily {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :=
  GasAllowedFamily (G := jointWindowGas n Θ₁ Θ₂ M)
    ((matchingSectorFiniteHeightReferenceCutoff M hM N
      (isingErasureInterfaceReference I M hM) : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
      Set (MatchingSectorContour n Θ₁ Θ₂ M))

/-- The compatible contour families of an erased interface, mapped into the gas families. -/
def jointWindowFamilyMap {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) : jointWindowGasFamily I M hM := by
  refine ⟨⟨F.1.map (isingFiniteHeightContourEmbedding M hM N), ?_⟩, ?_⟩
  · intro η hη ξ hξ hne
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hη)
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hξ)
    have hne' : γ ≠ δ := fun h => hne (by rw [h])
    intro hbad
    exact F.2.1 γ hγ δ hδ hne'
      ((isingContoursIncompatible_iff n Θ₁ Θ₂ N M hM γ δ).mpr hbad)
  · intro η hη
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hη)
    exact Finset.mem_coe.mpr ((mem_finiteHeightReferenceCutoff_iff I M hM _).mpr
      ⟨γ, rfl, F.2.2 γ hγ⟩)

theorem jointWindowFamilyMap_bijective {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    Function.Bijective (jointWindowFamilyMap I M hM) := by
  classical
  constructor
  · intro F F' h
    apply Subtype.ext
    have h1 : F.1.map (isingFiniteHeightContourEmbedding M hM N) =
        F'.1.map (isingFiniteHeightContourEmbedding M hM N) :=
      congrArg (fun X : jointWindowGasFamily I M hM => X.1.1) h
    exact Finset.map_injective _ h1
  · intro X
    let emb := isingFiniteHeightContourEmbedding M hM N
    have hsub : ∀ η ∈ X.1.1, ∃ γ : IsingContour n Θ₁ Θ₂ N,
        emb γ = η ∧ ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1) := by
      intro η hη
      have := X.2 (Finset.mem_coe.mpr hη)
      exact (mem_finiteHeightReferenceCutoff_iff I M hM η).mp (Finset.mem_coe.mp this)
    let F₀ : Finset (IsingContour n Θ₁ Θ₂ N) :=
      X.1.1.preimage emb emb.injective.injOn
    have hF₀ : F₀.map emb = X.1.1 := by
      ext η
      rw [Finset.mem_map]
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact Finset.mem_preimage.mp hγ
      · intro hη
        obtain ⟨γ, hγ1, -⟩ := hsub η hη
        exact ⟨γ, Finset.mem_preimage.mpr (by rw [hγ1]; exact hη), hγ1⟩
    have hF₀mem : ∀ γ ∈ F₀, ¬ contourIncompatibleWithInterface γ
        (disagreementBonds I.1.1) := by
      intro γ hγ
      have hγ' : emb γ ∈ X.1.1 := Finset.mem_preimage.mp hγ
      obtain ⟨γ', hγ'eq, hγ'ok⟩ := hsub _ hγ'
      have : γ' = γ := emb.injective hγ'eq
      subst this
      exact hγ'ok
    have hcompat : IsCompatibleContourFamily F₀ := by
      intro γ hγ δ hδ hne hbad
      have hγ' : emb γ ∈ X.1.1 := Finset.mem_preimage.mp hγ
      have hδ' : emb δ ∈ X.1.1 := Finset.mem_preimage.mp hδ
      have hne' : emb γ ≠ emb δ := fun h => hne (emb.injective h)
      exact (X.1.2 (Finset.mem_coe.mpr hγ') (Finset.mem_coe.mpr hδ') hne')
        ((isingContoursIncompatible_iff n Θ₁ Θ₂ N M hM γ δ).mp hbad)
    refine ⟨⟨F₀, hcompat, hF₀mem⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hF₀

/-- The weight-preserving bijection of compatible contour families with gas families. -/
def jointWindowFamilyEquiv {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I ≃ jointWindowGasFamily I M hM :=
  Equiv.ofBijective _ (jointWindowFamilyMap_bijective I M hM)

theorem jointWindowFamilyEquiv_val {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) :
    (jointWindowFamilyEquiv I M hM F).1.1 =
      F.1.map (isingFiniteHeightContourEmbedding M hM N) := rfl

/-- The product activity of a compatible contour family is the gas weight of its image. -/
theorem jointWindowFamilyEquiv_weight (β : ℝ) {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) :
    ENNReal.ofReal (isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N I F) =
      familyWeight (jointWindowGas n Θ₁ Θ₂ M) (contourBoltzmannActivity β)
        (jointWindowFamilyEquiv I M hM F).1 := by
  have hcont (γ : IsingContour n Θ₁ Θ₂ N) :
      ENNReal.ofReal (contourActivity n Θ₁ Θ₂ N β γ) =
        (contourBoltzmannActivity β (isingFiniteHeightContourEmbedding M hM N γ) : ENNReal) := by
    have hact := isingContourToMatchingSector_activity n Θ₁ Θ₂ N M hM β γ
    have : (contourBoltzmannActivity β (isingFiniteHeightContourEmbedding M hM N γ) : ℝ) =
        contourActivity n Θ₁ Θ₂ N β γ := hact
    rw [← this]
    simp [ENNReal.ofReal_coe_nnreal]
  have hprod : ∏ D ∈ F.1.map (isingFiniteHeightContourEmbedding M hM N),
      (contourBoltzmannActivity β D : ENNReal) =
      ∏ γ ∈ F.1, (contourBoltzmannActivity β
        (isingFiniteHeightContourEmbedding M hM N γ) : ENNReal) := Finset.prod_map _ _ _
  unfold isingInterfaceContourFamilyWeight
  rw [ENNReal.ofReal_prod_of_nonneg (s := F.1)
    (f := fun γ => contourActivity n Θ₁ Θ₂ N β γ) (fun γ _ => Real.exp_nonneg _)]
  rw [Finset.prod_congr rfl (fun γ _ => hcont γ)]
  exact hprod.symm

/-- The pullback of a spin configuration on the quotient window to the planar window, along
the placement of the planar window on the root column at height `h`. -/
def jointWindowPullback {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (A : Finset Cube) (h : ℤ) :
    (jointWindowQuotientImage M A h → Bool) → (A → Bool) :=
  fun s a => s ⟨QuotientAddGroup.mk (a.1 + (0, 0, h)), Finset.mem_image_of_mem _ a.2⟩

/-- The filling of a finite family is the parity of the number of its members whose filling
contains the cube. -/
theorem jointWindow_contourFamilyFilling_eq
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (F : Finset (IsingContour n Θ₁ Θ₂ H)) (c : Cube) :
    contourFamilyFilling n Θ₁ Θ₂ H F c =
      decide ((F.filter fun γ => contourFilling n Θ₁ Θ₂ H γ c = true).card % 2 = 1) := by
  classical
  let P : IsingContour n Θ₁ Θ₂ H → Bool := fun γ =>
    contourFilling n Θ₁ Θ₂ H γ c
  have hfold (l : List (IsingContour n Θ₁ Θ₂ H)) :
      (l.foldr (fun γ τ x => contourFilling n Θ₁ Θ₂ H γ x ^^ τ x)
        (fun _ => false)) c = decide ((l.filter P).length % 2 = 1) := by
    induction l with
    | nil => simp [P]
    | cons γ l ih =>
      by_cases hp : P γ = true
      · have hmodlt : (l.filter P).length % 2 < 2 :=
          Nat.mod_lt _ (by norm_num)
        by_cases hmod : (l.filter P).length % 2 = 1
        · have hnext : ((l.filter P).length + 1) % 2 = 0 := by omega
          simp [List.foldr_cons, hp, ih, P, hmod, hnext]
        · have hzero : (l.filter P).length % 2 = 0 := by omega
          have hnext : ((l.filter P).length + 1) % 2 = 1 := by omega
          simp [List.foldr_cons, hp, ih, P, hmod, hzero, hnext]
      · simp [List.foldr_cons, hp, ih, P]
  have hcard : (F.filter fun γ => P γ = true).card =
      (F.toList.filter P).length := by
    have h := List.Nodup.card_eq_countP (l := F.toList)
      (P := fun γ => P γ = true) (Finset.nodup_toList F)
    simpa [List.countP_eq_length_filter, P] using h
  simpa [contourFamilyFilling, contourListFilling, P, hcard] using hfold F.toList

/-- The window spins of a compatible contour family are the gas window spins of its image,
read at the quotient classes of the window cubes. -/
theorem jointWindowFamilyEquiv_window {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (A : Finset Cube) (h : ℤ)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) :
    (fun a : A => contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1 (a.1 + (0, 0, h))) =
      jointWindowPullback M A h
        (contourWindowSpins (isingErasureInterfaceReference I M hM)
          (jointWindowQuotientImage M A h) (jointWindowFamilyEquiv I M hM F).1.1) := by
  classical
  funext a
  set c : Cube := a.1 + (0, 0, h) with hc
  have hfilter : ((F.1.map (isingFiniteHeightContourEmbedding M hM N)).filter
      fun η => filling η (QuotientAddGroup.mk c) = true) =
      (F.1.filter fun γ => contourFilling n Θ₁ Θ₂ N γ c = true).map
        (isingFiniteHeightContourEmbedding M hM N) := by
    rw [Finset.filter_map]
    congr 1
    ext γ
    simp only [Finset.mem_filter, Function.comp_apply]
    rw [isingFiniteHeightContourEmbedding_apply,
      isingContourToMatchingSector_filling n Θ₁ Θ₂ N M hM γ c]
  change contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1 c =
    contourWindowSpins (isingErasureInterfaceReference I M hM)
      (jointWindowQuotientImage M A h) (jointWindowFamilyEquiv I M hM F).1.1
      ⟨QuotientAddGroup.mk c, Finset.mem_image_of_mem _ a.2⟩
  unfold contourWindowSpins contourFamilyToggle
  simp only
  rw [jointWindowFamilyEquiv_val, hfilter, Finset.card_map,
    isingErasureInterfaceReference_mk, jointWindow_contourFamilyFilling_eq]

/-- The unnormalized probability of an atom, read from the finite weights. -/
theorem isingLawOfWeights_eq_toMeasure_normalize {α Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (w : α → ℝ) (obs : α → Ω)
    (h0 : (∑' a, ENNReal.ofReal (w a)) ≠ 0) (htop : (∑' a, ENNReal.ofReal (w a)) ≠ ⊤) :
    isingLawOfWeights w obs =
      ((PMF.normalize (fun a => ENNReal.ofReal (w a)) h0 htop).map obs).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro ω
  rw [isingLawOfWeights_apply w obs {ω} (measurableSet_singleton ω),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), PMF.map_apply]
  simp only [PMF.normalize_apply]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  by_cases hω : ω = obs a
  · simp [hω, mul_comm]
  · simp [hω, Ne.symm hω]

/-- The finite-cylinder conditional window law of an erased interface: the compatible
contour-family gas, observed at the window `A` placed at vertical height `h`. -/
def isingErasureInterfaceWindowLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) (A : Finset Cube) (h : ℤ) : Measure (A → Bool) :=
  isingLawOfWeights (isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N I)
    (fun F => fun a : A => contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1 (a.1 + (0, 0, h)))

/-- **The finite-cylinder window law is the finite-height gas window law.**
For every erased interface `I` of the cylinder of height `N`, every compatible matching `M`, and
every window `A` placed at height `h`, the conditional window law is the finite-height gas law
`matchingSectorFiniteHeightReferenceWindowPMF` at the descended reference of `I`, transported
along the window map (eq. (6.39) [`eq:ising-U-size`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem isingErasureInterfaceWindowLaw_eq_gas (β : ℝ) {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (A : Finset Cube) (h : ℤ) :
    isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N I A h =
      ((matchingSectorFiniteHeightReferenceWindowPMF β M hM N
        (isingErasureInterfaceReference I M hM) (jointWindowQuotientImage M A h)).toMeasure).map
        (jointWindowPullback M A h) := by
  classical
  let G := jointWindowGas n Θ₁ Θ₂ M
  let z : G.Carrier → NNReal := contourBoltzmannActivity β
  let S := matchingSectorFiniteHeightReferenceCutoff M hM N (isingErasureInterfaceReference I M hM)
  let L : Set G.Carrier := (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
  let e := jointWindowFamilyEquiv I M hM
  let wα : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I → ENNReal := fun F =>
    ENNReal.ofReal (isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N I F)
  let wβ : jointWindowGasFamily I M hM → ENNReal := fun X => familyWeight G z X.1
  have hweight : ∀ F, wα F = wβ (e F) := fun F => jointWindowFamilyEquiv_weight β I M hM F
  have hZ : (∑' F, wα F) = ∑' X, wβ X := by
    calc
      ∑' F, wα F = ∑' F, wβ (e F) := tsum_congr hweight
      _ = ∑' X, wβ X := e.tsum_eq wβ
  have hβpos : (∑' X, wβ X) ≠ 0 := ContourGas.partition_ne_zero z L
  have hβtop : (∑' X, wβ X) ≠ ⊤ := (ContourGas.finiteLaw (G := G) z S).partition_ne_top
  have hαpos : (∑' F, wα F) ≠ 0 := by rw [hZ]; exact hβpos
  have hαtop : (∑' F, wα F) ≠ ⊤ := by rw [hZ]; exact hβtop
  have hobserve : ∀ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I,
      (fun a : A => contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1 (a.1 + (0, 0, h))) =
        (fun X : jointWindowGasFamily I M hM =>
          jointWindowPullback M A h
            (contourWindowSpins (isingErasureInterfaceReference I M hM)
              (jointWindowQuotientImage M A h) X.1.1)) (e F) := fun F =>
    jointWindowFamilyEquiv_window I M hM A h F
  unfold isingErasureInterfaceWindowLaw
  rw [isingLawOfWeights_eq_toMeasure_normalize _ _ hαpos hαtop]
  have hnorm := TiltedIsing.Impl.Hmsos.normalizedMarkedLaw_map_eq_of_equiv wα wβ e
    (fun F => fun a : A => contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1 (a.1 + (0, 0, h)))
    (fun X : jointWindowGasFamily I M hM =>
      jointWindowPullback M A h
        (contourWindowSpins (isingErasureInterfaceReference I M hM)
          (jointWindowQuotientImage M A h) X.1.1))
    hweight hobserve hαpos hαtop hβpos hβtop
  rw [hnorm]
  have hmeas : Measurable (jointWindowPullback M A h) := measurable_of_countable _
  unfold matchingSectorFiniteHeightReferenceWindowPMF matchingSectorFiniteGasWindowPMF
    finiteGasObservablePMF
  rw [PMF.toMeasure_map _ _ hmeas, PMF.map_comp]
  rfl

/- Statement — `isingErasureInterfaceWindowLaw_eq_gas`
(eq. (6.39) [`eq:ising-U-size`] `eq:ising-one-sheet-gas`, the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).

Lean statement (see the declaration above): for every erased interface `I` of the cylinder of
height `N`, every compatible matching `(M, hM)`, every window `A` and height `h`, the conditional
window law `isingErasureInterfaceWindowLaw` (the compatible contour-family gas of `I`, read at the
window cubes `a + (0,0,h)`) equals the push-forward under `jointWindowPullback` of the
finite-height gas window law `matchingSectorFiniteHeightReferenceWindowPMF` at the descended
reference of `I`, on the quotient window `jointWindowQuotientImage M A h`.

* compatible contour families of `I`: `InterfaceCompatibleContourFamily`, bijective with the
  allowed gas families by `jointWindowFamilyEquiv`, weight-preserving by
  `jointWindowFamilyEquiv_weight`, observable-preserving by `jointWindowFamilyEquiv_window`.
* No premise is added; unconditional. -/

end TiltedIsing.Impl.Ising

end
