-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissiblePrimitiveCompletion
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorGas
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitiveUniform
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMatching
public import TiltedIsing.Impl.Interface.InterfacePerturbedConditionalLocalityStatement
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
import TiltedIsing.Impl.Interface.InterfaceInputPrimitiveFiber
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPhysicalCompletion
import TiltedIsing.Impl.RG.CanonicalMatchingSupport
import TiltedIsing.Impl.Sos.ConditionalLocalityImageReference

/-! # The signed completion on the physical interface sector -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer Filter Topology
open scoped ENNReal
noncomputable section

/-- The RG physical-sector equivalence uses the same edge set as the
rooted reference matching in the signed gas construction. -/
theorem interfaceRgMatchingEdges_eq_physicalSector {T : RGTorusShape}
    {n Θ₁ Θ₂ : ℕ+} (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend =
      (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).1.1 := by
  rw [show (physicalFootprintReference (interfaceReferenceSurface M)
    (sosPhysicalImageReference_monotone M)).matching.descend = M.1 from
      sosPhysicalImageReference_descend M]
  apply hmsosRgPattern_injective T n Θ₁ Θ₂ hL
  let e := coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL
  calc
    _ = canonicalMatchingTiles M.1 := interfaceRgMatchingEdges_image T n Θ₁ Θ₂ hL M.1
    _ = canonicalMatchingTiles (e (e.symm M.1)) := by rw [Equiv.apply_symm_apply]
    _ = _ := (coefficientRgPhysicalMatching_tiles n Θ₁ Θ₂ hL (e.symm M.1)).symm

/-- Decoding the RG edge family of a physical-sector matching recovers that
matching, even when it is decoded by the arbitrary-sector construction. -/
theorem interfaceRgDecodeMatching_eq_physicalSector {T : RGTorusShape}
    {n a b : ℕ+} (hL : rgPeriodLattice T.basis = diagonalLattice n a b)
    (M : RootingVolumeTorusTiling n a b) :
    interfaceRgDecodeMatching T n a b hL (coefficientRgPhysicalSectorEquiv n a b hL M).1 = M.1 := by
  classical
  letI : Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _
  letI : DecidableEq (PeriodicTile n a b) := Classical.decEq _
  let R := (coefficientRgPhysicalSectorEquiv n a b hL M).1
  let N := interfaceRgDecodeMatching T n a b hL R
  have htiles : canonicalMatchingTiles N = canonicalMatchingTiles M.1 := by
    rw [← interfaceRgDecodeMatching_tiles T n a b hL R, coefficientRgPhysicalMatching_tiles]
    change canonicalMatchingTiles
        ((coefficientRgPhysicalMatchingEquiv n a b hL)
          ((coefficientRgPhysicalMatchingEquiv n a b hL).symm M.1)) = _
    rw [Equiv.apply_symm_apply]
  have hblack (v : QuotientHexVertex (diagonalLattice n a b)) (hv : v.2 = true) :
      N.mate v = M.1.mate v := by
    have ht : (v, N.orientation v) ∈ canonicalMatchingTiles N := by
      unfold canonicalMatchingTiles
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have h : N.orientation v = M.1.orientation v :=
      (canonicalMatchingTiles_spec M.1 _ (htiles ▸ ht)).2
    rw [N.orientation_spec, M.1.orientation_spec, h]
  apply HoneycombTorusMatching.ext
  funext v
  change N.mate v = M.1.mate v
  cases hv : v.2
  · have hu : (N.mate v).2 = true := by
      rw [N.orientation_spec]
      simp [quotientNeighbor, hv]
    have he := hblack (N.mate v) hu
    rw [N.involutive] at he
    exact ((M.1.involutive (N.mate v)).symm).trans (congrArg M.1.mate he.symm)
  · exact hblack v hv

/-- The decoded auxiliary primitive used by the RG gas is the physical image
mass on the entire selected sector (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; §6.5.1 [`sec:interface-rooting`]). -/
theorem interfaceRgAuxiliaryPrimitiveWeight_eq_imageMass {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) {T : RGTorusShape}
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (hL : rgPeriodLattice T.basis = diagonalLattice n a b)
    (M : RootingVolumeTorusTiling n a b) :
    interfaceRgAuxiliaryPrimitiveWeight U t T n a b hn hL
      (coefficientRgPhysicalSectorEquiv n a b hL M).1 = interfaceImageMass U t hn M := by
  unfold interfaceRgAuxiliaryPrimitiveWeight
  rw [interfaceRgDecodeMatching_eq_physicalSector hL M]
  exact interfaceAuxiliaryPrimitive_eq_imageMass U t hn M

/-- Statement (eq. (4.5) [`eq:interface-image-weight`]; §6.5.1 [`sec:interface-rooting`], physical-sector identity).
For a fixed compact range of positive limiting slopes and perturbation, the temperature
threshold is common to all slopes in the range. Each admissible winding `Θ` supplies
eventually all its tori, every volume-selected matching `M`, and any RG basis of
the designated period lattice. The signed completion at the physical temperature
equals the actual unnormalized image mass on each such matching. -/
theorem interfaceRgChosenCompletion_eq_imageMass_eventually
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ θ₁ θ₂, (θ₁, θ₂) ∈ K →
      ∀ (Θ : ℕ+ → ℕ+ × ℕ+), TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
        ∀ᶠ n : ℕ+ in atTop, ∀ (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
          (hL : rgPeriodLattice T.basis = diagonalLattice n (Θ n).1 (Θ n).2)
          (M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2),
          ENNReal.ofReal (rgTorusPatternCompletion (interfaceRgChosenCoefficient U hn β β T hL)
            (coefficientRgPhysicalSectorEquiv n (Θ n).1 (Θ n).2 hL M).1.1) =
            interfaceImageMass U β hn M := by
  -- Choose a compact rectangle whose interior contains the limiting slope range.
  by_cases hne : K.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hK.1.exists_isMinOn hne
      (continuous_fst.min continuous_snd).continuousOn
    obtain ⟨q, hq, hmax⟩ := hK.1.exists_isMaxOn hne
      (continuous_fst.max continuous_snd).continuousOn
    let a := min p.1 p.2 / 2
    let b := max q.1 q.2 + 1
    have ha : 0 < a := half_pos (lt_min (hK.2 p hp).1 (hK.2 p hp).2)
    let J := Set.Icc (a, a) (b, b)
    have hJ : CompactPositiveSlopes J :=
      ⟨isCompact_Icc, fun x hx => ⟨ha.trans_le hx.1.1, ha.trans_le hx.1.2⟩⟩
    obtain ⟨β₀, t₀, hcomp⟩ := interfaceRgChosenCompletion_eq_primitive_on_compact_slopes J hJ U
    filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop t₀] with β hβ ht
    intro θ₁ θ₂ hθ Θ hΘ
    have hlo : min p.1 p.2 ≤ min θ₁ θ₂ := hmin hθ
    have hhi : max θ₁ θ₂ ≤ max q.1 q.2 := hmax hθ
    have hlo₁ := hlo.trans (min_le_left θ₁ θ₂)
    have hlo₂ := hlo.trans (min_le_right θ₁ θ₂)
    have hhi₁ := (le_max_left θ₁ θ₂).trans hhi
    have hhi₂ := (le_max_right θ₁ θ₂).trans hhi
    have ha₁ : a < θ₁ := by dsimp [a] at ha ⊢; linarith
    have ha₂ : a < θ₂ := by dsimp [a] at ha ⊢; linarith
    have hb₁ : θ₁ < b := by dsimp [b]; linarith
    have hb₂ : θ₂ < b := by dsimp [b]; linarith
    filter_upwards [hΘ.1.eventually (Ioo_mem_nhds ha₁ hb₁),
      hΘ.2.eventually (Ioo_mem_nhds ha₂ hb₂)] with n h₁ h₂
    intro hn T hL M
    have hs : (((Θ n).1 : ℝ) / n, ((Θ n).2 : ℝ) / n) ∈ J :=
      ⟨⟨h₁.1.le, h₂.1.le⟩, ⟨h₁.2.le, h₂.2.le⟩⟩
    rw [← interfaceRgMatchingEdges_eq_physicalSector hL M,
      hcomp β hβ β ht hn hs T hL M]
    exact interfaceInputPositivePrimitiveCompletion_eq_imageWeight U β hn M
  · exact Eventually.of_forall fun _ θ₁ θ₂ hθ => (hne ⟨(θ₁, θ₂), hθ⟩).elim

/-- On the actual physical sector the corrected marked gas and the
auxiliary signed gas have the same real partition sum. In particular the
auxiliary representation can be used on the physical sector independently
of the witness-scale condition used for canonical coefficient agreement
(Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem interfaceMarkedGas_partition_eq_auxiliarySectorGas {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n a b),
      let G := interfaceMarkedGasData U hn M β t
      let gas := auxiliarySectorGasPresentation U
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.1)) t
      (∑' c : G.Config, G.weight c) = ∑' F, gas.weight F := by
  obtain ⟨tP, hP⟩ := interfaceMarkedGas_primitiveIdentity_uniform U
  obtain ⟨tA, hA⟩ := interfaceAuxiliarySectorGas_eq_imageMass U
  obtain ⟨_, _, tB, _, _, hB⟩ := interfaceAuxiliaryPrimitive_bounds U
  refine ⟨max tP (max tA tB), ?_⟩
  intro t ht β n a b hn M
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.1)
  have h := hP t ((le_max_left _ _).trans ht) β hn M
  unfold InterfaceMarkedGasPrimitiveIdentity at h
  rw [interfaceInputPositivePrimitiveCompletion_eq_imageWeight U t hn M] at h
  change _ = interfaceImageMass U t hn M at h
  have h' := (hA t ((le_max_left _ _).trans ((le_max_right _ _).trans ht)) hn M).2
  have hp : 0 < interfaceImageMass U t hn M := by
    rw [← interfaceAuxiliaryPrimitive_eq_imageMass U t hn M]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
      (hB t ((le_max_right _ _).trans ((le_max_right _ _).trans ht)) s).1
  have hpos := ENNReal.ofReal_pos.mp (h.symm ▸ hp)
  have hpos' := ENNReal.ofReal_pos.mp (h'.symm ▸ hp)
  have he := congrArg ENNReal.toReal (h.trans h'.symm)
  simpa only [ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal hpos'.le] using he

/-- For every matching in the selected physical sector, the chosen real
matching polynomial is the absolutely summable signed gas on that matching's
own cylinder. The temperature and winding quantifiers are those of
`interfaceRgChosenCompletion_eq_imageMass_eventually` (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; §6.5.1 [`sec:interface-rooting`]). -/
theorem interfaceRgChosenCompletion_eq_sectorGas_eventually
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ θ₁ θ₂, (θ₁, θ₂) ∈ K →
      ∀ (Θ : ℕ+ → ℕ+ × ℕ+), TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
        ∀ᶠ n : ℕ+ in atTop, ∀ (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
          (hL : rgPeriodLattice T.basis = diagonalLattice n (Θ n).1 (Θ n).2)
          (M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2),
          let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n (Θ n).1 (Θ n).2 hn M.1)
          let gas := auxiliarySectorGasPresentation U s β
          Summable (fun F => ‖gas.weight F‖) ∧
            rgTorusPatternCompletion (interfaceRgChosenCoefficient U hn β β T hL)
              (coefficientRgPhysicalSectorEquiv n (Θ n).1 (Θ n).2 hL M).1.1 =
              ∑' F, gas.weight F := by
  obtain ⟨t₀, hgas⟩ := interfaceRgAuxiliaryPrimitiveWeight_eq_sectorGas U
  filter_upwards [eventually_ge_atTop t₀, interfaceRgChosenCompletion_eq_imageMass_eventually K hK U]
    with β hβ hcomp
  intro θ₁ θ₂ hθ Θ hΘ
  filter_upwards [hcomp θ₁ θ₂ hθ Θ hΘ] with n hmass
  intro hn T hL M
  let R := (coefficientRgPhysicalSectorEquiv n (Θ n).1 (Θ n).2 hL M).1
  have h := hgas β hβ T n (Θ n).1 (Θ n).2 hn hL R
  dsimp only at h
  rw [show interfaceRgDecodeMatching T n (Θ n).1 (Θ n).2 hL R = M.1 from
    interfaceRgDecodeMatching_eq_physicalSector hL M] at h
  obtain ⟨hs, hz, hsum⟩ := h
  rw [interfaceRgAuxiliaryPrimitiveWeight_eq_imageMass U β hn hL M, ← hmass hn T hL M] at hsum
  have hp : 0 < (ENNReal.ofReal
      (rgTorusPatternCompletion (interfaceRgChosenCoefficient U hn β β T hL) R.1)).toReal :=
    hsum.symm ▸ hz
  have hp' := ENNReal.toReal_pos_iff.mp hp
  rw [ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp hp'.1).le] at hsum
  exact ⟨hs, hsum⟩

end
end TiltedIsing.Impl.RG
