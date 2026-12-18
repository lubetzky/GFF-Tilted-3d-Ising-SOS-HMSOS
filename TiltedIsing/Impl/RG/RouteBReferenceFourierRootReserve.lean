-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFourierRootMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldEnvelope
import TiltedIsing.Impl.RG.RouteBReferenceOrderedFieldFourierRoots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMarkedDegreeReserve

/-! # Reference lattice Fourier root summation from incoming spatial bounds -/

public section

open TiltedIsing.Impl.Reference
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The relative sector bounds imply joint absolute convergence of the
ordered Fourier roots at every positive field degree. The same input
reserve pays the carry, unary and branching allocations. -/
theorem packet9RouteB_fourierRootMass_of_sectorMass
    {p₀ : Fin 2 → ℝ × ℝ} {G : JetKernelOneStepPairingData p₀}
    {κ s Ci Cg Cp ρ q x C L K : ℝ}
    (hG : SourceMergerRowBounds (sourceRGRescaledPairing G s) κ s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hτ : Real.sqrt Cg / ρ ≤ 1/8) (hx : 2 * (Ci/Cg) * x < 1)
    (hq : q < x) (hC : 0 ≤ C) (hL : 0 < L) (hK : 1 ≤ K)
    (U B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun e => (e.1 + selectedPatchFourierCoord v,e.2))) n a
        (fun j => z j + v)‖ = ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) ≤ q)
    (hMass : ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
      (∑' z, correctionSectorRow B typ κ ρ s z) ≤ C * L^m)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    {f m : ℕ} (hf : 2 ≤ f) (col : Fin m → Fin 3)
    (α : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (hBox : ∀ i j, |jetMomentumCoordinate (p i) j| ≤ K * s) :
    let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
    let slots := nativeUVC3LatticeSlots f m hf
    let x (y : I) := y.2.val ∘ slots.symm
    let e (y : I) := List.ofFn (fun l => (selectedPatchFourierCoord (x y (.inr l)), col l))
    let a (y : I) := fun l => (α l,y.1 l)
    let test (y : I) := (jetSymbolPhase α p (x y ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (x y (.inr l)))
    Summable (fun v : I × OrderedFieldRoot =>
      ‖orderedFieldRoot G U (e v.1) v.2 f (a v.1) (x v.1 ∘ Sum.inl) * test v.1‖) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, f = k + 2 := ⟨f-2, by omega⟩
  obtain ⟨ht, _, A, hA, hAs, hAx, hInput⟩ :=
    allWord_inputReserve_of_sectorMass B κ hρ hG.scale_pos hq hC hL hSector hOrd hMass
  have hRoots := (allWord_relativeFieldRoots_mass_le_of_inputReserve hG hCi hCg hρ hτ ht hx
    A hA hAs hAx B hB hInput col k).1
  let M (z : CorrectionRetainedWord (0 : Fin (k+2)) m) (r : OrderedFieldRoot) :=
    vacuumPlanarCorrectionRootEnvelope G B
      (List.ofFn fun j => (selectedPatchFourierCoord (z.2 j), col j)) (k+2)
      (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) r
  apply packet9RouteB_fourierRootMass_of_relativeEnvelope hκ hG.scale_pos hK hf col α p η hBox
    (orderedFieldRoot G U) M hRoots
  intro z r
  exact (allWord_orderedFieldRoot_limit_of_relativeSectors (l := pure ()) hG hρ
    (fun _ : Unit => U) U B hB hSector (fun _ => hU) hU
    (fun _ _ _ _ => tendsto_const_nhds) _ _ _ _ r).1 ()

/-- At a fixed outgoing degree, absolute Fourier summation only requires
finiteness of the incoming sectors and a small ordinary sector. The
retained-leg estimate also sums the actual envelope before the Wick
histories and allocations have been combined. -/
theorem packet9RouteB_fourierEnvelopeMass_of_finiteSectors
    {p₀ : Fin 2 → ℝ × ℝ} {G : JetKernelOneStepPairingData p₀}
    {κ s Ci Cg Cp ρ x K : ℝ}
    (hG : SourceMergerRowBounds (sourceRGRescaledPairing G s) κ s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hGram : 4*(Real.sqrt Cg / ρ) ≤ 1/4) (hx : 2 * (Ci/Cg) * x < 1) (hK : 1 ≤ K)
    (B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun e => (e.1 + selectedPatchFourierCoord v,e.2))) n a
        (fun j => z j + v)‖ = ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) < x)
    {f m : ℕ} (hf : 2 ≤ f) (col : Fin m → Fin 3)
    (α : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (hBox : ∀ i j, |jetMomentumCoordinate (p i) j| ≤ K * s) :
    let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
    let slots := nativeUVC3LatticeSlots f m hf
    let x (y : I) := y.2.val ∘ slots.symm
    let e (y : I) := List.ofFn (fun l => (selectedPatchFourierCoord (x y (.inr l)), col l))
    let a (y : I) := fun l => (α l,y.1 l)
    let test (y : I) := (jetSymbolPhase α p (x y ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (x y (.inr l)))
    Summable (fun v : I × OrderedFieldRoot =>
      vacuumPlanarCorrectionRootEnvelope G B (e v.1) f (a v.1) (x v.1 ∘ Sum.inl) v.2 * ‖test v.1‖) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, f = k + 2 := ⟨f-2, by omega⟩
  have hRoots := physicalT3_emittedEnvelope_summable_of_degreeReserve
    hG hCi hCg hρ hGram hx B hB (fun _ => hSector) hOrd col
  let M (z : CorrectionRetainedWord (0 : Fin (k+2)) m) (r : OrderedFieldRoot) :=
    vacuumPlanarCorrectionRootEnvelope G B
      (List.ofFn fun j => (selectedPatchFourierCoord (z.2 j), col j)) (k+2)
      (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) r
  let e (z : CorrectionPositiveWord k m × OrderedFieldRoot) :
      (Σ l, CorrectionPositiveWord l m) × OrderedFieldRoot := (⟨k,z.1⟩,z.2)
  have he : Function.Injective e := by
    intro u v huv
    have hRoot := congrArg (fun z : (Σ l, CorrectionPositiveWord l m) × OrderedFieldRoot => z.2) huv
    exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst huv)).2) hRoot
  let W := (11*ρ/15)^(k+2) * s^(((k+2 : ℕ) : ℝ)/2-2)
  have hs := hG.scale_pos
  have hW : 0 < W := by unfold W; positivity
  have hSlice : Summable (fun z : CorrectionPositiveWord k m × OrderedFieldRoot =>
      correctionRetainedWordWeight κ s z.1 * M z.1 z.2) := by
    apply (summable_mul_left_iff hW.ne').mp
    exact (hRoots.comp_injective he).congr fun z => by
      dsimp only [e, W, M, vacuumPlanarCorrectionSectorRoot, Function.comp_apply]
      rw [mul_assoc]
  let E (w : SourceWord) (r : OrderedFieldRoot) (n : ℕ) (a : Fin n → JetLeg)
      (x : Fin n → Pt) : ℂ := vacuumPlanarCorrectionRootEnvelope G B w n a x r
  have hE (w : SourceWord) (r : OrderedFieldRoot) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      ‖E w r n a x‖ = vacuumPlanarCorrectionRootEnvelope G B w n a x r := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    rcases r with _ | (d | ⟨r,d⟩)
    all_goals unfold vacuumPlanarCorrectionRootEnvelope
    all_goals try unfold vacuumPlanarAllocatedCorrectionEnvelope
    all_goals positivity
  have h := packet9RouteB_fourierRootMass_of_relativeEnvelope hκ hs hK hf col α p η hBox
    E M hSlice (fun z r => (hE _ _ _ _ _).le)
  simpa only [norm_mul, hE] using h

/-- At a fixed outgoing degree, absolute Fourier summation only requires
finiteness of the incoming sectors and a small ordinary sector. The
retained-leg estimate supplies a joint envelope for the ordered roots. -/
theorem packet9RouteB_fourierRootMass_of_finiteSectors
    {p₀ : Fin 2 → ℝ × ℝ} {G : JetKernelOneStepPairingData p₀}
    {κ s Ci Cg Cp ρ x K : ℝ}
    (hG : SourceMergerRowBounds (sourceRGRescaledPairing G s) κ s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hGram : 4*(Real.sqrt Cg / ρ) ≤ 1/4) (hx : 2 * (Ci/Cg) * x < 1) (hK : 1 ≤ K)
    (U B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun e => (e.1 + selectedPatchFourierCoord v,e.2))) n a
        (fun j => z j + v)‖ = ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) < x)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    {f m : ℕ} (hf : 2 ≤ f) (col : Fin m → Fin 3)
    (α : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (hBox : ∀ i j, |jetMomentumCoordinate (p i) j| ≤ K * s) :
    let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
    let slots := nativeUVC3LatticeSlots f m hf
    let x (y : I) := y.2.val ∘ slots.symm
    let e (y : I) := List.ofFn (fun l => (selectedPatchFourierCoord (x y (.inr l)), col l))
    let a (y : I) := fun l => (α l,y.1 l)
    let test (y : I) := (jetSymbolPhase α p (x y ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (x y (.inr l)))
    Summable (fun v : I × OrderedFieldRoot =>
      ‖orderedFieldRoot G U (e v.1) v.2 f (a v.1) (x v.1 ∘ Sum.inl) * test v.1‖) := by
  intro I slots x e a test
  have hMass := packet9RouteB_fourierEnvelopeMass_of_finiteSectors
    hG hκ hCi hCg hρ hGram hx hK B hB hSector hOrd hf col α p η hBox
  apply hMass.of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨y, r⟩
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (allWord_orderedFieldRoot_limit_of_relativeSectors (l := pure ()) hG hρ
    (fun _ : Unit => U) U B hB hSector (fun _ => hU) hU
    (fun _ _ _ _ => tendsto_const_nhds) _ _ _ _ r).1 ()

private theorem routeB_fourierCoordinate_le_of_adaptedBand
    (D : AdaptedInfraredCutoffData) (j : ℕ) {f : ℕ} (p : Fin f → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j) :
    ∀ i k, |jetMomentumCoordinate (p i) k| ≤
      max 1 (2 * ‖D.A.symm.toContinuousLinearMap‖) * infraredScale D.shell j := by
  let s := infraredScale D.shell j
  let K := max 1 (2 * ‖D.A.symm.toContinuousLinearMap‖)
  intro i k
  have hi : |jetMomentumCoordinate (p i) k| ≤ ‖p i‖ := by
    fin_cases k
    · simpa [jetMomentumCoordinate, ← Real.norm_eq_abs] using norm_fst_le (p i)
    · simpa [jetMomentumCoordinate, ← Real.norm_eq_abs] using norm_snd_le (p i)
  refine hi.trans ?_
  calc
    ‖p i‖ = ‖D.A.symm (D.A (p i))‖ := by rw [D.A.symm_apply_apply]
    _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A (p i)‖ :=
      D.A.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * (2*s) :=
      mul_le_mul_of_nonneg_left ((momentumProductNorm_le _).trans (hp i).le) (norm_nonneg _)
    _ = (2 * ‖D.A.symm.toContinuousLinearMap‖) * s := by ring
    _ ≤ K * s := mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg D.shell.dStar.property.le (by positivity))

/-- The adapted momentum band supplies the coordinate box needed to
reorder the actual lattice Fourier series by its ordered roots. -/
theorem packet9RouteB_orderedField_fourier_hasSum_of_sectorMass
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    {G : JetKernelOneStepPairingData D.shell.p} {κ Ci Cg Cp ρ q x C L : ℝ}
    (hG : SourceMergerRowBounds (sourceRGRescaledPairing G (infraredScale D.shell j))
      κ (infraredScale D.shell j) Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hτ : Real.sqrt Cg / ρ ≤ 1/8) (hx : 2 * (Ci/Cg) * x < 1)
    (hq : q < x) (hC : 0 ≤ C) (hL : 0 < L) (U B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun e => (e.1 + selectedPatchFourierCoord v,e.2))) n a
        (fun j => z j + v)‖ = ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow B typ κ ρ (infraredScale D.shell j)))
    (hOrd : (∑' z, correctionSectorRow B (Fin.elim0 : Fin 0 → Fin 3) κ ρ
      (infraredScale D.shell j) z) ≤ q)
    (hMass : ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
      (∑' z, correctionSectorRow B typ κ ρ (infraredScale D.shell j) z) ≤ C * L^m)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    {f m : ℕ} (hf : 2 ≤ f) (col : Fin m → Fin 3)
    (α : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j) :
    let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
    let slots := nativeUVC3LatticeSlots f m hf
    let x (y : I) := y.2.val ∘ slots.symm
    let e (y : I) := List.ofFn (fun l => (selectedPatchFourierCoord (x y (.inr l)), col l))
    let a (y : I) := fun l => (α l,y.1 l)
    let test (y : I) := (jetSymbolPhase α p (x y ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (x y (.inr l)))
    HasSum (fun y => orderedField G U (e y) f (a y) (x y ∘ Sum.inl) * test y)
      (∑' r : OrderedFieldRoot, ∑' y : I,
        orderedFieldRoot G U (e y) r f (a y) (x y ∘ Sum.inl) * test y) := by
  exact packet9RouteB_orderedField_fourier_hasSum_of_rootMass G U hf col α p η
    (packet9RouteB_fourierRootMass_of_sectorMass hG hκ hCi hCg hρ hτ hx hq hC hL
      (le_max_left _ _) U B hB hSector hOrd hMass hU hf col α p η
      (routeB_fourierCoordinate_le_of_adaptedBand D j p hp))

/-- At the fixed price of the all-depth sector induction, the incoming
sector sums suffice to read the untrimmed successor by ordered roots. -/
theorem packet9RouteB_orderedField_fourier_hasSum_of_finiteSectors
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    {G : JetKernelOneStepPairingData D.shell.p} {κ Ci Cg Cp ρ x : ℝ}
    (hG : SourceMergerRowBounds (sourceRGRescaledPairing G (infraredScale D.shell j))
      κ (infraredScale D.shell j) Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hGram : 4*(Real.sqrt Cg / ρ) ≤ 1/4) (hx : 2 * (Ci/Cg) * x < 1)
    (U B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun e => (e.1 + selectedPatchFourierCoord v,e.2))) n a
        (fun j => z j + v)‖ = ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow B typ κ ρ (infraredScale D.shell j)))
    (hOrd : (∑' z, correctionSectorRow B (Fin.elim0 : Fin 0 → Fin 3) κ ρ
      (infraredScale D.shell j) z) < x)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    {f m : ℕ} (hf : 2 ≤ f) (col : Fin m → Fin 3)
    (α : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j) :
    let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
    let slots := nativeUVC3LatticeSlots f m hf
    let x (y : I) := y.2.val ∘ slots.symm
    let e (y : I) := List.ofFn (fun l => (selectedPatchFourierCoord (x y (.inr l)), col l))
    let a (y : I) := fun l => (α l,y.1 l)
    let test (y : I) := (jetSymbolPhase α p (x y ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (x y (.inr l)))
    HasSum (fun y => orderedField G U (e y) f (a y) (x y ∘ Sum.inl) * test y)
      (∑' r : OrderedFieldRoot, ∑' y : I,
        orderedFieldRoot G U (e y) r f (a y) (x y ∘ Sum.inl) * test y) := by
  exact packet9RouteB_orderedField_fourier_hasSum_of_rootMass G U hf col α p η
    (packet9RouteB_fourierRootMass_of_finiteSectors hG hκ hCi hCg hρ hGram hx
      (le_max_left _ _) U B hB hSector hOrd hU hf col α p η
      (routeB_fourierCoordinate_le_of_adaptedBand D j p hp))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
